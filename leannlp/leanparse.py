# -*- coding: utf-8 -*-
"""
leanparse.py —— Lean 4 表面语法的**子集**解析器（逆向工程的入口）

只覆盖本项目生成器会产生的语法：
  标识符 / 数字 / 应用 / (e : T) / fun (x : T) => e / ∀ (x : T), e / ∃ (x : T), e
  A → B（右键）/ 中缀 = ∧ ∨ ∣ > < ≥ ≤ + * / 前缀 ¬
输出 core.Term（常量名用知识库的符号名）。
"""
from __future__ import annotations
import re
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

from .core import (PROP, TYPE, App, Const, Lam, NatLit, Pi, Sort, State, Term, Var,
                   arrow, ipi, pi)
from .kb import KB

_TOK = re.compile(r"""
    (?P<ws>\s+)
  | (?P<arrow>=>)
  | (?P<num>\d+)
  | (?P<id>[A-Za-z_][A-Za-z0-9_.'₀-₉]*)
  | (?P<sym>[∀∃→∧∨¬=∣<>≥≤+*(),:|])
  | (?P<other>.)
""", re.VERBOSE)

PREC = {'→': 25, '∨': 30, '∧': 35, '=': 50, '∣': 50, '<': 50, '>': 50,
        '≤': 50, '≥': 50, '+': 65, '*': 70}
RIGHT = {'→'}


@dataclass
class Tk:
    kind: str
    text: str


def tokenize(src: str) -> List[Tk]:
    out = []
    for m in _TOK.finditer(src):
        k = m.lastgroup
        if k == 'ws':
            continue
        out.append(Tk(k or 'other', m.group(0)))
    return out


class LeanParser:
    def __init__(self, kb: KB, st: Optional[State] = None) -> None:
        self.kb = kb
        self.st = st or State()
        self.sym2decl: Dict[str, str] = {}
        for d in kb.decls.values():
            self.sym2decl.setdefault(d.lean, d.name)
            if d.notation and d.notation.sym:
                self.sym2decl.setdefault(d.notation.sym, d.name)
        self.toks: List[Tk] = []
        self.i = 0

    # ------------------------------------------------------------ 应用（补隐式参数）
    def mk_app(self, name: str, args: List[Term]) -> Term:
        """构造 Const(name) 的应用；隐式参数用新鲜元变量占位（后续由匹配确定）"""
        d = self.kb.decls.get(name)
        t: Term = Const(name)
        if d and d.implicit:
            for _ in range(d.implicit):
                m = self.st.fresh_meta(TYPE, (), origin=f'<{name}的隐式参数>')
                t = App(t, m)
        for a in args:
            t = App(t, a)
        return t

    # ------------------------------------------------------------ 基础
    def peek(self, k: int = 0) -> Optional[Tk]:
        return self.toks[self.i + k] if self.i + k < len(self.toks) else None

    def eat(self, text: Optional[str] = None) -> Optional[Tk]:
        t = self.peek()
        if t is None:
            return None
        if text is not None and t.text != text:
            return None
        self.i += 1
        return t

    def expect(self, text: str) -> None:
        if self.eat(text) is None:
            got = self.peek()
            raise SyntaxError(f"期望 {text!r}，实际 {got.text if got else 'EOF'!r}")

    # ------------------------------------------------------------ 入口
    def parse(self, src: str) -> Term:
        self.toks = tokenize(src)
        self.i = 0
        t = self.expr(0)
        if self.peek() is not None:
            raise SyntaxError(f"多余的记号：{self.peek().text!r}")
        return t

    # ------------------------------------------------------------ 表达式
    def expr(self, min_prec: int = 0) -> Term:
        t = self.head()
        while True:
            tk = self.peek()
            if tk is None or tk.kind != 'sym' or tk.text not in PREC:
                break
            p = PREC[tk.text]
            if p < min_prec:
                break
            self.i += 1
            rhs = self.expr(p if tk.text in RIGHT else p + 1)
            name = self.sym2decl.get(tk.text)
            if name is None:
                raise SyntaxError(f"未知中缀记号 {tk.text!r}")
            t = self.mk_app(name, [t, rhs])
        return t

    def head(self) -> Term:
        tk = self.peek()
        if tk is None:
            raise SyntaxError('意外的结尾')
        if tk.text == 'fun':
            self.i += 1
            binders = self.binders()
            self.expect('=>')
            body = self.expr(0)
            for name, ty in reversed(binders):
                body = Lam(name, ty, body)
            return body
        if tk.text in ('∀', 'forall'):
            self.i += 1
            binders = self.binders()
            self.expect(',')
            body = self.expr(0)
            for name, ty in reversed(binders):
                body = Pi(name, ty, body)
            return body
        if tk.text in ('∃', 'exists'):
            self.i += 1
            binders = self.binders()
            self.expect(',')
            body = self.expr(0)
            name, ty = binders[0]
            pred = Lam(name, ty, body)
            return App(App(Const('Ex'), ty), pred)
        if tk.text == '¬':
            self.i += 1
            return self.mk_app('Not', [self.expr(40)])
        return self.app()

    def binders(self) -> List[Tuple[str, Term]]:
        out: List[Tuple[str, Term]] = []
        while True:
            tk = self.peek()
            if tk is None:
                break
            if tk.text == '(':
                self.i += 1
                nm = self.eat()
                if nm is None or nm.kind != 'id':
                    raise SyntaxError('绑定变量必须是标识符')
                self.expect(':')
                ty = self.expr(0)
                self.expect(')')
                out.append((nm.text, ty))
                continue
            if tk.kind == 'id':
                self.i += 1
                if self.peek() and self.peek().text == ':':
                    self.i += 1
                    ty = self.expr(0)
                else:
                    ty = TYPE
                out.append((tk.text, ty))
                continue
            break
        if not out:
            raise SyntaxError('缺少绑定变量')
        return out

    def app(self) -> Term:
        head = self.atom()
        args: List[Term] = []
        while True:
            tk = self.peek()
            if tk is None:
                break
            if tk.kind in ('num', 'id') or tk.text in ('(', '¬'):
                args.append(self.atom())
                continue
            break
        if isinstance(head, Const) and args:
            return self.mk_app(head.name, args)
        t = head
        for a in args:
            t = App(t, a)
        return t

    def atom(self) -> Term:
        tk = self.peek()
        if tk is None:
            raise SyntaxError('意外的结尾')
        if tk.kind == 'num':
            self.i += 1
            return NatLit(int(tk.text))
        if tk.kind == 'id':
            self.i += 1
            name = self.sym2decl.get(tk.text)
            if name is None:
                if tk.text in ('Prop', 'Type'):
                    return Sort(tk.text)
                return Var(tk.text)
            return Const(name)
        if tk.text == '(':
            self.i += 1
            e = self.expr(0)
            if self.peek() and self.peek().text == ':':
                self.i += 1
                ty = self.expr(0)
                self.expect(')')
                # (e : T) → IsInst T T e（α 取 T，渲染时还原为 (e : T)）
                return App(App(App(Const('IsInst'), ty), ty), e)
            self.expect(')')
            return e
        if tk.text == '¬':
            self.i += 1
            return self.mk_app('Not', [self.atom()])
        raise SyntaxError(f"无法解析记号 {tk.text!r}")
