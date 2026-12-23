# -*- coding: utf-8 -*-
"""
zhkb.leantag —— Lean 子集解析 + 数学标签（语境）

数学标签 = (Lean 类型, 范畴, 是否命名) → 决定 概念 / 实例 / 性质。
这构成「语境」：同一个词在不同标签下层级不同。

泛化性说明：数学不是唯一的语境（工程、医学、法律各有标签体系）。
本模块把标签抽象成 MathTag，换一套标签表即可换语境。
"""
from dataclasses import dataclass, field
from typing import Optional

# ============================================================ AST
@dataclass
class Const:
    name: str


@dataclass
class Lit:
    value: str


@dataclass
class App:
    fn: object
    args: tuple


@dataclass
class Lam:
    var: str
    ty: str
    body: object


@dataclass
class Pi:
    quant: str          # '∀' | '∃'
    var: str
    ty: str
    body: object


@dataclass
class BinOp:
    op: str
    l: object
    r: object


@dataclass
class UnOp:
    op: str
    arg: object


# ============================================================ 词法
SYMS = ['→', '=>', '↔', '∧', '∨', '¬', '≤', '≥', '≠', '∣', '<', '>', '=',
        '+', '-', '*', '/', '(', ')', ':', ',', '.', '∀', '∃', '⟨', '⟩', '@']


def tokenize(src: str):
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
            continue
        if c == '.' and i + 1 < n and (src[i + 1].isalpha()):
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == '_'):
                j += 1
            out.append(('ENUM', src[i:j]))        # .pred / .eq / .equiv
            i = j
            continue
        if c.isdigit():
            j = i
            while j < n and src[j].isdigit():
                j += 1
            out.append(('NUM', src[i:j]))
            i = j
            continue
        if c.isalpha() or c == '_':
            j = i
            while j < n and (src[j].isalnum() or src[j] in '_.'):
                j += 1
            out.append(('ID', src[i:j]))
            i = j
            continue
        for s in sorted(SYMS, key=len, reverse=True):
            if src.startswith(s, i):
                out.append(('SYM', s))
                i += len(s)
                break
        else:
            out.append(('SYM', c))
            i += 1
    return out


# ============================================================ 语法
BINOPS = {'∧': 40, '∨': 35, '→': 30, '↔': 28, '=': 50, '≠': 50,
          '≤': 50, '≥': 50, '<': 50, '>': 50, '∣': 50,
          '+': 60, '-': 60, '*': 70, '/': 70}


class Parser:
    def __init__(self, toks):
        self.t = toks
        self.i = 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ('EOF', '')

    def eat(self, kind=None, val=None):
        tk = self.peek()
        if kind and tk[0] != kind:
            return None
        if val and tk[1] != val:
            return None
        self.i += 1
        return tk

    def parse(self):
        e = self.expr(0)
        return e

    def expr(self, minp=0):
        lhs = self.atom()
        while True:
            tk = self.peek()
            if tk[0] != 'SYM' or tk[1] not in BINOPS:
                break
            p = BINOPS[tk[1]]
            if p < minp:
                break
            self.i += 1
            rhs = self.expr(p + 1)
            lhs = BinOp(tk[1], lhs, rhs)
        return lhs

    def atom(self):
        tk = self.peek()
        if tk[0] == 'SYM' and tk[1] == '¬':
            self.i += 1
            return UnOp('¬', self.atom())
        if tk[0] == 'SYM' and tk[1] in ('∀', '∃'):
            q = tk[1]
            self.i += 1
            paren = bool(self.eat('SYM', '('))
            var = self.eat('ID')
            vname = var[1] if var else '_'
            ty = ''
            if self.eat('SYM', ':'):
                ty = self.tyexpr()
            else:
                # 有界量词：∀ k < n, ...
                op = self.peek()
                if op[0] == 'SYM' and op[1] in ('<', '≤', '>', '≥'):
                    self.i += 1
                    b = self.expr(60)
                    bz = b.value if isinstance(b, Lit) else (
                        b.name if isinstance(b, Const) else '?')
                    ty = f'{op[1]}{bz}'
            if paren:
                self.eat('SYM', ')')
            self.eat('SYM', ',')
            body = self.expr(0)
            return Pi(q, vname, ty, body)
        if tk[0] == 'ID' and tk[1] == 'fun':
            self.i += 1
            self.eat('SYM', '(')
            var = self.eat('ID')
            self.eat('SYM', ':')
            ty = self.tyexpr()
            self.eat('SYM', ')')
            self.eat('SYM', '=>')
            body = self.expr(0)
            return Lam(var[1] if var else '_', ty, body)
        if tk[0] == 'SYM' and tk[1] == '(':
            self.i += 1
            e = self.expr(0)
            self.eat('SYM', ')')
            return self.postfix(e)
        if tk[0] == 'NUM':
            self.i += 1
            return Lit(tk[1])
        if tk[0] == 'ENUM':
            self.i += 1
            return Const(tk[1])
        if tk[0] == 'ID':
            self.i += 1
            return self.postfix(Const(tk[1]))
        self.i += 1
        return Const(tk[1] if tk[0] != 'EOF' else '?')

    def postfix(self, fn):
        args = []
        while True:
            tk = self.peek()
            if tk[0] in ('ID', 'NUM', 'ENUM'):
                self.i += 1
                args.append(Lit(tk[1]) if tk[0] == 'NUM'
                            else Const(tk[1]))
            elif tk[0] == 'SYM' and tk[1] == '(':
                self.i += 1
                e = self.expr(0)
                self.eat('SYM', ')')
                args.append(e)
            else:
                break
        return App(fn, tuple(args)) if args else fn

    def tyexpr(self):
        """类型位置：读到 , 或 ) 为止"""
        parts = []
        depth = 0
        while self.i < len(self.t):
            tk = self.peek()
            if tk[0] == 'SYM' and tk[1] == '(':
                depth += 1
            elif tk[0] == 'SYM' and tk[1] == ')':
                if depth == 0:
                    break
                depth -= 1
            elif tk[0] == 'SYM' and tk[1] == ',' and depth == 0:
                break
            parts.append(tk[1])
            self.i += 1
        return ' '.join(parts).strip()


def parse(src: str):
    return Parser(tokenize(src)).parse()


# ============================================================ 数学标签
@dataclass
class MathTag:
    """数学标签：构成语境。
    cat: 'pred' 概念(谓词) | 'term' 实例 | 'prop' 性质 | 'type' 类型
    named=True → 绝对实例（尽头规则），不能充当概念侧
    """
    lean: str
    zh: str
    ty: str
    cat: str
    named: bool = False
    hole: str = ''

    @property
    def level(self):
        return 'instance' if self.named else 'concept'

    def tag(self):
        return f'{self.cat}/{self.level}'


class MathTags:
    """标签表 = 语境。换成工程/医学/法律标签表即换语境。"""

    def __init__(self):
        self.t: dict[str, MathTag] = {}
        self.rel: list[tuple] = []          # (a, b, kind, dist)

    def add(self, lean, zh, ty, cat, named=False, hole=''):
        self.t[lean] = MathTag(lean, zh, ty, cat, named, hole)
        return self.t[lean]

    def addrel(self, a, b, kind, dist=1):
        self.rel.append((a, b, kind, dist))

    def get(self, lean) -> Optional[MathTag]:
        return self.t.get(lean)

    def relkind(self, a, b):
        for x, y, k, d in self.rel:
            if x == a and y == b:
                return k, d
            if x == b and y == a:
                return k, d
        return None, 3

    def levels(self, a: MathTag, b: MathTag):
        """层级判定：命名 → 绝对实例；未命名 → 查关系边。"""
        la = 'instance' if a.named else None
        lb = 'instance' if b.named else None
        rk, _ = self.relkind(a.lean, b.lean)
        if rk:
            for x, y, k, d in self.rel:
                if x == a.lean and y == b.lean:
                    la = la or 'instance'
                    lb = lb or 'concept'
                    break
                if x == b.lean and y == a.lean:
                    la = la or 'concept'
                    lb = lb or 'instance'
                    break
        la = la or ('concept' if a.cat in ('pred', 'type', 'prop') else 'instance')
        lb = lb or ('concept' if b.cat in ('pred', 'type', 'prop') else 'instance')
        return la, lb, rk


# ============================================================ 默认数学标签表
def default_tags() -> MathTags:
    m = MathTags()
    # 概念：谓词
    m.add('Prime', '素数', 'Nat → Prop', 'pred', hole='Nat')
    m.add('Even', '偶数', 'Nat → Prop', 'pred', hole='Nat')
    m.add('Odd', '奇数', 'Nat → Prop', 'pred', hole='Nat')
    m.add('Linear', '线性函数', '(Nat→Nat) → Prop', 'pred', hole='Nat → Nat')
    m.add('Quadratic', '二次函数', '(Nat→Nat) → Prop', 'pred', hole='Nat → Nat')
    m.add('Conservative', '保守场', '(Nat→Nat) → Prop', 'pred', hole='Nat → Nat')
    m.add('Nat', '自然数', 'Type', 'type')
    # 命名实例：绝对实例
    m.add('n7', '7', 'Nat', 'term', named=True, hole='Nat')
    m.add('n8', '8', 'Nat', 'term', named=True, hole='Nat')
    m.add('fnA', '函数A', 'Nat → Nat', 'term', named=True, hole='Nat → Nat')
    m.add('fnB', '函数B', 'Nat → Nat', 'term', named=True, hole='Nat → Nat')
    # 性质
    m.add('pGt2', '大于2', 'Nat → Prop', 'prop', hole='Nat')
    m.add('pDvd6', '整除6', 'Nat → Prop', 'prop', hole='Nat')
    m.add('pIsPrime', '是素数', 'Nat → Prop', 'prop', hole='Nat')
    m.add('pLinear', '线性', '(Nat→Nat) → Prop', 'prop', hole='Nat → Nat')
    m.add('pInnerBilinear', '是内积的双线性函数', '(Nat→Nat) → Prop', 'prop',
          hole='Nat → Nat')
    # 关系边
    m.addrel('n7', 'Prime', 'element_of', 1)
    m.addrel('fnA', 'Linear', 'element_of', 1)
    m.addrel('Quadratic', 'Linear', 'subclass_of', 2)
    return m


TAGS = default_tags()
