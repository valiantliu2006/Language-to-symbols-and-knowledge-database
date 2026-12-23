# -*- coding: utf-8 -*-
"""
reverse.py —— 逆向工程：Lean 项 → 中文句子

逆向比正向容易，因为语法栈是天然形成的：
  * 连接子（∧ ∨ → ¬ ∀ ∃）→ 语法公式的界标骨架
  * 谓述 / 等同 / 实例 → “是”的三种读法
  * 绑定变量 + 假设 → 量词槽位（“任意 素数 n，…”）
  * “的”  → 属性交集 / 论元填充
同一个 Lean 项往往有多种中文说法（倒装、并列、递进），
因此生成器带 style 参数；往返测试用它来量化“语言与意义的落差”。
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

from .core import (PROP, TYPE, App, Const, Lam, Meta, NatLit, Pi, Sort, State, Term,
                   Var, free_vars)
from .kb import KB
from .lexicon import Lexicon
from .meaning import get as get_mt

# 连接子 → 可用的语法公式（按 style 选择）
FORMULA_CHOICES = {
    'and': {'plain': '且', 'varied': '一边-一边', 'elevated': '不但-而且'},
    'or': {'plain': '或'},
    'imp': {'plain': '如果-那么', 'inverted': '只有-才', 'causal': '之所以-是因为'},
    'not': {'plain': '否定'},
    'ifelse': {'plain': '如果-那么-否则'},
    'all': {'plain': '全称'},
    'ex': {'plain': '存在'},
    'assert': {'plain': '断言'},
    'refute': {'plain': '反驳'},
}

FORMULA_TEMPLATES = {
    '且': '{A} 且 {B}',
    '一边-一边': '一边 {A} 一边 {B}',
    '不但-而且': '不但 {A} 而且 {B}',
    '或': '{A} 或 {B}',
    '如果-那么': '如果 {P} 那么 {Q}',
    '只有-才': '只有 {P} 才 {Q}',
    '之所以-是因为': '之所以 {Q} 是因为 {P}',
    '否定': '不 {P}',
    '如果-那么-否则': '如果 {P} 那么 {Q} 否则 {R}',
    '断言': '{P} 正确',
    '反驳': '{P} 错误',
}

CN_DIGITS = '零一二三四五六七八九'


def cn_num(n: int) -> str:
    if n < 10:
        return CN_DIGITS[n]
    if n < 20:
        return '十' + (CN_DIGITS[n - 10] if n > 10 else '')
    if n < 100:
        t, r = divmod(n, 10)
        return CN_DIGITS[t] + '十' + (CN_DIGITS[r] if r else '')
    return str(n)


class Reverser:
    def __init__(self, kb: KB, lx: Lexicon, style: str = 'plain',
                 cn_numerals: bool = False) -> None:
        self.kb = kb
        self.lx = lx
        self.style = style
        self.cn_numerals = cn_numerals
        self.warnings: List[str] = []
        self.decl2word = self._build_word_map()

    # ------------------------------------------------------------ 声明 → 词
    def _shape_ok(self, mt, decl_ty: Term) -> bool:
        st = State()
        try:
            ty = st.instantiate(mt.ty, (), '')
            return st.unify(ty, decl_ty)
        except Exception:                                    # noqa: BLE001
            return False

    def _build_word_map(self) -> Dict[str, str]:
        out: Dict[str, str] = {}
        for d in self.kb.decls.values():
            best, best_score = None, -1
            for lex in self.lx.entries.values():
                if lex.ctx_ref or not lex.meanings:
                    continue
                for mname in lex.meanings:
                    mt = get_mt(mname)
                    if not self._shape_ok(mt, d.ty):
                        continue
                    score = 10 * len(lex.tags & d.tags) - len(lex.word)
                    if lex.source == 'seed':
                        score += 1
                    if score > best_score:
                        best, best_score = lex.word, score
            if best:
                out[d.name] = best
        return out

    def word(self, name: str) -> str:
        if name in self.decl2word:
            return self.decl2word[name]
        d = self.kb.decls.get(name)
        return d.lean if d else name

    # ------------------------------------------------------------ 项 → 中文
    def gen(self, t: Term, prec: int = 0) -> str:
        if isinstance(t, NatLit):
            return cn_num(t.n) if self.cn_numerals else str(t.n)
        if isinstance(t, Var):
            return t.name
        if isinstance(t, Sort):
            return '命题' if t.name == 'Prop' else '类型'
        if isinstance(t, Meta):
            return f'未设定{t.id}'
        if isinstance(t, Const):
            return self.word(t.name)
        if isinstance(t, Pi):
            return self._pi(t)
        if isinstance(t, Lam):
            return self._lam(t)
        if isinstance(t, App):
            return self._app(t)
        return str(t)

    def _head_args(self, t: Term) -> Tuple[Term, List[Term]]:
        args: List[Term] = []
        while isinstance(t, App):
            args.append(t.arg)
            t = t.fn
        args.reverse()
        return t, args

    def _app(self, t: App) -> str:
        head, args = self._head_args(t)
        if not isinstance(head, Const):
            return f"{self.gen(head)} {self.gen(args[0])}" if args else self.gen(head)
        d = self.kb.decls.get(head.name)
        name = head.name
        vis = args[d.implicit:] if d and d.implicit else args
        # 连接子 → 语法公式
        if name in ('And', 'Or', 'Imp', 'Not', 'IfElse', 'Assert', 'Refute'):
            return self._conn(name, vis)
        if name in ('All', 'Ex'):
            return self._quant(name, args, vis)
        if name == 'Pred' and len(vis) == 2:
            return f"{self.gen(vis[1])} 是 {self.gen(vis[0])}"
        if name == 'IsInst' and len(vis) == 2:
            return f"{self.gen(vis[1])} 是 {self.gen(vis[0])}"
        if name == 'Eq' and len(vis) == 2:
            return f"{self.gen(vis[0])} 等于 {self.gen(vis[1])}"
        if name == 'DeIntersect' and len(vis) == 2:
            return f"{self.gen(vis[0])} 的 {self.gen(vis[1])}"
        if name == 'DeArg' and len(vis) == 2:
            return f"{self.gen(vis[0])} 的 {self.gen(vis[1])}"
        # 普通谓词 / 函数 / 关系
        w = self.word(name)
        if len(vis) == 1:
            # 结果是命题 → “是”（谓述）；否则是函数 → “的”（论元填充）
            if self._is_prop_result(d):
                return f"{self.gen(vis[0])} 是 {w}"
            return f"{self.gen(vis[0])} 的 {w}"
        if len(vis) == 2:
            return f"{self.gen(vis[0])} {w} {self.gen(vis[1])}"
        return ' '.join([w] + [self.gen(a) for a in vis])

    def _is_prop_result(self, d) -> bool:
        if d is None:
            return False
        ty = d.ty
        while isinstance(ty, Pi):
            ty = ty.cod
        return isinstance(ty, Sort) and ty.name == 'Prop'

    def _conn(self, name: str, vis: List[Term]) -> str:
        key = {'And': 'and', 'Or': 'or', 'Imp': 'imp', 'Not': 'not',
               'IfElse': 'ifelse', 'Assert': 'assert', 'Refute': 'refute'}[name]
        choices = FORMULA_CHOICES[key]
        fname = choices.get(self.style) or choices['plain']
        if name == 'And':
            return FORMULA_TEMPLATES[fname].format(A=self.gen(vis[0]), B=self.gen(vis[1]))
        if name == 'Or':
            return FORMULA_TEMPLATES[fname].format(A=self.gen(vis[0]), B=self.gen(vis[1]))
        if name == 'Not':
            return FORMULA_TEMPLATES['否定'].format(P=self.gen(vis[0]))
        if name == 'Assert':
            return FORMULA_TEMPLATES['断言'].format(P=self.gen(vis[0]))
        if name == 'Refute':
            return FORMULA_TEMPLATES['反驳'].format(P=self.gen(vis[0]))
        if name == 'Imp':
            P, Q = self.gen(vis[0]), self.gen(vis[1])
            if fname == '只有-才':
                # 只有 Q 才 P  ≡  P → Q
                return FORMULA_TEMPLATES['只有-才'].format(P=Q, Q=P)
            if fname == '之所以-是因为':
                return FORMULA_TEMPLATES['之所以-是因为'].format(P=P, Q=Q)
            return FORMULA_TEMPLATES['如果-那么'].format(P=P, Q=Q)
        if name == 'IfElse':
            return FORMULA_TEMPLATES['如果-那么-否则'].format(
                P=self.gen(vis[0]), Q=self.gen(vis[1]), R=self.gen(vis[2]))
        return ' '.join(self.gen(a) for a in vis)

    def _quant(self, name: str, args: List[Term], vis: List[Term]) -> str:
        pred = vis[-1] if vis else None
        alpha = args[1] if (self.kb.decls[name].implicit and len(args) > 1) else None
        if not isinstance(pred, Lam):
            return f"{'任意' if name == 'All' else '存在'} {self.gen(alpha) if alpha else ''} " \
                   f"{self.gen(pred)}"
        var, dom, body = pred.var, pred.dom, pred.body
        head = '任意' if name == 'All' else '存在'
        # 假设形式：∀ x, P x → Q   /   ∃ x, P x ∧ Q
        desc = None
        inner = body
        if name == 'All' and isinstance(body, Pi) and body.var not in free_vars(body.cod):
            hyp, inner = body.dom, body.cod
            desc = self._pred_desc(hyp, var)
        elif name == 'Ex' and isinstance(body, App):
            h, a = self._head_args(body)
            if isinstance(h, Const) and h.name == 'And' and len(a) == 2:
                desc = self._pred_desc(a[0], var)
                inner = a[1]
        if desc is None:
            desc = self.gen(dom)
        return f"{head} {desc} {var}，{self.gen(inner)}"

    def _pred_desc(self, hyp: Term, var: str) -> str:
        """把 P x 还原成量词/修饰槽位里的谓词描述（去掉已绑定的变量）"""
        if isinstance(hyp, App):
            h, a = self._head_args(hyp)
            idx = [k for k, x in enumerate(a)
                   if isinstance(x, Var) and x.name == var]
            if len(idx) == 1:
                rest = [x for k, x in enumerate(a) if k != idx[0]]
                t: Term = h
                for x in rest:
                    t = App(t, x)
                return self._gen_partial(t)
            if len(a) == 1 and isinstance(a[0], Var) and a[0].name == var:
                return self.gen(h)
        return self.gen(hyp)

    def _gen_partial(self, t: Term) -> str:
        """部分应用（谓词）渲染成修饰语：Gt 2 → “大于 2”"""
        if not isinstance(t, App):
            return self.gen(t)
        h, a = self._head_args(t)
        if not isinstance(h, Const):
            return self.gen(t)
        d = self.kb.decls.get(h.name)
        if d is None:
            return self.gen(t)
        arity = 0
        ty = d.ty
        while isinstance(ty, Pi):
            arity += 1
            ty = ty.cod
        vis = a[d.implicit:] if d.implicit else a
        if len(vis) >= arity:
            return self.gen(t)
        w = self.word(h.name)
        if not vis:
            return w
        return ' '.join([w] + [self.gen(x) for x in vis])

    def _pi(self, t: Pi) -> str:
        if t.var is None or t.var not in free_vars(t.cod):
            return f"如果 {self.gen(t.dom)} 那么 {self.gen(t.cod)}"
        return f"任意 {self.gen(t.dom)} {t.var}，{self.gen(t.cod)}"

    def _lam(self, t: Lam) -> str:
        """λ 还原成名词短语：λx. P x ∧ Q x → “P 的 Q”；否则退化为量词句（已知缺口）"""
        body = t.body
        if isinstance(body, App):
            h, a = self._head_args(body)
            if isinstance(h, Const) and h.name == 'And' and len(a) == 2:
                d1 = self._pred_desc(a[0], t.var)
                d2 = self._pred_desc(a[1], t.var)
                if d1 != self.gen(a[0]) or d2 != self.gen(a[1]):
                    return f"{d1} 的 {d2}"
        self.warnings.append('λ 未能还原为名词短语，退化为量词句（语义不同）')
        return f"任意 {self.gen(t.dom)} {t.var}，{self.gen(t.body)}"
