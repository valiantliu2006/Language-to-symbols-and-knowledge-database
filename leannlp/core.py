# -*- coding: utf-8 -*-
"""
core.py —— 项 / 类型 / 语境 / 合一（迷你依赖类型前端内核）

设计要点
--------
* 项与类型同一语法树（依赖类型论惯例）。
* 语境 Ctx 是望远镜 telescope：(x₁ : A₁) (x₂ : A₂(x₁)) …
* 元变量 Meta 代表“待定意义位”。词和语法公式只产生元变量，
  意义由后续知识库匹配确定（kb.py），因此意义不依赖词本身。
* unify 实现一阶模式合一 + 出现检查 + 作用域检查。
* 本内核只是前端，Lean 才是类型检查的权威。
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, List, Optional, Set, Tuple

# ------------------------------------------------------------------ 项

class Term:
    __slots__ = ()


@dataclass(frozen=True)
class Sort(Term):
    name: str            # 'Prop' | 'Type'


@dataclass(frozen=True)
class Var(Term):
    name: str


@dataclass(frozen=True)
class Const(Term):
    name: str            # 符号名（知识库声明名）


@dataclass(frozen=True)
class Pi(Term):
    var: Optional[str]   # None 表示非依赖箭头 A → B
    dom: Term
    cod: Term
    implicit: bool = False   # 隐式参数：应用时自动插入待定元变量


@dataclass(frozen=True)
class Lam(Term):
    var: str
    dom: Term
    body: Term


@dataclass(frozen=True)
class App(Term):
    fn: Term
    arg: Term


@dataclass(frozen=True)
class Meta(Term):
    id: int              # id < 0 为模式占位符，实例化时替换为新鲜元变量


@dataclass(frozen=True)
class NatLit(Term):
    n: int


PROP = Sort('Prop')
TYPE = Sort('Type')


def arrow(a: Term, b: Term) -> Pi:
    return Pi(None, a, b)


def pi(v: str, a: Term, b: Term) -> Pi:
    return Pi(v, a, b)


def ipi(v: str, a: Term, b: Term) -> Pi:
    """隐式参数 Pi（应用时自动插入待定元变量）"""
    return Pi(v, a, b, True)


def apps(f: Term, *args: Term) -> Term:
    for a in args:
        f = App(f, a)
    return f


# ------------------------------------------------------------------ 遍历

def free_vars(t: Term, acc: Optional[Set[str]] = None) -> Set[str]:
    if acc is None:
        acc = set()
    if isinstance(t, Var):
        acc.add(t.name)
    elif isinstance(t, App):
        free_vars(t.fn, acc)
        free_vars(t.arg, acc)
    elif isinstance(t, Pi):
        free_vars(t.dom, acc)
        if t.var is None:
            free_vars(t.cod, acc)
        else:
            sub: Set[str] = set()
            free_vars(t.cod, sub)
            sub.discard(t.var)
            acc |= sub
    elif isinstance(t, Lam):
        free_vars(t.dom, acc)
        sub = set()
        free_vars(t.body, sub)
        sub.discard(t.var)
        acc |= sub
    return acc


def metas_of(t: Term, acc: Optional[Set[int]] = None) -> Set[int]:
    if acc is None:
        acc = set()
    if isinstance(t, Meta):
        acc.add(t.id)
    elif isinstance(t, App):
        metas_of(t.fn, acc)
        metas_of(t.arg, acc)
    elif isinstance(t, Pi):
        metas_of(t.dom, acc)
        metas_of(t.cod, acc)
    elif isinstance(t, Lam):
        metas_of(t.dom, acc)
        metas_of(t.body, acc)
    return acc


_counter = [0]


def fresh_name(base: str = 'x') -> str:
    _counter[0] += 1
    return f"{base}{_counter[0]}"


def subst(t: Term, var: str, val: Term) -> Term:
    """捕获避免的代入 t[var := val]"""
    if isinstance(t, Var):
        return val if t.name == var else t
    if isinstance(t, (Sort, Const, Meta, NatLit)):
        return t
    if isinstance(t, App):
        return App(subst(t.fn, var, val), subst(t.arg, var, val))
    if isinstance(t, Pi):
        dom = subst(t.dom, var, val)
        if t.var is None:
            # 非依赖箭头 A → B：余域里仍可能出现被代入的变量，必须继续代入
            return Pi(None, dom, subst(t.cod, var, val), t.implicit)
        if t.var == var:
            return Pi(t.var, dom, t.cod, t.implicit)
        if t.var in free_vars(val):
            nv = fresh_name(t.var)
            return Pi(nv, dom, subst(subst(t.cod, t.var, Var(nv)), var, val), t.implicit)
        return Pi(t.var, dom, subst(t.cod, var, val), t.implicit)
    if isinstance(t, Lam):
        dom = subst(t.dom, var, val)
        if t.var == var:
            return Lam(t.var, dom, t.body)
        if t.var in free_vars(val):
            nv = fresh_name(t.var)
            return Lam(nv, dom, subst(subst(t.body, t.var, Var(nv)), var, val))
        return Lam(t.var, dom, subst(t.body, var, val))
    return t


def zonk(t: Term, sol: Dict[int, Term]) -> Term:
    """把已解元变量代入"""
    if isinstance(t, Meta):
        if t.id in sol:
            return zonk(sol[t.id], sol)
        return t
    if isinstance(t, App):
        return App(zonk(t.fn, sol), zonk(t.arg, sol))
    if isinstance(t, Pi):
        return Pi(t.var, zonk(t.dom, sol), zonk(t.cod, sol), t.implicit)
    if isinstance(t, Lam):
        return Lam(t.var, zonk(t.dom, sol), zonk(t.body, sol))
    return t


# ------------------------------------------------------------------ 语境

@dataclass(frozen=True)
class CtxEntry:
    name: str
    ty: Term
    kind: str = 'var'    # 'var' 变量（绑定） | 'hyp' 假设（条件）


Ctx = Tuple[CtxEntry, ...]


def ctx_get(ctx: Ctx, name: str) -> Optional[Term]:
    for e in reversed(ctx):
        if e.name == name:
            return e.ty
    return None


def ctx_add(ctx: Ctx, name: str, ty: Term, kind: str = 'var') -> Ctx:
    return ctx + (CtxEntry(name, ty, kind),)


def ctx_names(ctx: Ctx) -> List[str]:
    return [e.name for e in ctx]


def ctx_merge(c1: Ctx, c2: Ctx, st: 'State') -> Optional[Ctx]:
    """语境统一：同名条目类型必须可合一，且依赖顺序可拓扑排序。"""
    d: Dict[str, CtxEntry] = {}
    for e in c1:
        d[e.name] = e
    for e in c2:
        if e.name in d:
            old = d[e.name]
            if old.kind != e.kind:
                st.note(f"语境冲突：{e.name} 同时是变量与假设")
                return None
            if not st.unify(old.ty, e.ty):
                st.note(f"语境冲突：{e.name} 的类型不可合一")
                return None
            d[e.name] = CtxEntry(e.name, st.zonk(old.ty), old.kind)
        else:
            d[e.name] = e
    # 拓扑排序：类型的自由变量必须先出现
    deps = {n: (free_vars(st.zonk(e.ty)) & set(d)) - {n} for n, e in d.items()}
    out: List[CtxEntry] = []
    done: Set[str] = set()
    progress = True
    while progress and len(out) < len(d):
        progress = False
        for n, e in d.items():
            if n in done:
                continue
            if deps[n] <= done:
                out.append(e)
                done.add(n)
                progress = True
    if len(out) < len(d):
        st.note("语境冲突：存在循环依赖")
        return None
    return tuple(out)


# ------------------------------------------------------------------ 状态与合一

class State:
    """合一器 + 元变量表 + 常量环境"""

    def __init__(self) -> None:
        self.meta_ty: Dict[int, Term] = {}
        self.meta_allowed: Dict[int, FrozenSet[str]] = {}
        self.meta_origin: Dict[int, str] = {}
        self.meta_tags: Dict[int, FrozenSet[str]] = {}
        self.meta_ph_tags: Dict[int, FrozenSet[str]] = {}
        self.sol: Dict[int, Term] = {}
        self._n = 0
        self.const_env: Dict[str, Term] = {}
        self.notes: List[str] = []

    # -- 快照 / 回滚（搜索与匹配需要回溯）
    def snapshot(self):
        return (dict(self.sol), dict(self.meta_ty), dict(self.meta_allowed),
                dict(self.meta_origin), dict(self.meta_tags), dict(self.meta_ph_tags))

    def restore(self, snap) -> None:
        self.sol = dict(snap[0])
        self.meta_ty = dict(snap[1])
        self.meta_allowed = dict(snap[2])
        self.meta_origin = dict(snap[3])
        self.meta_tags = dict(snap[4])
        self.meta_ph_tags = dict(snap[5])

    # -- 元变量
    def fresh_meta(self, ty: Term, allowed: Optional[Iterable[str]] = None,
                   origin: str = '', tags: FrozenSet[str] = frozenset()) -> Meta:
        self._n += 1
        m = Meta(self._n)
        self.meta_ty[self._n] = ty
        self.meta_allowed[self._n] = frozenset(allowed or ())
        self.meta_origin[self._n] = origin
        self.meta_tags[self._n] = frozenset(tags)
        return m

    def instantiate(self, pattern: Term, allowed=None, origin: str = '') -> Term:
        """把模式中的负 id 占位符换成新鲜元变量"""
        if isinstance(pattern, Meta) and pattern.id < 0:
            return self.fresh_meta(TYPE, allowed, origin)
        if isinstance(pattern, App):
            return App(self.instantiate(pattern.fn, allowed, origin),
                       self.instantiate(pattern.arg, allowed, origin))
        if isinstance(pattern, Pi):
            return Pi(pattern.var,
                      self.instantiate(pattern.dom, allowed, origin),
                      self.instantiate(pattern.cod, allowed, origin),
                      pattern.implicit)
        if isinstance(pattern, Lam):
            return Lam(pattern.var,
                       self.instantiate(pattern.dom, allowed, origin),
                       self.instantiate(pattern.body, allowed, origin))
        return pattern

    def note(self, msg: str) -> None:
        if msg not in self.notes:
            self.notes.append(msg)

    # -- 规范化
    def zonk(self, t: Term) -> Term:
        return zonk(t, self.sol)

    def whnf(self, t: Term) -> Term:
        t = self.zonk(t)
        while isinstance(t, App) and isinstance(t.fn, Lam):
            t = self.zonk(subst(t.fn.body, t.fn.var, t.arg))
        return t

    # -- 合一
    def solve(self, mid: int, t: Term) -> bool:
        t = self.zonk(t)
        if mid in metas_of(t):
            return False                      # 出现检查
        if not free_vars(t) <= self.meta_allowed.get(mid, frozenset()):
            return False                      # 作用域检查
        self.sol[mid] = t
        return True

    def unify(self, a: Term, b: Term) -> bool:
        a = self.whnf(a)
        b = self.whnf(b)
        if a == b:
            return True
        if isinstance(a, Meta):
            return self.solve(a.id, b)
        if isinstance(b, Meta):
            return self.solve(b.id, a)
        if isinstance(a, Sort) and isinstance(b, Sort):
            return a.name == b.name
        if isinstance(a, Var) and isinstance(b, Var):
            return a.name == b.name
        if isinstance(a, Const) and isinstance(b, Const):
            return a.name == b.name
        if isinstance(a, NatLit) and isinstance(b, NatLit):
            return a.n == b.n
        if isinstance(a, Pi) and isinstance(b, Pi):
            if not self.unify(a.dom, b.dom):
                return False
            va = a.var or fresh_name('u')
            vb = b.var or fresh_name('u')
            nv = fresh_name('u')
            ca = subst(a.cod, va, Var(nv)) if va in free_vars(a.cod) else a.cod
            cb = subst(b.cod, vb, Var(nv)) if vb in free_vars(b.cod) else b.cod
            return self.unify(ca, cb)
        if isinstance(a, Lam) and isinstance(b, Lam):
            if not self.unify(a.dom, b.dom):
                return False
            nv = fresh_name(a.var)
            return self.unify(subst(a.body, a.var, Var(nv)),
                              subst(b.body, b.var, Var(nv)))
        if isinstance(a, App) and isinstance(b, App):
            return self.unify(a.fn, b.fn) and self.unify(a.arg, b.arg)
        return False

    # -- 类型推断（前端自检，Lean 为权威）
    def infer(self, ctx: Ctx, t: Term) -> Optional[Term]:
        if isinstance(t, Sort):
            return TYPE
        if isinstance(t, NatLit):
            return Const('Nat')          # 字面量的类型是 Nat（不是 Nat 的类型）
        if isinstance(t, Var):
            return ctx_get(ctx, t.name)
        if isinstance(t, Const):
            return self.const_env.get(t.name)
        if isinstance(t, Meta):
            return self.meta_ty.get(t.id)
        if isinstance(t, Pi):
            cs = self.infer(ctx, t.cod)
            if isinstance(cs, Sort) and cs.name == 'Prop':
                return PROP                    # 命题的蕴含仍是命题（Prop 不可预测）
            return TYPE
        if isinstance(t, Lam):
            b = self.infer(ctx_add(ctx, t.var, t.dom), t.body)
            return None if b is None else Pi(t.var, t.dom, b)
        if isinstance(t, App):
            ft = self.infer(ctx, t.fn)
            if ft is None:
                return None
            ft = self.whnf(ft)
            at = self.infer(ctx, t.arg)
            if at is None:
                return None
            # 先直接合一（项里已含隐式参数时走这条）；失败且首参是隐式参数时才补一个
            snap = self.snapshot()
            if isinstance(ft, Pi) and self.unify(ft.dom, at):
                return self.zonk(subst(ft.cod, ft.var, t.arg)) if ft.var else self.zonk(ft.cod)
            self.restore(snap)
            if isinstance(ft, Pi) and ft.implicit:
                m = self.fresh_meta(ft.dom, ctx_names(ctx), origin='<隐式参数>')
                return self.infer(ctx, App(App(t.fn, m), t.arg))
            return None
        return None

    def check(self, ctx: Ctx, t: Term, ty: Term) -> bool:
        got = self.infer(ctx, t)
        return got is not None and self.unify(got, ty)


# ------------------------------------------------------------------ 展示

def show(t: Term, prec: int = 0) -> str:
    """调试用的项打印（不是 Lean 语法，Lean 语法见 emit.py）"""
    if isinstance(t, Sort):
        return t.name
    if isinstance(t, Var):
        return t.name
    if isinstance(t, Const):
        return t.name
    if isinstance(t, Meta):
        return f"?{t.id}"
    if isinstance(t, NatLit):
        return str(t.n)
    if isinstance(t, App):
        s = f"{show(t.fn, 2)} {show(t.arg, 3)}"
        return f"({s})" if prec > 2 else s
    if isinstance(t, Lam):
        s = f"fun ({t.var} : {show(t.dom)}) => {show(t.body)}"
        return f"({s})" if prec > 0 else s
    if isinstance(t, Pi):
        if t.var is None or t.var not in free_vars(t.cod):
            s = f"{show(t.dom, 1)} → {show(t.cod, 0)}"
            return f"({s})" if prec > 0 else s
        s = f"∀ ({t.var} : {show(t.dom)}), {show(t.cod)}"
        return f"({s})" if prec > 0 else s
    return str(t)


def show_ctx(ctx: Ctx) -> str:
    if not ctx:
        return "∅"
    return ", ".join(f"{e.name} : {show(e.ty)}" + (" 〔假设〕" if e.kind == 'hyp' else "")
                     for e in ctx)
