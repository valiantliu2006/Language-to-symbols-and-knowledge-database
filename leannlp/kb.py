# -*- coding: utf-8 -*-
"""
kb.py —— 知识库与意义解析

知识库 = 一组声明（类型 + 标签 + Lean 名 + 记号）。
意义解析（resolve）：把句子里“待定意义位”（元变量）拿去和声明做**类型匹配**，
匹配成功即确定意义；匹配不到 → 额外设定；匹配到多个 → 歧义报告。

因此：意义不来自词，而来自“类型 × 标签 × 语境”的匹配结果。
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, List, Optional, Tuple

from .core import (PROP, TYPE, App, Const, Ctx, Meta, NatLit, Pi, State, Term, Var,
                   arrow, ctx_get, ipi, metas_of, pi, show, subst)

NAT = Const('Nat')


# ------------------------------------------------------------------ 声明

@dataclass(frozen=True)
class Notation:
    kind: str            # app | infix | prefix | binder | id | pred_apply
    sym: str = ''
    prec: int = 50
    right: bool = False


@dataclass
class Decl:
    name: str
    lean: str
    ty: Term
    tags: FrozenSet[str] = frozenset()
    notation: Optional[Notation] = None
    implicit: int = 0            # 前置隐式参数个数（生成 Lean 时用 @）
    kind: str = 'const'          # const | type | lemma
    priority: int = 0
    note: str = ''


@dataclass
class Issue:
    kind: str                    # ambiguous | unset | ctx_missing
    origin: str
    ty: str
    candidates: List[str] = field(default_factory=list)
    detail: str = ''


class KB:
    def __init__(self, name: str, decls: List[Decl], prelude: str = '') -> None:
        self.name = name
        self.decls: Dict[str, Decl] = {d.name: d for d in decls}
        self.prelude = prelude

    def types_by_tags(self, tags) -> List[Decl]:
        t = frozenset(tags)
        return [d for d in self.decls.values() if d.kind == 'type' and d.tags & t]

    def register(self, st: State) -> None:
        for d in self.decls.values():
            st.const_env[d.name] = d.ty

    def score(self, d: Decl, tags: FrozenSet[str], ph_tags: FrozenSet[str]) -> int:
        s = d.priority + 10 * len(d.tags & tags)
        if ph_tags and not (d.tags & ph_tags):
            s -= 100
        if d.kind == 'lemma':
            s -= 50
        return s


# ------------------------------------------------------------------ 意义解析

def resolve(term: Term, st: State, kb: KB, max_round: int = 8) -> Tuple[Term, List[Issue]]:
    """把未解元变量与知识库声明做类型匹配，确定意义。"""
    issues: List[Issue] = []
    for _ in range(max_round):
        pending = sorted(metas_of(st.zonk(term)) - set(st.sol))
        if not pending:
            break
        progressed = False
        for mid in pending:
            if mid in st.sol:
                continue
            ty = st.zonk(st.meta_ty.get(mid, TYPE))
            tags = st.meta_tags.get(mid, frozenset())
            ph_tags = st.meta_ph_tags.get(mid, frozenset())
            allowed = st.meta_allowed.get(mid, frozenset())
            origin = st.meta_origin.get(mid, '')
            cands: List[Tuple[int, Decl, tuple]] = []
            for d in kb.decls.values():
                snap = st.snapshot()
                dty = st.instantiate(d.ty, allowed, origin=d.name)
                if st.unify(ty, dty):
                    cands.append((kb.score(d, tags, ph_tags), d, st.snapshot()))
                st.restore(snap)
            if not cands:
                issues.append(Issue('unset', origin, show(ty), [],
                                    f"知识库「{kb.name}」中没有类型为 {show(ty)} 的声明"))
                continue
            cands.sort(key=lambda x: (-x[0], x[1].name))
            best_score = cands[0][0]
            ties = [c for c in cands if c[0] == best_score]
            if len(ties) > 1:
                issues.append(Issue('ambiguous', origin, show(ty),
                                    [c[1].name for c in ties],
                                    "多个声明类型相同且标签无法区分，需要额外设定"))
            st.restore(cands[0][2])
            st.sol[mid] = Const(cands[0][1].name)
            progressed = True
        if not progressed:
            break
    return st.zonk(term), issues


# ------------------------------------------------------------------ 知识库链接（前提选择）

@dataclass
class Link:
    lemma: str
    lean: str
    premises: List[Term]        # 未能由语境 discharged 的前提
    score: int


def _split_pi(ty: Term):
    """拆成 (前提列表, 结论)"""
    pre, cur = [], ty
    while isinstance(cur, Pi):
        pre.append(cur.dom)
        cur = cur.cod
    return pre, cur


def link(goal: Term, ctx: Ctx, st: State, kb: KB) -> List[Link]:
    """语境匹配：找结论可与目标合一、且前提尽量由语境承担的引理。"""
    out: List[Link] = []
    for d in kb.decls.values():
        if d.kind != 'lemma':
            continue
        snap = st.snapshot()
        lty = st.instantiate(d.ty, ctx_names(ctx), origin=d.name)
        pre, concl = _split_pi(lty)
        if not st.unify(concl, goal):
            st.restore(snap)
            continue
        open_pre: List[Term] = []
        ok = True
        for p in pre:
            p = st.zonk(p)
            hit = False
            for e in ctx:
                s2 = st.snapshot()
                if st.unify(p, e.ty):
                    hit = True
                    break
                st.restore(s2)
            if not hit:
                open_pre.append(p)
        if not ok:
            st.restore(snap)
            continue
        out.append(Link(d.name, d.lean, open_pre, 100 - 10 * len(open_pre)))
        st.restore(snap)
    out.sort(key=lambda l: -l.score)
    return out


def ctx_names(ctx: Ctx):
    return [e.name for e in ctx]


# ------------------------------------------------------------------ 内置数学库

def _nat_pred(name, lean, tags, note=''):
    return Decl(name, lean, arrow(NAT, PROP), frozenset(tags), None, 0, 'const', 0, note)


def _rel(name, lean, sym, tags):
    return Decl(name, lean, arrow(NAT, arrow(NAT, PROP)), frozenset(tags),
                Notation('infix', sym, 50), 0, 'const')


def _op(name, lean, sym, prec, tags):
    return Decl(name, lean, arrow(NAT, arrow(NAT, NAT)), frozenset(tags),
                Notation('infix', sym, prec), 0, 'const')


MATH_PRELUDE = """namespace ZHLang

def Assert (P : Prop) : Prop := P
def Refute (P : Prop) : Prop := ¬ P
def Pred {α : Type} (p : α → Prop) (a : α) : Prop := p a
def Imp (P Q : Prop) : Prop := P → Q
def IfElse (P Q R : Prop) : Prop := (P → Q) ∧ (¬ P → R)
def All {α : Type} (p : α → Prop) : Prop := ∀ x, p x
def DeIntersect {α : Type} (m h : α → Prop) : α → Prop := fun x => m x ∧ h x
def DeArg {α : Type} {β : Type} (a : α) (f : α → β) : β := f a

def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ k < n, 2 ≤ k → ¬ (k ∣ n)
def Even (n : Nat) : Prop := ∃ k ≤ n, n = k + k
def Odd (n : Nat) : Prop := ∃ k ≤ n, n = 2 * k + 1
def Composite (n : Nat) : Prop := ∃ a ≤ n, ∃ b ≤ n, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b
def Sq (n : Nat) : Nat := n * n

instance (n : Nat) : Decidable (Prime n) := by unfold Prime; infer_instance
instance (n : Nat) : Decidable (Even n) := by unfold Even; infer_instance
instance (n : Nat) : Decidable (Odd n) := by unfold Odd; infer_instance
instance (n : Nat) : Decidable (Composite n) := by unfold Composite; infer_instance

theorem prime_ge_two : ∀ n : Nat, Prime n → 2 ≤ n := by intro n h; exact h.1
theorem prime_two : Prime 2 := by decide
theorem not_prime_zero : ¬ Prime 0 := by decide
theorem not_prime_one : ¬ Prime 1 := by decide
theorem dvd_refl : ∀ n : Nat, n ∣ n := by intro n; exact Nat.dvd_refl n
theorem even_double : ∀ n : Nat, Even (n + n) := by
  intro n; unfold Even; refine ⟨n, ?_⟩; omega
theorem lt_irrefl : ∀ n : Nat, ¬ (n < n) := by intro n; exact Nat.lt_irrefl n

end ZHLang

open ZHLang
"""


def math_kb() -> KB:
    d: List[Decl] = [
        Decl('Nat', 'Nat', TYPE, frozenset({'dom:number', 'sem:nat'}), None, 0, 'type', 0,
             '自然数'),

        # 逻辑与结构（意义由匹配决定，这里只登记类型形状）
        Decl('Eq', 'Eq', ipi('α', TYPE, pi('a', Var('α'), pi('b', Var('α'), PROP))),
             frozenset({'rel:eq'}), Notation('infix', '=', 50), 1),
        Decl('Pred', 'Pred', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP),
                                               pi('a', Var('α'), PROP))),
             frozenset({'rel:pred'}), Notation('pred_apply'), 1),
        Decl('IsInst', 'IsInst', ipi('α', TYPE, pi('B', TYPE, pi('a', Var('α'), Var('B')))),
             frozenset({'rel:inst'}), Notation('ascribe'), 1,
             note='实例读法：渲染为 (a : B)，由 Lean 做类型归属检查'),
        Decl('All', 'All', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP), PROP)),
             frozenset({'quant:all'}), Notation('binder', '∀'), 1),
        Decl('Ex', 'Exists', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP), PROP)),
             frozenset({'quant:ex'}), Notation('binder', '∃'), 1),
        Decl('And', 'And', arrow(PROP, arrow(PROP, PROP)), frozenset({'conn:and'}),
             Notation('infix', '∧', 35)),
        Decl('Or', 'Or', arrow(PROP, arrow(PROP, PROP)), frozenset({'conn:or'}),
             Notation('infix', '∨', 30)),
        Decl('Imp', 'Imp', arrow(PROP, arrow(PROP, PROP)), frozenset({'conn:imp'}),
             Notation('infix', '→', 25, right=True)),
        Decl('Not', 'Not', arrow(PROP, PROP), frozenset({'conn:not'}),
             Notation('prefix', '¬', 40)),
        Decl('IfElse', 'IfElse', arrow(PROP, arrow(PROP, arrow(PROP, PROP))),
             frozenset({'conn:ifelse'}), Notation('app')),
        Decl('Assert', 'Assert', arrow(PROP, PROP), frozenset({'conn:assert'}),
             Notation('id')),
        Decl('Refute', 'Refute', arrow(PROP, PROP), frozenset({'conn:refute'}),
             Notation('prefix', '¬', 40)),
        Decl('DeIntersect', 'DeIntersect',
             ipi('α', TYPE, pi('m', arrow(Var('α'), PROP),
                               pi('h', arrow(Var('α'), PROP), arrow(Var('α'), PROP)))),
             frozenset({'mod:isect'}), Notation('app'), 1),
        Decl('DeArg', 'DeArg',
             ipi('α', TYPE, ipi('β', TYPE, pi('a', Var('α'),
                                              pi('f', arrow(Var('α'), Var('β')), Var('β'))))),
             frozenset({'mod:arg'}), Notation('app'), 2),

        # 数论
        _nat_pred('Prime', 'Prime', {'sem:prime', 'dom:number'}),
        _nat_pred('Even', 'Even', {'sem:even', 'dom:number'}),
        _nat_pred('Odd', 'Odd', {'sem:odd', 'dom:number'}),
        _nat_pred('Composite', 'Composite', {'sem:composite', 'dom:number'}),
        _rel('Gt', 'GT.gt', '>', {'sem:gt', 'dom:number'}),
        _rel('Lt', 'LT.lt', '<', {'sem:lt', 'dom:number'}),
        _rel('Ge', 'GE.ge', '≥', {'sem:ge', 'dom:number'}),
        _rel('Le', 'LE.le', '≤', {'sem:le', 'dom:number'}),
        _rel('Dvd', 'Dvd.dvd', '∣', {'sem:dvd', 'dom:number'}),
        _op('Add', 'Nat.add', '+', 65, {'sem:add', 'dom:number'}),
        _op('Mul', 'Nat.mul', '*', 70, {'sem:mul', 'dom:number'}),
        Decl('Sq', 'Sq', arrow(NAT, NAT), frozenset({'sem:square', 'dom:number'}),
             Notation('app')),

        # 引理（供知识库链接）
        Decl('prime_ge_two', 'prime_ge_two',
             Pi('n', NAT, Pi(None, App(Const('Prime'), Var('n')),
                             App(App(Const('Le'), NatLit(2)), Var('n')))),
             frozenset({'sem:prime'}), None, 0, 'lemma'),
        Decl('prime_two', 'prime_two', App(Const('Prime'), NatLit(2)),
             frozenset({'sem:prime'}), None, 0, 'lemma'),
        Decl('not_prime_zero', 'not_prime_zero',
             App(Const('Not'), App(Const('Prime'), NatLit(0))),
             frozenset({'sem:prime'}), None, 0, 'lemma'),
        Decl('not_prime_one', 'not_prime_one',
             App(Const('Not'), App(Const('Prime'), NatLit(1))),
             frozenset({'sem:prime'}), None, 0, 'lemma'),
        Decl('dvd_refl', 'dvd_refl',
             Pi('n', NAT, App(App(Const('Dvd'), Var('n')), Var('n'))),
             frozenset({'sem:dvd'}), None, 0, 'lemma'),
        Decl('lt_irrefl', 'lt_irrefl',
             Pi('n', NAT, App(Const('Not'), App(App(Const('Lt'), Var('n')), Var('n')))),
             frozenset({'sem:lt'}), None, 0, 'lemma'),
    ]
    return KB('math', d, MATH_PRELUDE)


# ------------------------------------------------------------------ 外部库接口（桩）

MATHLIB_MAP = {
    # 词 → Mathlib 声明（切换知识库时只需替换这张表与 prelude）
    'Prime': 'Nat.Prime', 'Even': 'Even', 'Odd': 'Odd', 'Composite': 'Nat.Composite',
    'Dvd': 'Dvd.dvd', 'Sq': 'fun n : Nat => n ^ 2',
}


def mathlib_kb() -> KB:
    """外部数学库接口：类型形状与内置库一致，Lean 名换成 Mathlib。
    需要 Mathlib 环境才能验证；此处仅示范可插拔。"""
    kb = math_kb()
    kb.name = 'mathlib'
    for name, lean in MATHLIB_MAP.items():
        if name in kb.decls:
            kb.decls[name].lean = lean
    kb.prelude = "-- 需要 Mathlib：import Mathlib\n"
    return kb


ENG_PRELUDE = """namespace ZHLang
-- 工程库（桩）：量纲类型
structure Quantity (u : Unit) where
  val : Nat
inductive Unit : Type | length | mass | time
def Length : Type := Quantity Unit.length
def Mass : Type := Quantity Unit.mass
def Time : Type := Quantity Unit.time
def Speed : Type := Quantity Unit.length   -- 占位：应带量纲除法
end ZHLang
"""


def eng_kb() -> KB:
    """工程库接口（桩）：演示同一套机制换域使用。"""
    L, M, T = Const('Length'), Const('Mass'), Const('Time')
    d = [
        Decl('Length', 'Length', TYPE, frozenset({'dom:eng', 'sem:length'}), None, 0, 'type'),
        Decl('Mass', 'Mass', TYPE, frozenset({'dom:eng', 'sem:mass'}), None, 0, 'type'),
        Decl('Time', 'Time', TYPE, frozenset({'dom:eng', 'sem:time'}), None, 0, 'type'),
        Decl('Speed', 'Speed', TYPE, frozenset({'dom:eng', 'sem:speed'}), None, 0, 'type'),
        Decl('Eq', 'Eq', ipi('α', TYPE, pi('a', Var('α'), pi('b', Var('α'), PROP))),
             frozenset({'rel:eq'}), Notation('infix', '=', 50), 1),
        Decl('Pred', 'Pred', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP),
                                               pi('a', Var('α'), PROP))),
             frozenset({'rel:pred'}), Notation('pred_apply'), 1),
        Decl('IsInst', 'IsInst', ipi('α', TYPE, pi('B', TYPE, pi('a', Var('α'), Var('B')))),
             frozenset({'rel:inst'}), Notation('ascribe'), 1),
        Decl('All', 'All', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP), PROP)),
             frozenset({'quant:all'}), Notation('binder', '∀'), 1),
        Decl('Ex', 'Exists', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP), PROP)),
             frozenset({'quant:ex'}), Notation('binder', '∃'), 1),
        Decl('And', 'And', arrow(PROP, arrow(PROP, PROP)), frozenset({'conn:and'}),
             Notation('infix', '∧', 35)),
        Decl('Imp', 'Imp', arrow(PROP, arrow(PROP, PROP)), frozenset({'conn:imp'}),
             Notation('infix', '→', 25, right=True)),
        Decl('Not', 'Not', arrow(PROP, PROP), frozenset({'conn:not'}),
             Notation('prefix', '¬', 40)),
        Decl('DeIntersect', 'DeIntersect',
             ipi('α', TYPE, pi('m', arrow(Var('α'), PROP),
                               pi('h', arrow(Var('α'), PROP), arrow(Var('α'), PROP)))),
             frozenset({'mod:isect'}), Notation('app'), 1),
        Decl('DeArg', 'DeArg',
             ipi('α', TYPE, ipi('β', TYPE, pi('a', Var('α'),
                                              pi('f', arrow(Var('α'), Var('β')), Var('β'))))),
             frozenset({'mod:arg'}), Notation('app'), 2),
    ]
    return KB('eng', d, ENG_PRELUDE)


KBS = {'math': math_kb, 'mathlib': mathlib_kb, 'eng': eng_kb}
