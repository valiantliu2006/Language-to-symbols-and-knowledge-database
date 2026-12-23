# -*- coding: utf-8 -*-
"""
meaning.py —— 意义类型库

这里的“意义类型”不是词义，而是**类型的形状**（type pattern）。
词只声明“我可能是这种形状的东西”，具体是知识库里的哪一个声明，
由后续的类型匹配决定（kb.py）。因此意义不依赖词本身。

占位符（Meta 的负 id）表示“待定的类型”，可带标签约束，
约束在实例化时由知识库里的类型（如 Nat）来满足。
类型参数（α、β）一律是**隐式参数**：应用时自动插入待定元变量。
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, FrozenSet

from .core import PROP, TYPE, Meta, Pi, Var, arrow, ipi, pi


@dataclass(frozen=True)
class MeaningType:
    name: str
    ty: object                      # core.Term
    tags: FrozenSet[str] = frozenset()
    ph_tags: Dict[int, FrozenSet[str]] = field(default_factory=dict)
    note: str = ''
    reverse: bool = False           # 参数顺序是否与表面语序相反（如谓述 p a）


def _mk(name, ty, tags=(), ph_tags=None, note='', reverse=False):
    return MeaningType(name, ty, frozenset(tags), dict(ph_tags or {}), note, reverse)


# 占位符：-1 第一个待定类型，-2 第二个……（负 id 由实例化换成新鲜元变量）
A1, A2, A3 = Meta(-1), Meta(-2), Meta(-3)

MEANING_TYPES: Dict[str, MeaningType] = {m.name: m for m in [
    # ---- “是”的三种形状：等同 / 谓述 / 实例（由匹配区分）
    _mk('eq', ipi('α', TYPE, pi('a', Var('α'), pi('b', Var('α'), PROP))),
        {'rel:eq'}, note='等同：a = b'),
    _mk('pred', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP), pi('a', Var('α'), PROP))),
        {'rel:pred'}, note='谓述：p a（B 是性质）', reverse=True),
    _mk('inst', ipi('α', TYPE, pi('B', TYPE, pi('a', Var('α'), Var('B')))),
        {'rel:inst'}, note='实例：a : B（B 是类型，结果是类型归属而非命题）', reverse=True),

    # ---- 量词
    _mk('all', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP), PROP)),
        {'quant:all'}, note='全称：∀ x, p x'),
    _mk('ex', ipi('α', TYPE, pi('p', arrow(Var('α'), PROP), PROP)),
        {'quant:ex'}, note='存在：∃ x, p x'),

    # ---- 命题连接（语法公式用；公式本身无类型，只产生待定连接子）
    _mk('prop', PROP, {'shape:prop'}, {}, note='一个命题（槽位类型要求）'),
    _mk('and', arrow(PROP, arrow(PROP, PROP)), {'conn:and'}, note='合取'),
    _mk('or', arrow(PROP, arrow(PROP, PROP)), {'conn:or'}, note='析取'),
    _mk('imp', arrow(PROP, arrow(PROP, PROP)), {'conn:imp'}, note='蕴含'),
    _mk('not', arrow(PROP, PROP), {'conn:not'}, note='否定'),
    _mk('ifelse', arrow(PROP, arrow(PROP, arrow(PROP, PROP))), {'conn:ifelse'},
        note='如果-那么-否则：(P→Q) ∧ (¬P→R)'),
    _mk('assert', arrow(PROP, PROP), {'conn:assert'}, note='断言标记（不改变命题）'),
    _mk('refute', arrow(PROP, PROP), {'conn:refute'}, note='反驳标记（取否定）'),

    # ---- “的”的两种形状
    _mk('de_isect',
        ipi('α', TYPE, pi('m', arrow(Var('α'), PROP),
                          pi('h', arrow(Var('α'), PROP), arrow(Var('α'), PROP)))),
        {'mod:isect'}, note='属性交集：λx. m x ∧ h x'),
    _mk('de_arg',
        ipi('α', TYPE, ipi('β', TYPE, pi('a', Var('α'),
                                         pi('f', arrow(Var('α'), Var('β')), Var('β'))))),
        {'mod:arg'}, note='论元填充：f a'),

    # ---- 领域形状（占位符由知识库的类型按标签满足）
    _mk('unary_pred', arrow(A1, PROP), {'shape:pred1'}, {-1: frozenset({'dom:number'})},
        note='一元谓词（数论）'),
    _mk('unary_fn', arrow(A1, A2), {'shape:fn1'},
        {-1: frozenset({'dom:number'}), -2: frozenset({'dom:number'})},
        note='一元函数（数论）'),
    _mk('binary_rel', arrow(A1, arrow(A2, PROP)), {'shape:rel2'},
        {-1: frozenset({'dom:number'}), -2: frozenset({'dom:number'})},
        note='二元关系（数论）'),
    _mk('binary_fn', arrow(A1, arrow(A2, A3)), {'shape:fn2'},
        {-1: frozenset({'dom:number'}), -2: frozenset({'dom:number'}),
         -3: frozenset({'dom:number'})},
        note='二元运算（数论）'),
    _mk('any_type', TYPE, {'shape:type'}, {}, note='类型名词（denoting a type）'),
    _mk('nat_value', A1, {'shape:value'}, {-1: frozenset({'dom:number'})},
        note='一个数'),
]}


def get(name: str) -> MeaningType:
    if name not in MEANING_TYPES:
        raise KeyError(f"未知意义类型：{name}")
    return MEANING_TYPES[name]
