# -*- coding: utf-8 -*-
"""
grammar.py —— 语法公式、语法栈、界标切分

语法公式本身**平凡、不带类型**：它只有
  * 界标（marker）：如果 / 那么 / 否则 / 一边 / 不但 / 只有 / 才 …
  * 槽位（slot）  ：对填入内容的**类型要求**
  * 结构标签 conn ：该公式产生一个“待定连接子”，意义仍由知识库匹配决定
倒装由 order（槽位重排）与 pre（前置连接子）表达，例如：
  只有 P 才 Q   →  Q → P          （order=(1,0)）
  除非 P 否则 Q →  ¬P → Q         （pre='not'）
  之所以 Q 是因为 P → P → Q        （order=(1,0)）
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Iterator, List, Optional, Sequence, Tuple, Union

from .core import Term, apps


# ------------------------------------------------------------------ 结构

@dataclass
class Slot:
    name: str
    mtype: Optional[str] = None      # 槽位要求的意义类型名（None 表示由上下文决定）
    binder: bool = False             # 该槽位引入绑定变量（进入语境）
    optional: bool = False


@dataclass
class Marker:
    words: Tuple[str, ...]
    optional: bool = False


Part = Union[Marker, Slot]


@dataclass
class Formula:
    name: str
    parts: Tuple[Part, ...]
    conn: Optional[str] = None       # 结构标签（意义类型名）
    kind: str = 'prop'               # prop | quant | task | cond
    verb: str = ''                   # 任务动词标签
    order: Optional[Tuple[int, ...]] = None
    pre: Optional[str] = None
    note: str = ''
    cost: int = 0


def M(*words, optional=False) -> Marker:
    return Marker(tuple(words), optional)


def S(name, mtype=None, binder=False, optional=False) -> Slot:
    return Slot(name, mtype, binder, optional)


# ------------------------------------------------------------------ 语法栈

@dataclass
class Frame:
    formula: str
    markers: List[Tuple[int, str]] = field(default_factory=list)   # (位置, 界标词)
    slots: List[Tuple[str, int, int]] = field(default_factory=list)  # (槽位名, 起, 止)
    closed: bool = False


class GrammarStack:
    """记录嵌套的语法公式帧，用于检查界标顺序、识别倒装与跨槽位依赖。"""

    def __init__(self) -> None:
        self.frames: List[Frame] = []

    def push(self, name: str) -> Frame:
        f = Frame(name)
        self.frames.append(f)
        return f

    def pop(self) -> Optional[Frame]:
        return self.frames.pop() if self.frames else None

    def top(self) -> Optional[Frame]:
        return self.frames[-1] if self.frames else None

    def depth(self) -> int:
        return len(self.frames)

    def snapshot(self) -> List[Frame]:
        return [Frame(f.formula, list(f.markers), list(f.slots), f.closed) for f in self.frames]

    def restore(self, snap: List[Frame]) -> None:
        self.frames = [Frame(f.formula, list(f.markers), list(f.slots), f.closed) for f in snap]

    def render(self) -> str:
        return ' > '.join(f.formula for f in self.frames) or '∅'


# ------------------------------------------------------------------ 界标切分

def segment(parts: Sequence[Part], tokens, i: int, j: int
            ) -> Iterator[Tuple[List[Tuple[str, int, int]], List[Tuple[int, str]]]]:
    """在 tokens[i:j) 内按公式的界标切分槽位。

    产出 (槽位区间列表, 实际用到的界标列表)。槽位必须非空。
    """
    def rec(idx: int, pos: int, slots, markers):
        if idx == len(parts):
            if pos == j:
                yield list(slots), list(markers)
            return
        part = parts[idx]
        if isinstance(part, Marker):
            if pos < j and tokens[pos].text in part.words:
                yield from rec(idx + 1, pos + 1, slots, markers + [(pos, tokens[pos].text)])
            if part.optional:
                yield from rec(idx + 1, pos, slots, markers)
            return
        nxt = parts[idx + 1] if idx + 1 < len(parts) else None
        if nxt is None:
            if pos < j:
                yield from rec(idx + 1, j, slots + [(part.name, pos, j)], markers)
            return
        if isinstance(nxt, Marker):
            for q in range(pos + 1, j + 1):
                if q < j and tokens[q].text in nxt.words:
                    yield from rec(idx + 1, q, slots + [(part.name, pos, q)], markers)
            if nxt.optional and pos < j:
                # 界标缺席：槽位延伸到末尾（仅当其后不再有必需界标）
                tail = parts[idx + 1:]
                if all(isinstance(p, Slot) or (isinstance(p, Marker) and p.optional) for p in tail):
                    yield from rec(idx + 1, j, slots + [(part.name, pos, j)], markers)
        # 相邻两个槽位（无界标分隔）不允许

    yield from rec(0, i, [], [])


# ------------------------------------------------------------------ 公式表

FORMULAS: List[Formula] = [
    # —— 蕴含（含倒装）
    Formula('如果-那么', (M('如果', '若', '假如', '倘若'), S('P', 'prop'),
                     M('那么', '则', '，'), S('Q', 'prop')),
            conn='imp', note='P → Q'),
    Formula('如果-那么-否则', (M('如果', '若'), S('P', 'prop'), M('那么', '则'),
                        S('Q', 'prop'), M('否则', '不然'), S('R', 'prop')),
            conn='ifelse', note='(P→Q) ∧ (¬P→R)'),
    Formula('只有-才', (M('只有', '唯有'), S('P', 'prop'),
                   M('才', '才能', '才会'), S('Q', 'prop')),
            conn='imp', order=(1, 0), note='倒装：Q → P'),
    Formula('除非-否则', (M('除非'), S('P', 'prop'), M('否则', '不然'), S('Q', 'prop')),
            conn='imp', pre='not', note='¬P → Q'),
    Formula('因为-所以', (M('因为', '由于'), S('P', 'prop'), M('所以', '因此'), S('Q', 'prop')),
            conn='imp', note='P → Q'),
    Formula('之所以-是因为', (M('之所以'), S('Q', 'prop'), M('是因为', '因为'), S('P', 'prop')),
            conn='imp', order=(1, 0), note='倒装：P → Q'),
    Formula('当-时', (M('当'), S('P', 'prop'), M('时', '的时候'), S('Q', 'prop')),
            conn='imp', note='P → Q'),

    # —— 合取 / 析取
    Formula('且', (S('A', 'prop'), M('且', '并且', '而且', '同时', '并'), S('B', 'prop')),
            conn='and', note='A ∧ B'),
    Formula('或', (S('A', 'prop'), M('或', '或者', '或是'), S('B', 'prop')),
            conn='or', note='A ∨ B'),
    Formula('一边-一边', (M('一边', '一面', '既'), S('A', 'prop'),
                     M('一边', '一面', '又'), S('B', 'prop')),
            conn='and', note='同时性：A ∧ B'),
    Formula('不但-而且', (M('不但', '不仅', '不光'), S('A', 'prop'),
                     M('而且', '并且', '还'), S('B', 'prop')),
            conn='and', note='递进：A ∧ B'),

    # —— 否定与断言标记
    Formula('否定', (M('不', '并非', '非', '没有'), S('P', 'prop')), conn='not', note='¬P'),
    Formula('断言', (S('P', 'prop'), M('正确', '成立', '对')), conn='assert', note='断言 P'),
    Formula('反驳', (S('P', 'prop'), M('错误', '不成立', '错')), conn='refute', note='¬P'),

    # —— 量词（槽位 x 引入绑定变量）
    Formula('全称', (M('任意', '所有', '每个', '任一', '凡是'), S('x', None, binder=True),
                  M('都', '均', '，', optional=True), S('P', 'prop')),
            conn='all', kind='quant', note='∀ x, P'),
    Formula('存在', (M('存在', '有', '至少有'), S('x', None, binder=True),
                  M('使得', '满足', '，', optional=True), S('P', 'prop')),
            conn='ex', kind='quant', note='∃ x, P'),

    # —— 条件（进入语境，作为任务的条件）
    Formula('设-则', (M('设', '已知', '假设', '假定'), S('H', 'prop'),
                   M('则', '那么', '，', optional=True), S('G', 'prop')),
            kind='cond', note='条件 H ⇒ 目标 G'),

    # —— 任务（动词标签决定要求的形状）
    Formula('证明', (M('证明', '求证', '证', '请证明'), S('P', 'prop')),
            kind='task', verb='prove', note='要求：给出 P 的证明'),
    Formula('验证', (M('验证', '判断', '判定', '检查'), S('P', 'prop')),
            kind='task', verb='verify', note='要求：判定 P 是否成立'),
    Formula('计算', (M('计算', '求', '算出', '求值'), S('e', 'nat_value')),
            kind='task', verb='compute', note='要求：给出数值'),
]

# 倒装提示：界标顺序反了时候选公式
INVERSION_HINTS = {
    ('那么', '如果'): '如果-那么（倒装：界标顺序为 如果…那么）',
    ('所以', '因为'): '因为-所以（倒装）',
    ('才', '只有'): '只有-才（倒装）',
    ('否则', '除非'): '除非-否则（倒装）',
}


def build_conn(f: Formula, slots, mk, apply_fn):
    """按公式把槽位内容拼成项。

    slots    : [(项, 类型)]，按槽位顺序
    mk(name) : 产生“待定连接子”，返回 (项, 类型)
    apply_fn : (head, head_ty, arg, arg_ty) -> (项, 类型) | None
    倒装由 order 重排槽位，由 pre 插入前置连接子（如 除非…否则 的 ¬）。
    """
    args = list(slots)
    if f.pre:
        h, hty = mk(f.pre)
        r = apply_fn(h, hty, args[0][0], args[0][1])
        if r is None:
            return None
        args = [r] + args[1:]
    if f.order:
        args = [args[i] for i in f.order]
    h, hty = mk(f.conn)
    for a, aty in args:
        r = apply_fn(h, hty, a, aty)
        if r is None:
            return None
        h, hty = r
    return h, hty
