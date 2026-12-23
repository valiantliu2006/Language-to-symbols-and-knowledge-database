# -*- coding: utf-8 -*-
"""
zhkb.layer2 —— 第二层：多个句子 → KB 扩充 + 概念依赖图

第一层：一个句子 → 一个 Lean 项（读懂句子）
第二层：多个句子 → 依赖图 + KB 扩充（搭建库）

名词复用判定（按用户要求：默认偏向复用，差别大才确认是复用）：
    新名 ∉ KB                  → 新建概念
    新名 ∈ KB 且 Jaccard 差异 > 阈值 → 名词复用（同名不同概念，需消歧标记）
    新名 ∈ KB 且 Jaccard 差异 ≤ 阈值 → 复用旧概念（这句是断言，不是定义）
"""
from dataclasses import dataclass, field
from typing import Optional
from core import KB, KBItem, Prop, CONCEPT, INSTANCE

DEF_MARKERS = ('称为', '定义为', '叫做', '称', '为', '把', '叫做是')
DEF_MARK_STRONG = ('称为', '定义为', '叫做', '把', '称')


@dataclass
class DefSentence:
    """定义句：新名 + 结构（依赖的概念/性质）"""
    text: str
    new_name: str
    structure: tuple           # 依赖的概念/性质名
    marked: bool               # 是否有构式标记
    marker: str = ''


@dataclass
class DefVerdict:
    new_name: str
    in_kb: bool
    action: str                # 'new' 新建 | 'reuse' 名词复用 | 'assert' 复用旧概念
    jaccard: Optional[float] = None
    reason: str = ''
    edges: tuple = ()


def jaccard(a: set, b: set) -> float:
    """边集合差异：1 - Jaccard 相似度。0 = 完全相同，1 = 完全不同。"""
    if not a and not b:
        return 0.0
    if not a or not b:
        return 1.0
    return round(1.0 - len(a & b) / len(a | b), 4)


class DepGraph:
    """概念依赖图：每条定义句贡献 [新名 → 结构中每个概念/性质] 的边"""

    def __init__(self):
        self.edges: dict[str, set] = {}

    def add(self, src: str, dst: str):
        self.edges.setdefault(src, set()).add(dst)

    def add_many(self, src: str, dsts):
        for d in dsts:
            self.add(src, d)

    def deps(self, name: str) -> set:
        return self.edges.get(name, set())

    def all_edges(self):
        return [(s, d) for s, ds in sorted(self.edges.items()) for d in sorted(ds)]

    def show(self):
        lines = []
        for s, d in self.all_edges():
            lines.append(f'  {s} → {d}')
        return '\n'.join(lines) if lines else '  （空）'


def judge(kb: KB, graph: DepGraph, d: DefSentence, threshold: float = 0.6) -> DefVerdict:
    """名词复用判定。默认偏向复用；结构差异大才确认是名词复用。
    「已在库里」= 在 KB 里，或本轮已被前一条定义句建过依赖边。"""
    in_kb = kb.get(d.new_name) is not None or bool(graph.deps(d.new_name))
    edges = tuple((d.new_name, s) for s in d.structure)
    if not in_kb:
        return DefVerdict(d.new_name, False, 'new', None,
                          f'「{d.new_name}」不在 KB 里 → 新建概念', edges)
    old = graph.deps(d.new_name)
    new = set(d.structure)
    j = jaccard(old, new)
    if j > threshold:
        return DefVerdict(d.new_name, True, 'reuse', j,
                          f'Jaccard 差异 {j:.2f} > 阈值 {threshold} → 名词复用（同名不同概念，需消歧标记）',
                          edges)
    return DefVerdict(d.new_name, True, 'assert', j,
                      f'Jaccard 差异 {j:.2f} ≤ 阈值 {threshold} → 复用旧概念（这句是断言，不是定义）',
                      edges)


def extract_def(text: str, lex_struct) -> Optional[DefSentence]:
    """从句子识别定义句。
    构式标记（称为/定义为/叫做/把…叫做/称…为）→ 定义言语行为。
    无标记但形如「X 是 ……的……」且 X 不在 KB → 弱定义候选。
    lex_struct: 可调用对象，返回句中出现的 KB 概念/性质名列表。
    """
    marker = ''
    for m in DEF_MARK_STRONG:
        if m in text:
            marker = m
            break
    structure = tuple(lex_struct(text))
    if marker:
        # 「称 A 为 B」/「把 A 叫做 B」→ 新名在标记之后
        tail = text.split(marker, 1)[1]
        new_name = tail.strip('，。、 ')
        for ch in ('为', '是'):
            if ch in new_name:
                new_name = new_name.split(ch, 1)[0]
        new_name = new_name.strip()
        return DefSentence(text, new_name, structure, True, marker)
    if '是' in text:
        head = text.split('是', 1)[0].strip()
        if head:
            return DefSentence(text, head, structure, False, '')
    return None
