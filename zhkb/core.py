# -*- coding: utf-8 -*-
"""
zhkb.core —— 中文知识库引擎（第一层：一个句子 → 一个 Lean 项）

设计原则（按用户要求）：
  1. 词不自带固定语义：词条只带「候选意义类型模式 + 标签 + 语境要求」，
     意义由 匹配 × 知识库 决定。
  2. 连接词与前后两个 KB 项「共同」产生语义，不是单纯填公式。
     Lean 侧对应：class Shi (α β : Type) (rel : RelKind) (γ : outParam Type)。
  3. 确定性候选 + 相似度评分：候选集有限、可枚举、可复现；
     相似度只排序，绝不新增候选。
  4. 层级（概念/实例）只是 KB 关系的派生视图；命名实例是绝对实例（尽头规则）。
"""
from dataclasses import dataclass, field
from typing import Optional

CONCEPT, INSTANCE = 'concept', 'instance'
ORDER = {CONCEPT: 1, INSTANCE: 0}          # 通用性序，meet = min


# ============================================================ 知识库
@dataclass
class KBItem:
    """知识库项。
    kind: 'pred' 概念(谓词) | 'term' 命名实例 | 'prop' 性质 | 'type' 类型
    named=True → 绝对实例，不能充当概念侧（尽头规则）
    """
    zh: str
    lean: str
    kind: str
    named: bool = False
    hole: str = ''            # 谓词/性质的缺口类型 T
    tags: tuple = ()
    prio: int = 1000         # 声明优先级（对应 Lean instance priority）

    @property
    def level(self):
        return INSTANCE if self.named else CONCEPT

    def sig(self):
        """类型公式字符串（对应 Lean instance 的类型签名）"""
        if self.kind == 'pred':
            return f'({self.hole} → Prop)'
        if self.kind == 'prop':
            return f'({self.hole} → Prop)'
        if self.kind == 'type':
            return 'Type'
        return self.hole or 'Nat'


@dataclass
class Relation:
    """KB 关系边。相对性的来源。"""
    a: str
    b: str
    kind: str                # 'element_of' | 'subclass_of' | 'equal'
    dist: int = 1            # is-a 距离，用于相似度


class KB:
    def __init__(self):
        self.items: dict[str, KBItem] = {}
        self.rels: list[Relation] = []

    def add(self, it: KBItem):
        self.items[it.zh] = it
        return it

    def rel(self, a: str, b: str) -> Optional[Relation]:
        for r in self.rels:
            if r.a == a and r.b == b:
                return r
            if r.a == b and r.b == a:
                return Relation(r.b, r.a, r.kind, r.dist)
        return None

    def get(self, zh: str) -> Optional[KBItem]:
        return self.items.get(zh)


# ============================================================ 词库
@dataclass
class WordEntry:
    """词条：只带候选，不带定论。
    cands: 候选 KB 项名（意义由匹配决定，不由词决定）
    tags : 惯例线索（不是硬编码语义）
    ctx  : 语境要求
    """
    text: str
    cands: tuple = ()
    tags: tuple = ()
    ctx: tuple = ()
    is_marker: bool = False      # 界标词：只作槽位标记，不产生意义位


class Lexicon:
    def __init__(self):
        self.w: dict[str, WordEntry] = {}

    def add(self, e: WordEntry):
        self.w[e.text] = e
        return e

    def get(self, t: str) -> Optional[WordEntry]:
        return self.w.get(t)


# ============================================================ 性质
@dataclass
class Prop:
    """性质 = 缺主语的句式 = fun (x : T) => P x
    sub: 'attr' 单词定语 | 'rel' 与项的关系 | 'concept' 与概念的关系 | 'comp' 组合
    hole: 缺口类型 T —— 由后面概念/实例的 KB 标签对齐，不由词自带
    """
    text: str
    sub: str
    hole: str
    body: str                  # Lean 谓词体，'_' 表示缺口
    deps: tuple = ()           # 依赖图边

    def lean(self, x='x'):
        return f'fun ({x} : {self.hole}) => {self.body.replace("_", x)}'

    def tag(self):
        return f'{self.sub}·缺口={self.hole}'


# ============================================================ 「的」5 结构
@dataclass
class Ph:
    """短语：范畴 + 层级"""
    text: str
    cat: str                   # 'nom' 名词性 | 'prop' 性质
    lvl: str                   # CONCEPT | INSTANCE | 'ref'
    det: str = ''              # lvl=='ref' 时 'generic' | 'specific'
    item: Optional[KBItem] = None
    prop: Optional[Prop] = None

    def lv(self):
        if self.lvl == 'ref':
            return CONCEPT if self.det == 'generic' else INSTANCE
        return self.lvl

    def tag(self):
        c = '名' if self.cat == 'nom' else '性'
        return c + '·' + {'concept': '概念', 'instance': '实例', 'ref': '指代'}[self.lvl]


def de(A: Ph, B: Ph = None):
    """「的」装配。返回 (结果, 结构号, 是否需要层级)"""
    if B is None:                                          # #4 名物化
        if A.cat == 'prop':
            return Ph(f'{A.text}的', 'nom', CONCEPT), 4, False
        return Ph(f'{A.text}的', 'nom', A.lv()), 4, False
    if A.cat == 'prop' and B.cat == 'prop':                # #5 性质+性质
        return Ph(f'{A.text}的{B.text}', 'prop', CONCEPT), 5, False
    if A.cat == 'prop':                                    # #1 定语+名词
        return Ph(f'{A.text}的{B.text}', 'nom', B.lv(), item=B.item), 1, False
    if B.cat == 'prop':                                    # #3 名词+性质
        return Ph(f'{A.text}的{B.text}', 'prop', A.lv(), prop=B.prop), 3, True
    cands = [x for x in (A.lv(), B.lv()) if x]             # #2 名词+名词 → meet
    lvl = min(cands, key=lambda x: ORDER[x])
    return Ph(f'{A.text}的{B.text}', 'nom', lvl, item=B.item), 2, True


# ============================================================ 「是」5 读法
def levels_pair(kb: KB, A: KBItem, B: KBItem):
    """层级判定。尽头规则 + KB 关系。
    返回 (la, lb, relkind, evidence)"""
    ev = []
    la = INSTANCE if A.named else None
    lb = INSTANCE if B.named else None
    if A.named:
        ev.append(f'{A.zh} 是命名实例 → 绝对实例')
    if B.named:
        ev.append(f'{B.zh} 是命名实例 → 绝对实例')
    rel = kb.rel(A.zh, B.zh)
    rk = None
    if rel:
        rk = rel.kind
        if rel.a == A.zh:
            la = la or INSTANCE
            lb = lb or CONCEPT
        else:
            la = la or CONCEPT
            lb = lb or INSTANCE
        ev.append(f'KB 关系 {rel.a} {rel.kind} {rel.b}（距离 {rel.dist}）')
    la = la or (CONCEPT if A.kind in ('pred', 'prop', 'type') else INSTANCE)
    lb = lb or (CONCEPT if B.kind in ('pred', 'prop', 'type') else INSTANCE)
    if not ev:
        ev.append('无 KB 关系，按项的种类推断层级')
    return la, lb, rk, ev


def shi(kb: KB, A: KBItem, B: KBItem, act: str = 'assert'):
    """「是」的读法 = f(层级对, 关系类型, 言语行为)。
    返回 (读法, Lean 表达式, 证据, 是否阻塞)"""
    la, lb, rk, ev = levels_pair(kb, A, B)
    if act == 'define':
        return ':=', f'{A.lean} := {B.lean}', ev + ['定义言语行为（构式标记）'], False
    cell = (la, lb)
    if cell == (INSTANCE, INSTANCE):
        return '相等', f'Shi.shi .eq {A.lean} {B.lean}', ev, False
    if cell == (INSTANCE, CONCEPT):
        if rk == 'subclass_of':
            return '子类', f'Shi.shi .subclass {A.lean} {B.lean}', ev, False
        if B.kind == 'pred':
            return '谓述', f'Shi.shi .pred {A.lean} {B.lean}', ev, False
        return '属于', f'Shi.shi .elem {A.lean} {B.lean}', ev, False
    if cell == (CONCEPT, CONCEPT):
        return '概念等同', f'Shi.shi .equiv {A.lean} {B.lean}', ev, False
    if cell == (CONCEPT, INSTANCE):
        if B.named:
            return ('异常',
                    f'-- 无 instance：{A.zh}(概念) vs {B.zh}(命名实例)',
                    ev + ['尽头规则：(概念, 命名实例) 无 instance → 要么错，要么是等价性描述'],
                    True)
        return '异常', f'-- 概念 vs 实例：{A.zh} vs {B.zh}', ev, True
    return '未知', '', ev, True


# ============================================================ 句式
@dataclass
class Pattern:
    """句式：槽位 + 层级要求。句式把编排压到少数几种可能。"""
    name: str
    form: str                 # 'A是B' | 'A的B是C' | 'A是B的C' ...
    slots: tuple              # ((槽位名, 范畴, 层级要求或None), ...)
    connective: str
    act: str = 'assert'
    strength: float = 1.0     # 构式标记强度（参与评分）


PATTERNS = [
    Pattern('是·谓述', 'A是B', (('A', 'nom', INSTANCE), ('B', 'nom', CONCEPT)), '是'),
    Pattern('是·相等', 'A是B', (('A', 'nom', INSTANCE), ('B', 'nom', INSTANCE)), '是'),
    Pattern('是·概念等同', 'A是B', (('A', 'nom', CONCEPT), ('B', 'nom', CONCEPT)), '是'),
    Pattern('是·定义', 'A是B（定义）', (('A', 'nom', CONCEPT), ('B', 'nom', CONCEPT)),
            '是', act='define', strength=2.0),
    Pattern('的·定语', 'A的B', (('A', 'prop', None), ('B', 'nom', None)), '的'),
    Pattern('的·应用', 'A的B', (('A', 'nom', None), ('B', 'nom', None)), '的'),
    Pattern('的·性质', 'A的B', (('A', 'nom', None), ('B', 'prop', None)), '的'),
    Pattern('的·名物化', 'A的', (('A', 'prop', None),), '的'),
]


# ============================================================ 候选与评分
@dataclass
class Candidate:
    """确定性候选。评分只排序，不新增候选。"""
    reading: str
    lean: str
    levels: tuple
    relkind: Optional[str]
    act: str
    evidence: tuple
    blocked: bool = False
    parts: dict = field(default_factory=dict)

    @property
    def score(self):
        return round(sum(self.parts.values()), 4)

    def explain(self):
        ps = '  '.join(f'{k}={v:+.2f}' for k, v in sorted(self.parts.items()))
        return f'[{self.score:+.2f}] {self.reading:<8} {ps}'


def score(c: Candidate, kb: KB, A: KBItem = None, B: KBItem = None,
          pat: Pattern = None, ctx_sat: float = 1.0):
    """显式可审计的评分维度。绝不新增候选。"""
    p = {}
    p['声明优先级'] = (max(A.prio, B.prio) if A and B else 1000) / 1000.0
    if c.relkind and A and B:
        r = kb.rel(A.zh, B.zh)
        p['KB距离'] = 1.0 / (1 + (r.dist if r else 3))
    else:
        p['KB距离'] = 0.3
    p['层级匹配'] = 1.0 if not c.blocked else -1.0
    p['语境满足'] = ctx_sat
    p['构式强度'] = pat.strength if pat else 1.0
    if c.blocked:
        p['阻塞惩罚'] = -2.0
    c.parts = p
    return c


# ============================================================ 逻辑连接词
LOGIC = {
    '且': ('∧', 'And', '易'),
    '或': ('∨', 'Or', '易'),
    '不': ('¬', 'Not', '易'),
    '如果': ('→', 'Imp', '易'),
    '那么': ('→', 'Imp', '易'),
    '否则': ('if-then-else', 'IfElse', '中'),
    '只有': ('→', 'OnlyIf', '中'),
    '才': ('→', 'OnlyIf', '中'),
    '除非': ('¬→', 'Unless', '中'),
    '因为': ('→', 'Because', '中'),
    '所以': ('→', 'Because', '中'),
    '之所以': ('→', 'BecauseRev', '中'),
    '是因为': ('→', 'BecauseRev', '中'),
    '把': ('论元重排', 'Ba', '中'),
    '被': ('论元重排', 'Bei', '中'),
}

MARKERS = {'是', '的', '且', '或', '不', '如果', '那么', '否则', '只有', '才',
           '除非', '因为', '所以', '之所以', '是因为', '把', '被',
           '设', '证明', '验证', '计算', '任意', '存在', '则'}


def segment(text: str, lex: Lexicon):
    """最长匹配分词；未知字符合并成一个词（便于产出额外设定）"""
    out, i, n = [], 0, len(text)
    while i < n:
        if text[i].isspace() or text[i] in '，。、；：':
            i += 1
            continue
        hit = None
        for L in range(min(6, n - i), 0, -1):
            if lex.get(text[i:i + L]):
                hit = L
                break
        if hit:
            out.append(text[i:i + hit])
            i += hit
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '，。、；：' \
                    and not any(lex.get(text[j:j + L]) for L in range(min(6, n - j), 0, -1)):
                j += 1
            if j == i:
                j = i + 1
            out.append(text[i:j])
            i = j
    return out
