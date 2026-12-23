# -*- coding: utf-8 -*-
"""
lexicon.py —— 词库（初始库 + 可学习字典）与分词

词条只携带：
  * meanings：候选**意义类型**（形状），不是词义；
  * tags    ：匹配用的标签（不是语义）；
  * ctx_ref ：语境指代（该词的意义来自语境中已有的项，而不是词本身）。
意义由 kb.py 的类型匹配确定，因此增删词条不会改变任何声明的语义。
"""
from __future__ import annotations
import json
import os
import re
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, List, Optional, Tuple

from .meaning import MEANING_TYPES

# ------------------------------------------------------------------ 词条

@dataclass
class Lexeme:
    word: str
    meanings: Tuple[str, ...]
    tags: FrozenSet[str] = frozenset()
    ctx_ref: Optional[str] = None      # 语境指代：指向某个意义类型
    note: str = ''
    source: str = 'seed'               # seed 初始库 | learned 学习所得


class Lexicon:
    def __init__(self) -> None:
        self.entries: Dict[str, Lexeme] = {}

    def add(self, word: str, meanings, tags=(), ctx_ref=None, note='', source='seed'):
        for m in meanings:
            if m not in MEANING_TYPES:
                raise KeyError(f"词 {word} 引用了未知意义类型 {m}")
        self.entries[word] = Lexeme(word, tuple(meanings), frozenset(tags), ctx_ref, note, source)

    def get(self, word: str) -> Optional[Lexeme]:
        return self.entries.get(word)

    def max_len(self) -> int:
        return max((len(w) for w in self.entries), default=1)

    # -- 持久化（可学习字典）
    def load_json(self, path: str) -> int:
        if not os.path.exists(path):
            return 0
        with open(path, 'r', encoding='utf-8') as f:
            data = json.load(f)
        n = 0
        for item in data.get('lexemes', []):
            self.add(item['word'], item['meanings'], item.get('tags', ()),
                     item.get('ctx_ref'), item.get('note', ''),
                     item.get('source', 'learned'))
            n += 1
        return n

    def to_json(self, path: str, only_learned: bool = False) -> None:
        items = []
        for e in sorted(self.entries.values(), key=lambda x: x.word):
            if only_learned and e.source != 'learned':
                continue
            items.append({'word': e.word, 'meanings': list(e.meanings),
                          'tags': sorted(e.tags), 'ctx_ref': e.ctx_ref,
                          'note': e.note, 'source': e.source})
        os.makedirs(os.path.dirname(path) or '.', exist_ok=True)
        with open(path, 'w', encoding='utf-8') as f:
            json.dump({'lexemes': items}, f, ensure_ascii=False, indent=2)


# ------------------------------------------------------------------ 初始库（参考，可学习修改）

SEED: List[Tuple[str, Tuple[str, ...], Tuple[str, ...], Optional[str], str]] = [
    # (词, 候选意义类型, 标签, 语境指代, 备注)
    # —— 逻辑常元类：给出候选形状，不预设唯一读法
    ('是',       ('eq', 'pred', 'inst'),   ('pos:copula',), None, '系词：等同 / 谓述 / 实例，由匹配决定'),
    ('为',       ('eq', 'pred'),            ('pos:copula',), None, ''),
    ('等于',     ('eq',),                   ('pos:copula', 'rel:eq'), None, ''),
    ('正确',     ('assert',),               ('pos:assert',), None, '断言标记'),
    ('成立',     ('assert',),               ('pos:assert',), None, ''),
    ('对',       ('assert',),               ('pos:assert',), None, ''),
    ('错误',     ('refute',),               ('pos:assert',), None, '反驳标记'),
    ('不成立',   ('refute',),               ('pos:assert',), None, ''),
    ('错',       ('refute',),               ('pos:assert',), None, ''),
    ('不',       ('not',),                  ('pos:conn',), None, ''),
    ('并非',     ('not',),                  ('pos:conn',), None, ''),
    ('非',       ('not',),                  ('pos:conn',), None, ''),
    ('且',       ('and',),                  ('pos:conn',), None, ''),
    ('并且',     ('and',),                  ('pos:conn',), None, ''),
    ('而且',     ('and',),                  ('pos:conn',), None, ''),
    ('同时',     ('and',),                  ('pos:conn',), None, ''),
    ('或',       ('or',),                   ('pos:conn',), None, ''),
    ('或者',     ('or',),                   ('pos:conn',), None, ''),
    ('或是',     ('or',),                   ('pos:conn',), None, ''),
    ('存在',     ('ex',),                   ('pos:quant',), None, ''),
    ('有',       ('ex',),                   ('pos:quant',), None, ''),
    ('任意',     ('all',),                  ('pos:quant',), None, ''),
    ('所有',     ('all',),                  ('pos:quant',), None, ''),
    ('每个',     ('all',),                  ('pos:quant',), None, ''),
    ('任一',     ('all',),                  ('pos:quant',), None, ''),
    ('凡是',     ('all',),                  ('pos:quant',), None, ''),
    ('的',       ('de_isect', 'de_arg'),    ('pos:de',), None, '两种形状：属性交集 / 论元填充'),
    ('数字',     ('nat_value',),            ('pos:noun',), None, ''),

    # —— 数论词（形状 + 区分标签；标签只是匹配线索）
    ('素数',     ('unary_pred',),           ('pos:noun', 'sem:prime'), None, ''),
    ('质数',     ('unary_pred',),           ('pos:noun', 'sem:prime'), None, ''),
    ('偶数',     ('unary_pred',),           ('pos:noun', 'sem:even'), None, ''),
    ('奇数',     ('unary_pred',),           ('pos:noun', 'sem:odd'), None, ''),
    ('合数',     ('unary_pred',),           ('pos:noun', 'sem:composite'), None, ''),
    ('大于',     ('binary_rel',),           ('pos:verb', 'sem:gt'), None, ''),
    ('超过',     ('binary_rel',),           ('pos:verb', 'sem:gt'), None, ''),
    ('小于',     ('binary_rel',),           ('pos:verb', 'sem:lt'), None, ''),
    ('少于',     ('binary_rel',),           ('pos:verb', 'sem:lt'), None, ''),
    ('大于等于', ('binary_rel',),           ('pos:verb', 'sem:ge'), None, ''),
    ('不小于',   ('binary_rel',),           ('pos:verb', 'sem:ge'), None, ''),
    ('小于等于', ('binary_rel',),           ('pos:verb', 'sem:le'), None, ''),
    ('不大于',   ('binary_rel',),           ('pos:verb', 'sem:le'), None, ''),
    ('整除',     ('binary_rel',),           ('pos:verb', 'sem:dvd'), None, ''),
    ('加',       ('binary_fn',),            ('pos:verb', 'sem:add'), None, ''),
    ('乘',       ('binary_fn',),            ('pos:verb', 'sem:mul'), None, ''),
    ('乘以',     ('binary_fn',),            ('pos:verb', 'sem:mul'), None, ''),
    ('平方',     ('unary_fn',),             ('pos:noun', 'sem:square'), None, ''),
    ('和',       ('binary_fn',),            ('pos:noun', 'sem:add'), None, ''),
    ('积',       ('binary_fn',),            ('pos:noun', 'sem:mul'), None, ''),
    ('自然数',   ('any_type',),             ('pos:noun', 'sem:nat'), None, ''),
    ('整数',     ('any_type',),             ('pos:noun', 'sem:int'), None, '内置库无此类型→触发额外设定'),

    # —— 语境指代：意义来自语境里的项，语境不存在则意义不成立
    ('这个数',   (),                        ('pos:pron',), 'nat_value', '指代语境中的数'),
    ('该数',     (),                        ('pos:pron',), 'nat_value', ''),
    ('此数',     (),                        ('pos:pron',), 'nat_value', ''),
    ('它',       (),                        ('pos:pron',), 'nat_value', ''),
    ('其',       (),                        ('pos:pron',), 'nat_value', ''),
]

# 语法公式的界标词：本身不产生意义位，只作为语法栈的界标
GRAMMAR_WORDS = [
    '如果', '若', '假如', '倘若', '那么', '则', '否则', '不然',
    '只有', '唯有', '才', '才能', '才会', '除非',
    '因为', '由于', '所以', '因此', '之所以', '是因为',
    '当', '时', '的时候', '一边', '一面', '既', '又',
    '不但', '不仅', '不光', '而且', '并且', '还', '都', '均',
    '存在', '有', '至少有', '任意', '所有', '每个', '任一', '凡是',
    '使得', '满足', '设', '已知', '假设', '假定',
    '证明', '求证', '证', '请证明', '验证', '判断', '判定', '检查',
    '计算', '求', '算出', '求值',
]


def seed_lexicon() -> Lexicon:
    lx = Lexicon()
    for w, ms, tags, ref, note in SEED:
        lx.add(w, ms, tags, ref, note, source='seed')
    for w in GRAMMAR_WORDS:
        if lx.get(w) is None:
            lx.add(w, (), ('pos:grammar',), None, '语法界标词（不产生意义位）', 'seed')
    return lx


# ------------------------------------------------------------------ 分词

_CN_NUM = {'零': 0, '〇': 0, '一': 1, '二': 2, '两': 2, '三': 3, '四': 4, '五': 5,
           '六': 6, '七': 7, '八': 8, '九': 9}
_CN_UNIT = {'十': 10, '百': 100, '千': 1000}
_PUNCT = '，。、；：？！（）()[]【】“”"\'…—'
_IDENT = re.compile(r'[A-Za-z][A-Za-z0-9_]*')


def parse_numeral(s: str) -> Optional[int]:
    """阿拉伯数字或中文数字 → int"""
    if not s:
        return None
    if s.isdigit():
        return int(s)
    if not all(c in _CN_NUM or c in _CN_UNIT for c in s):
        return None
    total, section, num = 0, 0, 0
    for c in s:
        if c in _CN_NUM:
            num = _CN_NUM[c]
        else:
            u = _CN_UNIT[c]
            section += (num or 1) * u
            num = 0
    return total + section + num


@dataclass
class Token:
    text: str
    kind: str            # 'word' | 'num' | 'ident' | 'punct' | 'unknown'
    value: Optional[int] = None

    def __repr__(self) -> str:
        return f"{self.text}[{self.kind}]"


def tokenize(text: str, lx: Lexicon) -> List[Token]:
    toks: List[Token] = []
    i, n, maxlen = 0, len(text), lx.max_len()
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in _PUNCT:
            toks.append(Token(ch, 'punct'))
            i += 1
            continue
        # 最大正向匹配
        hit = None
        for L in range(min(maxlen, n - i), 0, -1):
            w = text[i:i + L]
            if lx.get(w) is not None:
                hit = w
                break
        if hit:
            toks.append(Token(hit, 'word'))
            i += len(hit)
            continue
        m = _IDENT.match(text, i)
        if m:
            toks.append(Token(m.group(0), 'ident'))
            i = m.end()
            continue
        # 数字（阿拉伯或中文）
        j = i
        while j < n and (text[j].isdigit() or text[j] in _CN_NUM or text[j] in _CN_UNIT):
            j += 1
        if j > i:
            v = parse_numeral(text[i:j])
            if v is not None:
                toks.append(Token(text[i:j], 'num', v))
                i = j
                continue
        # 未知词：把连续的未知字符合并成一个词（便于后续“额外设定”）
        j = i
        while j < n:
            c = text[j]
            if c.isspace() or c in _PUNCT or c.isdigit() or c in _CN_NUM or c in _CN_UNIT:
                break
            if _IDENT.match(text, j):
                break
            if any(lx.get(text[j:j + L]) is not None
                   for L in range(1, min(maxlen, n - j) + 1)):
                break
            j += 1
        if j == i:
            j = i + 1
        toks.append(Token(text[i:j], 'unknown'))
        i = j
    return toks
