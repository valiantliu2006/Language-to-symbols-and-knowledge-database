# -*- coding: utf-8 -*-
"""
zhkb.kbdata —— 初始知识库与词库

词条只带「候选 + 标签 + 语境要求」，不带定论 —— 意义由匹配与 KB 决定。
"""
from core import KB, KBItem, Relation, Lexicon, WordEntry, Prop

# ============================================================ 知识库
kb = KB()

# 概念：谓词（未命名，可相对）
kb.add(KBItem('素数', 'Prime', 'pred', hole='Nat', tags=('sem:prime',)))
kb.add(KBItem('偶数', 'Even', 'pred', hole='Nat', tags=('sem:even',)))
kb.add(KBItem('奇数', 'Odd', 'pred', hole='Nat', tags=('sem:odd',)))
kb.add(KBItem('线性函数', 'Linear', 'pred', hole='Nat → Nat', tags=('sem:linear',)))
kb.add(KBItem('二次函数', 'Quadratic', 'pred', hole='Nat → Nat', tags=('sem:quadratic',)))
kb.add(KBItem('保守场', 'Conservative', 'pred', hole='Nat → Nat', tags=('sem:conservative',)))
kb.add(KBItem('自然数', 'Nat', 'type', tags=('sem:nat',)))

# 命名实例：绝对实例（尽头规则）
kb.add(KBItem('7', 'n7', 'term', named=True, hole='Nat'))
kb.add(KBItem('8', 'n8', 'term', named=True, hole='Nat'))
kb.add(KBItem('函数A', 'fnA', 'term', named=True, hole='Nat → Nat'))
kb.add(KBItem('函数B', 'fnB', 'term', named=True, hole='Nat → Nat'))

# 关系边：相对性的来源
kb.rels += [
    Relation('7', '素数', 'element_of', 1),
    Relation('函数A', '线性函数', 'element_of', 1),
    Relation('二次函数', '线性函数', 'subclass_of', 2),
    Relation('偶数', '自然数', 'subclass_of', 1),
    Relation('奇数', '自然数', 'subclass_of', 1),
]

# ============================================================ 性质库
PROPS = {
    '线性': Prop('线性', 'attr', 'Nat → Nat', 'Linear _', ('线性函数',)),
    '大于2': Prop('大于2', 'rel', 'Nat', '_ > 2', ()),
    '整除6': Prop('整除6', 'rel', 'Nat', '_ ∣ 6', ()),
    '是素数': Prop('是素数', 'concept', 'Nat', 'Prime _', ('素数',)),
    '是内积的双线性函数': Prop('是内积的双线性函数', 'comp', 'Nat → Nat',
                              'Linear _ ∧ Quadratic _', ('线性函数', '二次函数')),
    '积分路径不影响结果': Prop('积分路径不影响结果', 'comp', 'Nat → Nat',
                              '∀ a b, _ a = _ b', ('保守场',)),
    '不被除了自身和因数之外的数整除': Prop(
        '不被除了自身和因数之外的数整除', 'comp', 'Nat',
        '2 ≤ _ ∧ ∀ k < _, 2 ≤ k → ¬ (k ∣ _)', ('素数',)),
}

# ============================================================ 词库
lex = Lexicon()

# 意义词：带候选集合，不带定论
lex.add(WordEntry('素数', cands=('素数',), tags=('sem:prime',)))
lex.add(WordEntry('偶数', cands=('偶数',), tags=('sem:even',)))
lex.add(WordEntry('奇数', cands=('奇数',), tags=('sem:odd',)))
lex.add(WordEntry('自然数', cands=('自然数',), tags=('sem:nat',)))
lex.add(WordEntry('线性函数', cands=('线性函数',), tags=('sem:linear',)))
lex.add(WordEntry('二次函数', cands=('二次函数',), tags=('sem:quadratic',)))
lex.add(WordEntry('保守场', cands=('保守场',), tags=('sem:conservative',)))
lex.add(WordEntry('函数A', cands=('函数A',), tags=('named',)))
lex.add(WordEntry('函数B', cands=('函数B',), tags=('named',)))
lex.add(WordEntry('7', cands=('7',), tags=('num',)))
lex.add(WordEntry('8', cands=('8',), tags=('num',)))
lex.add(WordEntry('2', cands=('2',), tags=('num',)))
lex.add(WordEntry('6', cands=('6',), tags=('num',)))
lex.add(WordEntry('1', cands=('1',), tags=('num',)))
lex.add(WordEntry('3', cands=('3',), tags=('num',)))
lex.add(WordEntry('4', cands=('4',), tags=('num',)))
lex.add(WordEntry('数', cands=('自然数',), tags=('generic',)))

# 界标词：只作槽位标记，不产生意义位
for m in ('是', '的', '且', '或', '不', '如果', '那么', '否则', '只有', '才',
          '除非', '因为', '所以', '之所以', '是因为', '把', '被',
          '设', '证明', '验证', '计算', '任意', '存在', '则'):
    lex.add(WordEntry(m, is_marker=True))

# 性质词：带候选性质名
for name in PROPS:
    lex.add(WordEntry(name, cands=(name,), tags=('prop',)))
