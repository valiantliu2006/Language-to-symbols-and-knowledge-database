# -*- coding: utf-8 -*-
"""
层级格实验：概念 / 实例 / 指代 / 性质
====================================
回答三个问题：
  Q1  「的」的组合规则：是 head 决定，还是 meet(min) 决定？
  Q2  「是」的读法能否由层级确定？定义(:=) 是不是「是」的一个读法？
  Q3  符号→语言方向，层级如何决定写法？

运行：python -X utf8 层级格实验.py
"""
from dataclasses import dataclass

ORDER = {'concept': 1, 'instance': 0}      # 通用性序；meet = min

# ---------------------------------------------------------------- 短语
@dataclass
class Ph:
    text: str
    cat: str        # 'nom' 名词性 | 'prop' 性质
    level: str      # 'concept' | 'instance' | 'ref' | None
    det: str = ''   # level=='ref' 时：'generic' 任意/所有 | 'specific' 这个/那个

    def lv(self):
        """指代 → 概念/实例，由限定词决定"""
        if self.level == 'ref':
            return 'concept' if self.det == 'generic' else 'instance'
        return self.level

    def tag(self):
        c = {'nom': '名', 'prop': '性'}[self.cat]
        l = {'concept': '概念', 'instance': '实例', 'ref': '指代', None: '未定'}[self.level]
        return f'{c}·{l}'


def N(t, lv, det=''):   # 名词性
    return Ph(t, 'nom', lv, det)


def P(t):               # 性质
    return Ph(t, 'prop', None)


# ---------------------------------------------------------------- 「的」两种规则
def de_head(A, B):
    """你的规则：head(B) 决定范畴与层级；head 是性质时层级取修饰语的"""
    if B.cat == 'nom':
        lvl = B.lv()
    else:
        lvl = A.lv() if A.cat == 'nom' else None
    return Ph(f'{A.text}的{B.text}', B.cat, lvl)


def de_meet(A, B):
    """改进规则：范畴由 head 决定；层级取 min(A,B)；性质作修饰语时透明"""
    if B.cat == 'nom':
        cands = [x for x in (A.lv() if A.cat == 'nom' else None, B.lv()) if x]
        lvl = min(cands, key=lambda x: ORDER[x]) if cands else None
    else:
        lvl = A.lv() if A.cat == 'nom' else None
    return Ph(f'{A.text}的{B.text}', B.cat, lvl)


def de_nom(A):
    """「的」的第三种用法：名物化（性质 + 的 → 名词·概念）"""
    if A.cat == 'prop':
        return Ph(f'{A.text}的', 'nom', 'concept')
    return Ph(f'{A.text}的', 'nom', A.lv())


# ---------------------------------------------------------------- 「是」的读法
def shi(A, B, act='assert', rel=None):
    """
    层级决定语义读法；言语行为决定是否执行定义。
    rel: KB 关系类型 'element_of' | 'subclass_of' | None
    """
    la, lb = A.lv(), B.lv()
    if act == 'define':
        return ':=', f'定义言语行为 → {A.text} := {B.text}'
    if (la, lb) == ('instance', 'concept'):
        if rel == 'subclass_of':
            return '子类', f'{A.text} ⊂ {B.text}（是…的一种/子类）'
        return '属于', f'{A.text} ∈ {B.text}（是 / 属于…集）'
    if (la, lb) == ('concept', 'concept'):
        return '概念等同', f'{A.text} ≡ {B.text}（断言，不是 :=）'
    if (la, lb) == ('instance', 'instance'):
        return '相等', f'{A.text} = {B.text}'
    if (la, lb) == ('concept', 'instance'):
        return '异常', f'概念 = 实例，罕见'
    return '未知', f'{la}/{lb}'


# ---------------------------------------------------------------- 知识库
KB_REL = {                       # (子类, 父类, 关系类型)
    ('R', '欧几里得空间', 'element_of'),
    ('欧几里得空间', '线性空间', 'subclass_of'),
    ('7', '素数', 'element_of'),
    ('场A', '场', 'element_of'),
}


def levels_from_kb(a, b):
    """层级由 KB 关系判定：A is-a/∈ B ⟹ A=实例, B=概念"""
    for (x, y, r) in KB_REL:
        if x == a and y == b:
            return 'instance', 'concept', r
        if x == b and y == a:
            return 'concept', 'instance', r
    return None, None, None


# ================================================================ Q1 「的」
print('=' * 72)
print('Q1  「的」组合：head 规则 vs meet 规则')
print('=' * 72)
DE_CASES = [
    ('大于2的7',      P('大于2'),        N('7', 'instance')),
    ('大于2的数',      P('大于2'),        N('数', 'ref', 'generic')),
    ('大于2的素数',    P('大于2'),        N('素数', 'concept')),
    ('素数的阶',      N('素数', 'concept'), N('阶', 'concept')),
    ('场的保守性',    N('场', 'concept'),  P('保守性')),
    ('场A的保守性',   N('场A', 'instance'), P('保守性')),
    ('场A的阶',       N('场A', 'instance'), N('阶', 'concept')),   # ← 分水岭
    ('群的阶',        N('群', 'concept'),  N('阶', 'concept')),
    ('大于2的这个数',  P('大于2'),        N('数', 'ref', 'specific')),
]
print(f'{"句子":<14}{"A":<10}{"B":<10}{"head":<10}{"meet":<10}判定')
print('-' * 72)
disagree = []
for name, A, B in DE_CASES:
    h, m = de_head(A, B), de_meet(A, B)
    same = h.lv() == m.lv()
    if not same:
        disagree.append((name, h.lv(), m.lv()))
    mark = '一致' if same else '★分歧'
    print(f'{name:<14}{A.tag():<10}{B.tag():<10}{h.tag():<10}{m.tag():<10}{mark}')
print()
print('分歧清单（head 规则给错）：')
for name, h, m in disagree:
    print(f'  {name}: head={h}  meet={m}  → 正确答案是 {m}')
print()
print('「的」名物化（第三种用法）：')
for name, A in [('大于2的', P('大于2')), ('素数的', N('素数', 'concept'))]:
    r = de_nom(A)
    print(f'  {name:<10} {A.tag():<10} → {r.tag()}  （「的」作名物化，head 是空的）')
print()
print('过度生成（层级合法但句子不成立）：')
for name, A, B in [('7的8', N('7', 'instance'), N('8', 'instance')),
                   ('群的G', N('群', 'concept'), N('G', 'instance'))]:
    r = de_meet(A, B)
    print(f'  {name:<10} {A.tag()} + {B.tag()} → {r.tag()}  但中文不成立')
print('  → 层级是必要条件，不是充分条件；合格性还需要构式约束')

# ================================================================ Q2 「是」
print()
print('=' * 72)
print('Q2  「是」的读法：层级定语义，语用定定义')
print('=' * 72)
SHI_CASES = [
    ('7是素数',              N('7', 'instance'),  N('素数', 'concept'), 'assert', None),
    ('R是欧几里得空间',       N('R', 'instance'),  N('欧几里得空间', 'concept'), 'assert', 'element_of'),
    ('欧几里得空间是线性空间',  N('欧几里得空间', 'instance'), N('线性空间', 'concept'), 'assert', 'subclass_of'),
    ('…的数是素数',          N('…的数', 'concept'), N('素数', 'concept'), 'assert', None),
    ('7是8',                N('7', 'instance'),  N('8', 'instance'), 'assert', None),
    ('素数是…的数（定义语境）', N('素数', 'concept'), N('…的数', 'concept'), 'define', None),
]
for name, A, B, act, rel in SHI_CASES:
    kind, expl = shi(A, B, act, rel)
    print(f'{name:<22}{A.tag():<10}{B.tag():<10}→ {kind:<8}{expl}')
print()
print('关键：')
print('  「…的数是素数」两侧都是概念 → 概念等同（断言），不是 :=')
print('  := 只在「定义言语行为」下产生，而定义由构式/语用标记')
print('  （称为 / 定义为 / 叫做 / 把…叫做），不由层级产生')
print()
print('层级区分不了 element-of 与 subclass：')
print('  7是素数            → (实例,概念) + element_of  → 属于')
print('  欧几里得空间是线性空间 → (实例,概念) + subclass_of → 子类')
print('  → KB 必须存两张关系表；层级只给一半')

# ================================================================ Q3 相对性
print()
print('=' * 72)
print('Q3  层级是相对的：由 KB 关系判定')
print('=' * 72)
for a, b in [('R', '欧几里得空间'), ('欧几里得空间', '线性空间')]:
    la, lb, rel = levels_from_kb(a, b)
    kind, expl = shi(N(a, la), N(b, lb), 'assert', rel)
    print(f'  {a}是{b:<12} → {a}={la:<9}{b}={lb:<9}关系={rel:<12}读法={kind}')
print()
print('  同一个词「欧几里得空间」：')
print('    在「R是欧几里得空间」里是概念')
print('    在「欧几里得空间是线性空间」里是实例')
print('  → 层级不是词的属性，是 (词, 槽位, 对方) 的关系判定')
print('  → 这就是「找概念」的工作，它本来就是意义解析的一部分')

# ================================================================ Q4 符号→语言
print()
print('=' * 72)
print('Q4  符号→语言：层级如何决定写法')
print('=' * 72)
REV = [
    ('Prime 7',
     'Prime : Nat→Prop（性质）  7 : Nat（名·实例）',
     '层级=(实例,概念) + element_of',
     '「7是素数」/「7属于素数集」  ✗ 不是「7:=素数」'),
    ('def Prime (n:Nat) : Prop := 2 ≤ n ∧ ∀ k<n, 2≤k → ¬ k∣n',
     '言语行为=定义',
     '语用标记（称为/定义为）',
     '「素数定义为…」/「称…的数为素数」'),
    ('∀ (n:Nat), Prime n → n > 1',
     '连接词一一对应',
     '∀→任意  →→如果…那么  ∧→且',
     '「任意素数n，n大于1」'),
    ('2 ≤ n ∧ ∀ k < n, 2 ≤ k → ¬ (k ∣ n)',
     '连接词 + 有界量词',
     '一一对应',
     '「2≤n 且 对任意小于n的k，若2≤k则k不整除n」'),
]
for lean, src, how, zh in REV:
    print(f'Lean : {lean}')
    print(f'  来源: {src}')
    print(f'  机制: {how}')
    print(f'  中文: {zh}')
    print()

# ================================================================ 汇总
print('=' * 72)
print('汇总：类型 / KB / 语境 各承担什么')
print('=' * 72)
rows = [
    ('范畴（性质 vs 名词）', 'Lean 类型直接给出', 'A→Prop 是性质，A 是名词，A:Type 是概念'),
    ('层级（概念 vs 实例）', 'KB 关系判定',       'element_of / subclass_of 两张表'),
    ('指代（generic vs specific）', '限定词 + 语境', '「的数」→概念；「这个数」→实例，需指称对象'),
    ('言语行为（断言/定义/提问）', '构式 + 语用',    '「称为/定义为」→ 定义；否则是断言'),
]
for what, who, how in rows:
    print(f'{what:<26}{who:<18}{how}')
print()
print('三者都是确定性的 → 满足「确定性候选 + 相似度评分」：')
print('  候选集 = 层级判定 × KB 关系 × 言语行为（有限、可枚举、可复现）')
print('  相似度只在候选之间排序，不产生新候选')
