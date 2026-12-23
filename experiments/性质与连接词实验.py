# -*- coding: utf-8 -*-
"""
性质 / 对象 / 连接词：完整清单与编排约束
======================================
验证六件事：
  Q1 性质 = 缺主语的谓词（抽象声明符），其类型由 KB 标签决定
  Q2 概念/实例的相对性有尽头：命名实例是绝对实例
  Q3 「的」比「是」简单：5 种结构，只有 2 种需要层级，且只决定结果层级、不选读法
  Q4 连接词难度清单
  Q5 C 声明类比：抽象声明符 vs 具体声明符
  Q6 第二层：定义新概念 + 名词复用判定 + 依赖图边提取

运行：python -X utf8 性质与连接词实验.py
"""
from dataclasses import dataclass, field

# ================================================================ Q1 性质
print('=' * 74)
print('Q1  性质 = 缺主语的谓词（缺口 + 内部结构 + KB 标签定类型）')
print('=' * 74)


@dataclass
class Prop:
    """性质：一个缺主语的句式。hole 是缺口（主语）的 KB 类型标签。"""
    text: str
    hole: str          # 缺口类型标签：'Nat' / 'Function' / 'Field' ...
    kind: str          # 'attr' 简单定语 | 'rel' 与项有关 | 'concept' 与概念有关 | 'comp' 组合
    body: str          # Lean 侧谓词体（用 _ 表示缺口）

    def lean(self, x='x'):
        return f'fun ({x} : {self.hole}) => {self.body.replace("_", x)}'

    def tag(self):
        return f'{self.kind}·缺口={self.hole}'


PROPS = [
    Prop('线性',            'Function', 'attr',    'IsLinear _'),
    Prop('大于2',           'Nat',      'rel',     '_ > 2'),
    Prop('整除6',           'Nat',      'rel',     '_ ∣ 6'),
    Prop('是素数',          'Nat',      'concept', 'Prime _'),
    Prop('是内积的双线性函数', 'Function', 'comp',    'IsBilinear _ ∧ IsInnerProduct _'),
    Prop('积分路径不影响结果', 'Field',    'comp',    '∀ γ₁ γ₂, ∫ _ γ₁ = ∫ _ γ₂'),
    Prop('不被除了自身和因数之外的数整除',
         'Nat', 'comp',
         '2 ≤ _ ∧ ∀ k < _, 2 ≤ k → ¬ (k ∣ _)'),
]
print(f'{"性质":<24}{"下级结构":<10}{"缺口类型":<10}Lean 展开')
print('-' * 74)
for p in PROPS:
    print(f'{p.text:<24}{p.kind:<10}{p.hole:<10}{p.lean()}')
print()
print('规律：性质 = fun (x : T) => P x')
print('  · T 不是词自带的，是「与后面概念/实例的 KB 标签对齐」得到的')
print('  · 下级结构四类：attr 单词定语 / rel 与项的关系 / concept 与概念的关系 / comp 连接词组合')
print('  · 「线性」这类单词定语最简单，直接映射到 KB 标签 IsLinear')
print('  · 「是内积的双线性函数」= 缺口同时与两个概念发生关系 → comp')
print()

# ================================================================ Q2 相对性的尽头
print('=' * 74)
print('Q2  概念/实例的相对性有尽头：命名实例是绝对实例')
print('=' * 74)


@dataclass
class Obj:
    text: str
    named: bool         # 有名字 → 绝对实例，不能作为概念
    kb: str = ''
    hint: str = ''      # 未命名时的固有层级线索


def level_of(o, partner=None):
    """层级判定：命名 → 恒为实例；未命名 → 可相对"""
    return 'instance' if o.named else (o.hint or 'concept')


# KB 关系表：未命名概念之间的相对性由它判定
KB_REL = [
    ('7', '素数', 'element_of'),
    ('R', '欧几里得空间', 'element_of'),
    ('欧几里得空间', '线性空间', 'subclass_of'),
]


def levels_pair(A, B):
    """返回 (la, lb, rel)。
    尽头规则：命名实例恒为实例。
    相对性：未命名概念之间查 KB 关系。"""
    la = 'instance' if A.named else None
    lb = 'instance' if B.named else None
    rel = None
    for (x, y, r) in KB_REL:
        if x == A.text and y == B.text:
            rel = r
            la = la or 'instance'
            lb = lb or 'concept'
        elif x == B.text and y == A.text:
            rel = r
            la = la or 'concept'
            lb = lb or 'instance'
    la = la or A.hint or 'concept'
    lb = lb or B.hint or 'concept'
    return la, lb, rel


def shi(A, B, act='assert'):
    """「是」的读法。尽头规则：命名实例永远不能充当概念侧。"""
    la, lb, rel = levels_pair(A, B)
    cell = (la, lb)
    if act == 'define':
        return ':=', f'定义言语行为 → {A.text} := {B.text}'
    if cell == ('instance', 'instance'):
        return '相等', f'{A.text} = {B.text}'
    if cell == ('instance', 'concept'):
        if rel == 'subclass_of':
            return '子类', f'{A.text} ⊂ {B.text}（是…的一种）'
        return '属于/谓述', f'{A.text} ∈ {B.text}'
    if cell == ('concept', 'concept'):
        return '概念等同', f'{A.text} ≡ {B.text}（断言）'
    if cell == ('concept', 'instance'):
        if B.named:
            return '异常', f'概念 vs 命名实例 → 要么是错误，要么是等价性描述'
        return '异常', f'概念 vs 实例 → 罕见'
    return '未知', f'{la}/{lb}'


OBJ = {
    '7':        Obj('7', True, 'NatLit'),
    '8':        Obj('8', True, 'NatLit'),
    '函数A':    Obj('函数A', True, 'Function'),
    '函数B':    Obj('函数B', True, 'Function'),
    'R':        Obj('R', True, 'Real'),
    '素数':     Obj('素数', False, 'Prime', 'concept'),
    '自然数':   Obj('自然数', False, 'Nat', 'concept'),
    '二次函数': Obj('二次函数', False, 'Quadratic', 'concept'),
    '线性空间': Obj('线性空间', False, 'LinearSpace', 'concept'),
    '欧几里得空间': Obj('欧几里得空间', False, 'EuclideanSpace', 'concept'),
    '…的数':    Obj('…的数', False, 'RestrictedNat', 'concept'),
}

SHI_CASES = [
    ('7是素数',            '7', '素数', 'assert'),
    ('7是8',              '7', '8', 'assert'),
    ('…的数是素数',        '…的数', '素数', 'assert'),
    ('函数B是函数A',        '函数B', '函数A', 'assert'),
    ('二次函数是函数A',     '二次函数', '函数A', 'assert'),
    ('R是欧几里得空间',     'R', '欧几里得空间', 'assert'),
    ('欧几里得空间是线性空间', '欧几里得空间', '线性空间', 'assert'),
    ('素数是…的数（定义）',  '素数', '…的数', 'define'),
]
print(f'{"句子":<22}{"A层级":<10}{"B层级":<10}{"读法":<12}说明')
print('-' * 74)
for name, a, b, act in SHI_CASES:
    A, B = OBJ[a], OBJ[b]
    la, lb, rel = levels_pair(A, B)
    kind, expl = shi(A, B, act)
    print(f'{name:<22}{la:<10}{lb:<10}{kind:<12}{expl}')
print()
print('尽头规则的效果：')
print('  · 「函数B是函数A」两侧都是命名实例 → 只可能是相等，绝不是「实例是概念」')
print('  · 「二次函数是函数A」概念 vs 命名实例 → 异常：要么错，要么是等价性描述')
print('  → 相对性只在「未命名概念」之间成立；命名实例是绝对实例')
print('  → 这让 4 格判定表变成可判定的：命名 = 绝对实例，无需查 KB 关系')
print()

# ================================================================ Q3 「的」
print('=' * 74)
print('Q3  「的」5 种结构：只有 2 种需要层级，且只决定结果层级、不选读法')
print('=' * 74)

ORDER = {'concept': 1, 'instance': 0}


@dataclass
class Ph:
    text: str
    cat: str        # 'nom' 名词性 | 'prop' 性质
    lvl: str        # 'concept' | 'instance' | 'ref'
    det: str = ''   # lvl=='ref' 时 'generic' | 'specific'

    def lv(self):
        if self.lvl == 'ref':
            return 'concept' if self.det == 'generic' else 'instance'
        return self.lvl

    def tag(self):
        c = '名' if self.cat == 'nom' else '性'
        return c + '·' + {'concept': '概念', 'instance': '实例', 'ref': '指代'}[self.lvl]


def de(A, B=None):
    """「的」的五种结构。返回 (结果, 结构编号, 是否需要层级)"""
    if B is None:                                    # 结构 4：名物化
        if A.cat == 'prop':
            return Ph(f'{A.text}的', 'nom', 'concept'), 4, False
        return Ph(f'{A.text}的', 'nom', A.lv()), 4, False
    if A.cat == 'prop' and B.cat == 'prop':          # 结构 5：性质+性质
        return Ph(f'{A.text}的{B.text}', 'prop', 'concept'), 5, False
    if A.cat == 'prop':                              # 结构 1：定语+名词
        return Ph(f'{A.text}的{B.text}', 'nom', B.lv()), 1, False
    if B.cat == 'prop':                              # 结构 3：名词+性质
        return Ph(f'{A.text}的{B.text}', 'prop', A.lv()), 3, True
    # 结构 2：名词+名词 → meet
    cands = [x for x in (A.lv(), B.lv()) if x]
    lvl = min(cands, key=lambda x: ORDER[x])
    return Ph(f'{A.text}的{B.text}', 'nom', lvl), 2, True


P = lambda t: Ph(t, 'prop', 'concept')
Nm = lambda t, l='concept', d='': Ph(t, 'nom', l, d)

DE_CASES = [
    ('大于2的7',       P('大于2'),   Nm('7', 'instance'),   '定语+实例'),
    ('大于2的数',       P('大于2'),   Nm('数', 'ref', 'generic'), '定语+指代'),
    ('大于2的素数',     P('大于2'),   Nm('素数', 'concept'),  '定语+概念'),
    ('大于2的这个数',   P('大于2'),   Nm('数', 'ref', 'specific'), '定语+特指'),
    ('素数的阶',       Nm('素数'),   Nm('阶', 'concept'),   '概念+概念'),
    ('场A的阶',        Nm('场A', 'instance'), Nm('阶', 'concept'), '实例+概念'),
    ('群的阶',         Nm('群'),     Nm('阶', 'concept'),   '概念+概念'),
    ('场的保守性',      Nm('场'),     P('保守性'),          '概念+性质'),
    ('场A的保守性',     Nm('场A', 'instance'), P('保守性'), '实例+性质'),
    ('整除的传递性',    P('整除'),    P('传递性'),          '性质+性质'),
]
print(f'{"句子":<16}{"结构":<6}{"需要层级":<9}{"结果":<12}说明')
print('-' * 74)
need = 0
for name, A, B, note in DE_CASES:
    r, sid, needs = de(A, B)
    need += needs
    print(f'{name:<16}#{sid:<5}{"是" if needs else "否":<9}{r.tag():<12}{note}')
for name, A in [('大于2的', P('大于2')), ('素数的', Nm('素数'))]:
    r, sid, needs = de(A)
    print(f'{name:<16}#{sid:<5}{"是" if needs else "否":<9}{r.tag():<12}名物化（无 head）')
print()
print(f'12 个测试句中需要层级的：{need} 处（结构 2 名词+名词、结构 3 名词+性质）')
print()
print('「的」比「是」简单的确切原因：')
print('  · 「是」用层级「选读法」（属于/相等/概念等同/子类/异常）→ 层级错了就读法错了')
print('  · 「的」用层级只「定结果层级」→ 装配规则由范畴决定，层级错了只是结果层级偏')
print('  · 「的」允许前后都是概念且无相对实例/概念关系（如「保守场的性质」）→ 不需要判相对性')
print()

# ================================================================ Q4 连接词难度
print('=' * 74)
print('Q4  连接词难度清单')
print('=' * 74)
CONN = [
    ('且',           '∧',              '易', '逻辑限定明确，一一对应'),
    ('或',           '∨',              '易', '同上'),
    ('不',           '¬',              '易', '同上'),
    ('如果A那么B',    'A → B',          '易', '同上'),
    ('如果A那么B否则C', 'if A then B else C', '中', '语序变体，需语法栈'),
    ('只有A才B',      'B → A',          '中', '逆序：结果在前'),
    ('除非A否则B',    '¬A → B',         '中', '逆序 + 否定'),
    ('之所以A是因为B', 'B → A',          '中', '逆序 + 语用'),
    ('因为A所以B',    'A → B',          '中', '逻辑是 →，但语用上断言 A、B 都成立 + 因果'),
    ('A的B',         '装配',            '难', '5 种结构，2 种需层级'),
    ('A是B',         '5 种读法',        '难', '层级 × 关系类型 × 言语行为'),
    ('把A',          '论元重排',         '中', '语序变换，类型不变'),
    ('被A',          '论元重排',         '中', '同上'),
]
print(f'{"连接词":<16}{"Lean":<22}{"难度":<6}原因')
print('-' * 74)
for name, lean, diff, why in CONN:
    print(f'{name:<16}{lean:<22}{diff:<6}{why}')
print()
print('难度分层：')
print('  易（4 个）：且 / 或 / 不 / 如果…那么  —— 逻辑限定明确，一一对应')
print('  中（6 个）：语序变体 + 语用附加（因为所以断言两端都成立，不是纯 →）')
print('  难（2 个）：的（5 结构）/ 是（5 读法）—— 只有这两个需要层级与关系类型')
print()

# ================================================================ Q5 C 声明类比
print('=' * 74)
print('Q5  C 声明类比：抽象声明符 vs 具体声明符')
print('=' * 74)
CMAP = [
    ('int',              '双线性函数',           '概念', '类型说明符'),
    ('int *',            '是内积的双线性函数',     '概念', '抽象声明符（无标识符）'),
    ('int *A',           '是内积的双线性函数A',    '实例', '具体声明符（有标识符）'),
    ('int (*)(int)',     '大于2的（数）',         '性质', '抽象声明符 = 缺口'),
    ('int (*f)(int)',    '大于2的数f',            '实例', '具体声明符 = 填上缺口'),
    ('const int *',      '线性且连续的双线性函数',  '概念', '限定符叠加，不改结构'),
    ('int *f(int)',      '素数的阶',             '概念', '声明符递归，函数型 head'),
    ('typedef int MyInt;', '定义新概念',          '—',   'typedef = 引入新类型名'),
    ('extern int x;',    '断言（声明）',          '—',   '声明 ≠ 定义'),
    ('int x = 5;',       '定义',                '—',   '定义'),
]
print(f'{"C 声明":<20}{"中文对应":<24}{"层级":<8}说明')
print('-' * 74)
for c, zh, lv, why in CMAP:
    print(f'{c:<20}{zh:<24}{lv:<8}{why}')
print()
print('C 声明精准的来源（三条）：')
print('  1. 语法无歧义 —— 一个声明符只有一种解析')
print('  2. 装配顺序由语法固定 —— 从内向外，标识符在最内')
print('  3. 每个位置角色固定 —— 说明符位 vs 声明符位')
print()
print('最关键的一条对应：')
print('  抽象声明符（无标识符）= 概念 / 性质    ← 缺口')
print('  具体声明符（有标识符）= 实例           ← 填上缺口')
print('  → 「是内积的双线性函数」无名字 → 概念；加「A」→ 实例')
print('  → 与 Q2 的尽头规则一致：有名字 = 绝对实例')
print()
print('类比的边界（必须承认）：')
print('  · C 的类型词汇有限且固定（int/char/指针/数组/函数）')
print('  · 中文词汇开放 → 结构精准性可以借，词汇解析仍需 KB')
print('  · C 声明不需要语境，中文需要（相对性、语用、歧义）')

# ================================================================ Q6 第二层
print()
print('=' * 74)
print('Q6  第二层：定义新概念 + 名词复用判定 + 依赖图边提取')
print('=' * 74)


@dataclass
class DefSentence:
    text: str
    new_name: str
    structure: list      # 依赖的概念/性质
    marked: bool = True  # 是否有构式标记（称为/定义为/叫做）


KB_NAMES = {'素数', '自然数', '整除', '大于', '线性空间', '欧几里得空间', '场', '保守场', '积分'}
DEFS = [
    DefSentence('素数是大于1且不被除了自身和因数之外的数整除的自然数',
                '素数', ['大于', '整除', '自然数'], marked=False),
    DefSentence('称积分路径不影响结果的场为保守场',
                '保守场', ['积分', '路径', '结果', '场'], marked=True),
    DefSentence('把满足交换律的群叫做阿贝尔群',
                '阿贝尔群', ['交换律', '群'], marked=True),
]
print('KB 已有概念：', '、'.join(sorted(KB_NAMES)))
print()
print(f'{"定义句":<40}{"新名":<10}{"在KB里":<8}{"判定":<20}依赖边')
print('-' * 74)
for d in DEFS:
    in_kb = d.new_name in KB_NAMES
    if not in_kb:
        verdict = '新建概念'
    else:
        verdict = '复用旧概念（是断言不是定义）'
    edges = ' '.join(f'{d.new_name}→{s}' for s in d.structure)
    print(f'{d.text[:38]:<40}{d.new_name:<10}{"是" if in_kb else "否":<8}{verdict:<20}{edges}')
print()
print('名词复用判定规则：')
print('  if 新名 ∉ KB                    → 新建概念')
print('  if 新名 ∈ KB 且结构差异 > 阈值    → 名词复用（同名不同概念，需消歧标记）')
print('  if 新名 ∈ KB 且结构差异 ≤ 阈值    → 复用旧概念（这句是断言，不是定义）')
print()
print('依赖图边提取：每条定义句贡献 [新名 → 结构中每个概念/性质] 的边')
print('  素数 → 大于 / 整除 / 自然数')
print('  保守场 → 积分 / 路径 / 结果 / 场')
print('  阿贝尔群 → 交换律 / 群')
print()
print('第二层带来的功能变化：')
print('  第一层：一个句子 → 一个 Lean 项（读懂句子）')
print('  第二层：多个句子 → KB 扩充 + 依赖图（搭建库）')
print('  用户写定义句 → 系统建概念 → 后续句子可用新概念')

# ================================================================ 汇总
print()
print('=' * 74)
print('汇总：基本元素与它们各自需要的解析深度')
print('=' * 74)
rows = [
    ('连接词（且/或/不/如果那么）', '逻辑限定', '一一对应，无需层级，无需 KB 关系'),
    ('连接词（语序变体）',          '语序 + 语用', '语法栈处理逆序；因为所以额外断言两端成立'),
    ('性质',                    '缺口 + KB 标签', 'fun (x : T) => P x，T 由后面概念/实例的 KB 标签对齐'),
    ('对象',                    '命名与否',     '有名字 = 绝对实例；无名字 = 可相对概念'),
    ('的',                      '范畴 + 层级',   '5 结构；2 种需层级，且只定结果层级不选读法'),
    ('是',                      '层级 × 关系 × 语用', '5 读法；命名实例做概念侧 → 异常'),
    ('定义新概念',                'KB 查重',      '新名 ∉ KB → 新建；∈ KB → 查结构差异判复用'),
]
for what, needs, how in rows:
    print(f'{what:<26}{needs:<18}{how}')
