# -*- coding: utf-8 -*-
"""
zhkb.run_reverse —— 逆向生成验证（Lean → 中文）

运行：python -X utf8 run_reverse.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from leantag import TAGS, parse, Const, App, MathTags
from reverse import Reverse, check_consistency, detect_writing, WRITING, WRITING_BACK

W = 78
def h(t): print('=' * W); print(t); print('=' * W)


# ============================================================ 1 标签语境
h('1  数学标签 = 语境（换标签表即换语境）')
print(f'{"Lean":<18}{"中文":<22}{"类型":<20}{"范畴/层级"}')
print('-' * W)
for lean, t in TAGS.t.items():
    print(f'{lean:<18}{t.zh:<22}{t.ty:<20}{t.tag()}')
print()
print('泛化性：标签表是抽象的 MathTags；工程/医学/法律各换一套表即可。')
print('数学不是唯一语境，但在当前简化中先只做数学标签。')

# ============================================================ 2 层级判定
h('2  层级判定：命名 = 绝对实例；未命名 = 查关系边')
PAIRS = [('n7', 'Prime'), ('n8', 'n8'), ('fnB', 'fnA'), ('Quadratic', 'fnA'),
         ('Prime', 'Even'), ('Quadratic', 'Linear'), ('fnA', 'Linear')]
print(f'{"A":<14}{"B":<14}{"A层级":<10}{"B层级":<10}{"关系"}')
print('-' * W)
for a, b in PAIRS:
    ta, tb = TAGS.get(a), TAGS.get(b)
    la, lb, rk = TAGS.levels(ta, tb)
    print(f'{ta.zh:<14}{tb.zh:<14}{la:<10}{lb:<10}{rk or "—"}')
print()
print('尽头规则：fnB / fnA 都是命名实例 → 两侧恒为实例 → 只能落到 .eq')
print('相对性：Quadratic 相对 Linear 是实例（subclass_of）；相对 fnA 无关系 → 概念')

# ============================================================ 3 逆向生成
h('3  逆向生成：Lean → 中文（写法由 rel + 层级对决定）')
CASES = [
    ('7是素数（谓述）',        'Shi.shi .pred n7 Prime'),
    ('7是8（相等）',          'Shi.shi .eq n7 n8'),
    ('函数B是函数A（相等）',    'Shi.shi .eq fnB fnA'),
    ('素数是偶数（概念等同）',   'Shi.shi .equiv Prime Even'),
    ('7属于素数集（属于）',     'Shi.shi .elem n7 Prime'),
    ('二次函数是线性函数（子类）', 'Shi.shi .subclass Quadratic Linear'),
    ('大于2的素数（限制）',     'De.de pGt2 Prime'),
    ('7的素数性（实例+性质）',   'De.de n7 Prime'),
    ('大于2的（名物化）',       'fun (x : Nat) => x > 2'),
    ('任意素数n，n大于1',      '∀ (n : Nat), Prime n → n > 1'),
    ('素数的定义体',           '2 ≤ n7 ∧ ∀ k < n7, 2 ≤ k → ¬ (k ∣ n7)'),
    ('线性且二次',            'pLinear ∧ pInnerBilinear'),
]
print(f'{"说明":<24}{"Lean":<44}{"中文"}')
print('-' * W)
results = []
for name, src in CASES:
    zh = Reverse(TAGS, 0).gen(src)
    results.append((name, src, zh))
    print(f'{name:<24}{src[:42]:<44}{zh}')
print()
print('多风格（style 0 / 1）：')
for name, src, _ in results[:6]:
    zs = Reverse(TAGS).gen_all(src)
    print(f'  {name:<22}{zs[0]}   |   {zs[1]}')

# ============================================================ 4 层级一致性
h('4  层级一致性校验：写法必须能反查回 rel')
print(f'{"说明":<24}{"Lean rel":<12}{"生成写法":<16}{"校验"}')
print('-' * W)
ok = 0
for name, src, zh in results:
    good, note = check_consistency(src, zh)
    ok += good
    p = parse(src)
    rel = ''
    if isinstance(p, App) and isinstance(p.fn, Const) and len(p.args) >= 3:
        rn = p.args[0]
        rel = rn.name[1:] if isinstance(rn, Const) else ''
    w = detect_writing(zh)
    print(f'{name:<24}{rel or "—":<12}{w or "—":<16}{"✓" if good else "✗"} {note}')
print()
print(f'一致 {ok}/{len(results)}')
print()
print('校验的意义：比 rfl 等价更严格 —— 它检查「写法选择」与「层级判定」是否自洽。')
print('若写法无法反查回 rel，说明层级判定或写法表有漏洞。')

# ============================================================ 5 尽头规则在逆向
h('5  尽头规则在逆向生成中的表现')
print('「二次函数是函数A」—— 概念 vs 命名实例：')
ta, tb = TAGS.get('Quadratic'), TAGS.get('fnA')
la, lb, rk = TAGS.levels(ta, tb)
print(f'  层级：Quadratic={la}  fnA={lb}  关系={rk or "无"}')
print(f'  → (概念, 命名实例) 无 instance，Lean 侧 synthInstanceFailed')
print(f'  → 逆向生成时该句不存在；正向遇到时阻塞')
print()
print('「函数B是函数A」—— 两侧命名实例：')
ta, tb = TAGS.get('fnB'), TAGS.get('fnA')
la, lb, rk = TAGS.levels(ta, tb)
print(f'  层级：fnB={la}  fnA={lb}')
print(f'  → 只能落到 .eq → 「函数B是函数A」/「函数B等于函数A」')
print(f'  → 绝不是「实例是概念」')

# ============================================================ 6 往返
h('6  往返：Lean → 中文 → 读法应一致')
print('（正向端到端解析尚未实现，此处只校验写法 ↔ rel 的自洽性）')
print()
RT = [
    ('Shi.shi .pred n7 Prime', '7是素数', 'pred'),
    ('Shi.shi .eq n7 n8', '7是8', 'eq'),
    ('Shi.shi .equiv Prime Even', '素数是偶数', 'equiv'),
    ('Shi.shi .elem n7 Prime', '7属于素数', 'elem'),
    ('Shi.shi .subclass Quadratic Linear', '二次函数是线性函数的一种', 'subclass'),
]
print(f'{"Lean":<38}{"中文":<22}{"rel":<10}{"反查"}')
print('-' * W)
rok = 0
for src, expect_zh, rel in RT:
    zh = Reverse(TAGS, 0).gen(src)
    good, note = check_consistency(src, zh)
    rok += good
    print(f'{src[:36]:<38}{zh:<22}{rel:<10}{"✓" if good else "✗"}')
print()
print(f'反查一致 {rok}/{len(RT)}')

print()
print('=' * W)
print('汇总')
print('=' * W)
print('标签   数学标签 = 语境；(类型, 范畴, 命名) → 概念/实例/性质。换表即换语境')
print('层级   命名 = 绝对实例；未命名 = 查关系边。尽头规则打破相对性循环')
print('逆向   写法 = f(rel, 层级对)；连接词与定义一一对应，歧义只在「是」的写法')
print('校验   写法必须能反查回 rel —— 比 rfl 等价更严格，专查层级判定漏洞')
