# -*- coding: utf-8 -*-
"""
zhkb.run —— 端到端验证

运行：python -X utf8 run.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from core import (KB, KBItem, Prop, Ph, Lexicon, WordEntry, Candidate,
                  CONCEPT, INSTANCE, ORDER, de, shi, levels_pair, score,
                  PATTERNS, LOGIC, segment)
from kbdata import kb, lex, PROPS
from layer2 import DepGraph, DefSentence, judge, jaccard, extract_def
from verify import verify

W = 76
def h(t): print('=' * W); print(t); print('=' * W)


# ============================================================ 1 性质
h('1  性质 = 缺主语的谓词：fun (x : T) => P x')
print(f'{"性质":<26}{"下级结构":<10}{"缺口类型":<12}Lean')
print('-' * W)
for p in PROPS.values():
    print(f'{p.text:<26}{p.sub:<10}{p.hole:<12}{p.lean()}')
print()
print('四类下级结构：attr 单词定语 / rel 与项的关系 / concept 与概念的关系 / comp 组合')
print('缺口类型 T 不由词自带，由后面概念/实例的 KB 标签对齐')

# ============================================================ 2 的
h('2  「的」5 结构：只有 #2 #3 需要层级，且只定结果层级、不选读法')
P = lambda t, pr=None: Ph(t, 'prop', CONCEPT, prop=pr)
Nm = lambda t, l=CONCEPT, d='', it=None: Ph(t, 'nom', l, d, item=it)
DE_CASES = [
    ('大于2的7',      P('大于2', PROPS['大于2']), Nm('7', INSTANCE, it=kb.get('7')), '#1 定语+实例'),
    ('大于2的数',      P('大于2', PROPS['大于2']), Nm('数', 'ref', 'generic'),  '#1 定语+指代'),
    ('大于2的素数',    P('大于2', PROPS['大于2']), Nm('素数', CONCEPT, it=kb.get('素数')), '#1 定语+概念'),
    ('大于2的这个数',  P('大于2', PROPS['大于2']), Nm('数', 'ref', 'specific'), '#1 定语+特指'),
    ('素数的阶',      Nm('素数', it=kb.get('素数')), Nm('阶', CONCEPT),          '#2 概念+概念'),
    ('场A的阶',       Nm('场A', INSTANCE),          Nm('阶', CONCEPT),          '#2 实例+概念'),
    ('群的阶',        Nm('群', CONCEPT),            Nm('阶', CONCEPT),          '#2 概念+概念'),
    ('场的保守性',     Nm('场', CONCEPT),            P('保守性'),                '#3 概念+性质'),
    ('场A的保守性',    Nm('场A', INSTANCE),          P('保守性'),                '#3 实例+性质'),
    ('整除的传递性',   P('整除'),                    P('传递性'),                '#5 性质+性质'),
]
print(f'{"句子":<16}{"结构":<6}{"需层级":<8}{"结果":<12}说明')
print('-' * W)
need = 0
for name, A, B, note in DE_CASES:
    r, sid, needs = de(A, B)
    need += needs
    print(f'{name:<16}#{sid:<5}{"是" if needs else "否":<8}{r.tag():<12}{note}')
for name, A in [('大于2的', P('大于2', PROPS['大于2'])), ('素数的', Nm('素数', it=kb.get('素数')))]:
    r, sid, needs = de(A)
    print(f'{name:<16}#{sid:<5}{"是" if needs else "否":<8}{r.tag():<12}#4 名物化（无 head）')
print()
print(f'12 个测试句中需要层级的：{need} 处（只有 #2 #3）')
print('「的」比「是」简单的原因：')
print('  · 「是」用层级「选读法」→ 层级错了读法就错了')
print('  · 「的」用层级只「定结果层级」→ 装配规则由范畴决定')
print('  · 「的」允许前后都是概念且无相对实例/概念关系 → 不必判相对性')

# ============================================================ 3 是
h('3  「是」5 读法 + 尽头规则（命名实例 = 绝对实例）')
SHI_CASES = [
    ('7是素数',        '7', '素数', 'assert'),
    ('7是8',          '7', '8', 'assert'),
    ('函数B是函数A',    '函数B', '函数A', 'assert'),
    ('二次函数是函数A',  '二次函数', '函数A', 'assert'),
    ('素数是偶数',      '素数', '偶数', 'assert'),
    ('素数是…的数（定义）', '素数', '自然数', 'define'),
]
print(f'{"句子":<18}{"A层级":<10}{"B层级":<10}{"读法":<10}{"阻塞":<6}Lean / 说明')
print('-' * W)
cands = []
for name, a, b, act in SHI_CASES:
    A, B = kb.get(a), kb.get(b)
    la, lb, rk, ev = levels_pair(kb, A, B)
    reading, lean, evidence, blocked = shi(kb, A, B, act)
    c = Candidate(reading, lean, (la, lb), rk, act, tuple(evidence), blocked)
    score(c, kb, A, B)
    cands.append((name, c))
    print(f'{name:<18}{la:<10}{lb:<10}{reading:<10}{"是" if blocked else "否":<6}{lean}')
print()
print('尽头规则生效：')
print('  · 「函数B是函数A」两侧命名实例 → 只能落到 .eq（相等），绝不是「实例是概念」')
print('  · 「二次函数是函数A」概念 vs 命名实例 → 阻塞：要么错，要么是等价性描述')
print('  · Lean 侧对应：不为 (概念, 实例) 声明任何 instance（已实测 synthInstanceFailed）')

# ============================================================ 4 候选与评分
h('4  确定性候选 + 相似度评分（评分只排序，绝不新增候选）')
print(f'{"句子":<18}{"候选":<10}{"评分分解"}')
print('-' * W)
for name, c in cands:
    print(f'{name:<18}{c.reading:<10}{c.explain()}')
print()
print('评分维度（显式可审计）：声明优先级 / KB距离 / 层级匹配 / 语境满足 / 构式强度 / 阻塞惩罚')
print('纪律：不在候选集里的读法，评分再高也变不出来 —— 那是阻塞项的活儿')

# ============================================================ 5 句式
h('5  句式把编排压到少数几种可能')
print(f'{"句式":<16}{"槽位层级要求":<34}{"连接词":<8}{"言语行为":<8}{"强度"}')
print('-' * W)
for p in PATTERNS:
    slots = '  '.join(f'{n}:{c or "任意"}/{l or "任意"}' for n, c, l in p.slots)
    print(f'{p.name:<16}{slots:<34}{p.connective:<8}{p.act:<8}{p.strength}')

# ============================================================ 6 连接词难度
h('6  连接词难度分层')
by = {}
for w, (lean, cls, diff) in LOGIC.items():
    by.setdefault(diff, []).append(f'{w}→{lean}')
for diff in ('易', '中'):
    print(f'{diff}：' + '  '.join(by.get(diff, [])))
print('难：的（5 结构，2 种需层级）  是（5 读法，层级×关系×语用）')
print('「因为A所以B」逻辑是 A→B，但语用上断言 A、B 都成立 + 因果 → 落在「中」')

# ============================================================ 7 第二层
h('7  第二层：定义句 + 名词复用（Jaccard）+ 依赖图')
g = DepGraph()
g.add_many('素数', ['大于', '整除', '自然数'])
g.add_many('保守场', ['积分', '路径', '结果', '场'])
print('KB 已有概念：' + '、'.join(sorted(kb.items)))
print()
DEFS = [
    DefSentence('素数是大于1且不被除了自身和因数之外的数整除的自然数',
                '素数', ('大于', '整除', '自然数'), marked=False),
    DefSentence('称积分路径不影响结果的场为保守场',
                '保守场', ('积分', '路径', '结果', '场'), marked=True, marker='称'),
    DefSentence('把满足交换律的群叫做阿贝尔群',
                '阿贝尔群', ('交换律', '群'), marked=True, marker='把'),
    DefSentence('把满足结合律的群叫做阿贝尔群',
                '阿贝尔群', ('结合律', '群'), marked=True, marker='把'),
]
print(f'{"新名":<10}{"在KB":<6}{"动作":<10}{"Jaccard":<10}判定理由')
print('-' * W)
for d in DEFS:
    v = judge(kb, g, d)
    if v.action in ('new', 'reuse'):
        g.add_many(d.new_name, d.structure)
    print(f'{v.new_name:<10}{"是" if v.in_kb else "否":<6}{v.action:<10}'
          f'{(f"{v.jaccard:.2f}" if v.jaccard is not None else "—"):<10}{v.reason}')
print()
print('依赖图：')
print(g.show())
print()
print('判定规则（默认偏向复用，差别大才确认是名词复用）：')
print('  新名 ∉ KB                  → 新建概念')
print('  新名 ∈ KB 且 Jaccard > 阈值 → 名词复用（同名不同概念，需消歧标记）')
print('  新名 ∈ KB 且 Jaccard ≤ 阈值 → 复用旧概念（这句是断言，不是定义）')

# ============================================================ 8 Lean 验证
h('8  Lean 4.37.1 实际编译验证')
EXPRS = [
    ('7是素数（谓述）',       'Shi.shi .pred n7 Prime'),
    ('7是8（相等）',         'Shi.shi .eq n7 n8'),
    ('函数B是函数A（相等）',   'Shi.shi .eq fnB fnA'),
    ('…的数是素数（概念等同）', 'Shi.shi .equiv (fun n => 2 ≤ n ∧ ∀ k < n, 2 ≤ k → ¬ (k ∣ n)) Prime'),
    ('大于2的素数（限制）',    'De.de pGt2 Prime'),
    ('7的素数性（实例+性质）',  'De.de n7 Prime'),
    ('大于2的7（证明义务）',    '⟨n7, by decide⟩ : {x : Nat // x = n7 ∧ x > 2}'),
]
ok, res, out = verify([e for _, e in EXPRS])
print(f'{"句子":<24}{"Lean 表达式":<58}{"结果"}')
print('-' * W)
npass = 0
for (name, e), (_, passed, errs) in zip(EXPRS, res):
    npass += passed
    print(f'{name:<24}{e[:56]:<58}{"通过" if passed else "未通过"}')
    if not passed:
        for ln in errs[:2]:
            print(f'    {ln}')
print()
print(f'通过 {npass}/{len(EXPRS)}')
print()
print('尽头规则的 Lean 侧证据（单独实测）：')
print('  Shi.shi .pred Quadratic fnA  →  synthInstanceFailed')
print('  Shi ((Nat→Nat)→Prop) (Nat→Nat) RelKind.pred ?m.3 无 instance')
print('  → 「二次函数是函数A」在 Lean 里结构上不可能，与判定表一致')

print()
print('=' * W)
print('汇总')
print('=' * W)
print('性质   缺口 + KB 标签对齐 → fun (x : T) => P x（4 类下级结构）')
print('对象   有名字 = 绝对实例；无名字 = 可相对概念（尽头规则）')
print('的     5 结构；只有 #2 #3 需层级，且只定结果层级不选读法')
print('是     5 读法 = f(层级对, 关系类型, 言语行为)；(概念,实例) 无 instance')
print('候选   确定性枚举（句式 × 槽位 × 层级 × 关系 × 言语行为），评分只排序')
print('第二层 定义句 → 依赖图 + KB 扩充；名词复用用 Jaccard 边集合差异')
