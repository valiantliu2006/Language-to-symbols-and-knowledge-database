# -*- coding: utf-8 -*-
"""逆向工程研究：Lean → 中文 → Lean 往返，量化“语言与意义的落差”"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)  # 仓库根目录（包含 leannlp 包）
sys.path.insert(0, ROOT)

from leannlp.core import State
from leannlp.emit import Emitter
from leannlp.kb import math_kb, resolve
from leannlp.leanparse import LeanParser
from leannlp.lexicon import seed_lexicon
from leannlp.pipeline import analyze, run_lean
from leannlp.reverse import Reverser

CASES = [
    "Prime 2",
    "¬ Prime 4",
    "Prime 2 ∧ Prime 3",
    "Prime 2 ∨ Prime 4",
    "Prime 2 → 2 ≤ 2",
    "∀ (n : Nat), Prime n → 2 ≤ n",
    "∃ (n : Nat), Prime n ∧ n ∣ 6",
    "∀ (n : Nat), n + 0 = n",
    "2 ∣ 6",
    "3 > 2",
    "Sq 3 = 9",
    "Odd 7",
    "Even 4",
    "∀ (n : Nat), ¬ (n < n)",
    "IfElse (Prime 4) (1 = 1) (1 = 2)",
    "(3 : Nat)",
    "fun (n : Nat) => n > 2 ∧ Prime n",
    "∀ (n : Nat), Even n → ∃ (k : Nat), n = k + k",
]

STYLES = ['plain', 'inverted', 'causal', 'varied', 'elevated']


def norm(s: str) -> str:
    return ' '.join(s.replace('(', ' ( ').replace(')', ' ) ').split())


def lean_equiv(a: str, b: str, prelude: str) -> bool:
    """用 Lean 判定两个项是否定义相等（表示不同但意义相同）"""
    code = prelude + f"\nexample : ({a}) = ({b}) := rfl\n"
    ok, _ = run_lean(code)
    return bool(ok)


def main() -> int:
    kb = math_kb()
    lx = seed_lexicon()
    out = []
    ok_n = tot_n = 0
    for src in CASES:
        st = State()
        kb.register(st)
        lp = LeanParser(kb, st)
        try:
            term = lp.parse(src)
        except Exception as e:                                # noqa: BLE001
            out.append(f"【{src}】Lean 解析失败：{e}")
            continue
        term, _ = resolve(term, st, kb)
        em = Emitter(kb, st)
        lean_a = em.t(term)
        out.append(f"【Lean】{src}")
        out.append(f"   规范化输出：{lean_a}")
        for style in STYLES:
            rv = Reverser(kb, lx, style=style)
            try:
                zh = rv.gen(term)
            except Exception as e:                            # noqa: BLE001
                out.append(f"   [{style}] 生成失败：{e}")
                continue
            r = analyze(zh, lx=lx, verify=False)
            got = r.requirement if r.kind != 'fail' else f"解析失败（{r.note}）"
            same = norm(got) == norm(lean_a)
            tot_n += 1
            if same:
                ok_n += 1
                flag = '✓ 表示一致'
            elif r.kind != 'fail' and lean_equiv(lean_a, got, kb.prelude):
                ok_n += 1
                flag = '≈ 语义等价（表示不同）'
            else:
                flag = '✗ 意义不同'
            out.append(f"   [{style}] {zh}")
            out.append(f"        {flag} 还原：{got}")
        out.append('')
    out.append(f"往返一致率：{ok_n}/{tot_n}")
    open(os.path.join(HERE, 'roundtrip.txt'), 'w', encoding='utf-8').write('\n'.join(out))
    print(f"往返一致率 {ok_n}/{tot_n}")
    return 0


if __name__ == '__main__':
    sys.exit(main())
