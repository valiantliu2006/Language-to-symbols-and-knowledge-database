# -*- coding: utf-8 -*-
"""跑一批句子，把报告写到 cases.txt（UTF-8）"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)  # 仓库根目录（包含 leannlp 包）
sys.path.insert(0, ROOT)

from leannlp.pipeline import analyze, default_lexicon

CASES = [
    "2 是 素数",
    "4 是 素数",
    "7 是 素数",
    "2 整除 6",
    "3 大于 2",
    "大于 2 的 素数",
    "任意 素数 n，n 大于 1",
    "存在 素数 n，n 整除 6",
    "如果 2 是 素数 那么 2 大于 1",
    "只有 2 是 素数 才 2 大于 1",
    "除非 2 是 素数 否则 2 大于 1",
    "2 是 素数 且 3 是 素数",
    "2 是 素数 或 4 是 素数",
    "不但 2 是 素数 而且 3 是 素数",
    "一边 2 是 素数 一边 3 是 素数",
    "如果 2 是 素数 那么 3 是 素数 否则 4 是 素数",
    "设 n 是 素数，证明 n 大于 1",
    "设 n 是 素数，n 大于 1",
    "证明 2 是 素数",
    "验证 4 是 素数",
    "计算 3 加 4",
    "3 是 自然数",
    "这个数 大于 1",
    "光年 大于 1",
]

verify = '--no-verify' not in sys.argv
lx = default_lexicon()
out = []
for s in CASES:
    try:
        r = analyze(s, lx=lx, verify=verify)
        out.append(r.report())
    except Exception as e:                                   # noqa: BLE001
        import traceback
        out.append(f"句子：{s}\n异常：{e}\n{traceback.format_exc()}")
    out.append('=' * 70)
open(os.path.join(HERE, 'cases.txt'), 'w', encoding='utf-8').write('\n'.join(out))
print('ok')
