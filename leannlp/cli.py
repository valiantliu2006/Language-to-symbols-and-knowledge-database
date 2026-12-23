# -*- coding: utf-8 -*-
"""命令行入口：python -m leannlp "2 是 素数" """
from __future__ import annotations
import argparse
import json
import sys

from .kb import KBS
from .pipeline import analyze, default_lexicon


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog='leannlp', description='基于 Lean 的中文语义解析')
    ap.add_argument('text', nargs='*', help='要分析的中文句子')
    ap.add_argument('--kb', default='math', choices=list(KBS), help='知识库')
    ap.add_argument('--no-verify', action='store_true', help='不调用 lean 验证')
    ap.add_argument('--explicit', action='store_true', help='生成全显式 @ 形式')
    ap.add_argument('--max-cands', type=int, default=8)
    ap.add_argument('--json', action='store_true', help='输出 JSON')
    ap.add_argument('--learn', nargs=2, metavar=('词', '意义类型'),
                    help='把新词写入可学习字典（逗号分隔多个意义类型）')
    ap.add_argument('--dict', default=None, help='可学习字典路径')
    a = ap.parse_args(argv)

    lx = default_lexicon(a.dict)
    if a.learn:
        word, meanings = a.learn
        lx.add(word, [m.strip() for m in meanings.split(',')], source='learned',
               note='命令行学习')
        path = a.dict or __import__('os').path.join(
            __import__('os').path.dirname(__file__), 'data', 'dict.json')
        lx.to_json(path, only_learned=True)
        print(f'已写入字典：{word} → {meanings}（{path}）')
        return 0

    if not a.text:
        ap.print_help()
        return 1
    rc = 0
    for s in a.text:
        r = analyze(s, kb_name=a.kb, lx=lx, verify=not a.no_verify,
                    explicit=a.explicit, max_cands=a.max_cands)
        if a.json:
            print(json.dumps({
                'text': r.text, 'ok': r.ok, 'kind': r.kind, 'verb': r.verb,
                'tokens': r.tokens, 'word_types': r.word_types, 'ctx': r.ctx,
                'ty': r.ty, 'requirement': r.requirement, 'conditions': r.conditions,
                'lean': r.lean, 'verified': r.verified, 'proved_by': r.proved_by,
                'links': r.links, 'settings': r.settings,
                'issues': [{'kind': i.kind, 'origin': i.origin, 'ty': i.ty,
                            'candidates': i.candidates, 'detail': i.detail}
                           for i in r.issues],
                'note': r.note,
            }, ensure_ascii=False, indent=2))
        else:
            print(r.report())
            print('-' * 60)
        if r.kind == 'fail':
            rc = 2
    return rc


if __name__ == '__main__':
    sys.exit(main())
