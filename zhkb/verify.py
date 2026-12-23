# -*- coding: utf-8 -*-
"""
zhkb.verify —— Lean 生成与编译验证

「编译通过」与「语义保真」是两个指标，本模块只管前者；
后者由回译 + rfl 等价 + 层级一致性另行检查。
"""
import os
import shutil
import subprocess
import tempfile

LEAN = os.environ.get('LEAN_BIN') or shutil.which('lean') or 'lean'
KB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean', 'zh_kb.lean')


def load_kb() -> str:
    with open(KB_PATH, encoding='utf-8') as f:
        return f.read()


def verify(exprs, prelude=None, timeout=180):
    """把若干 Lean 表达式放进 KB 上下文里编译。
    返回 (是否全部通过, [(表达式, 是否通过, 错误信息)], 原始输出)

    用 `def chkN := (expr)` 而非 `example : _ := expr` ——
    后者的 `_` 在 header 里先解析，无法从 body 推断（lean.inferDefTypeFailed）。
    """
    kb_src = prelude if prelude is not None else load_kb()
    body = kb_src.rsplit('end ZHKb', 1)[0]
    lines = [body, '', '-- ===== 生成的待验证项 =====']
    line_of = {}
    for i, e in enumerate(exprs):
        line_of[len(lines) + 1] = i          # def 所在行号（1-based）
        lines.append(f'def chk{i} := ({e})')
    lines.append('')
    lines.append('end ZHKb')
    src = '\n'.join(lines)

    path = None
    try:
        with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False,
                                         encoding='utf-8') as f:
            f.write(src)
            path = f.name
        p = subprocess.run([LEAN, path], capture_output=True, text=True,
                           encoding='utf-8', errors='replace', timeout=timeout)
        out = (p.stdout or '') + (p.stderr or '')
        base = os.path.basename(path)
        errs_by = {i: [] for i in range(len(exprs))}
        for ln in out.splitlines():
            if not ln.startswith(base + ':') or 'error' not in ln:
                continue
            try:
                no = int(ln.split(':', 2)[1])
            except (ValueError, IndexError):
                continue
            # 归属到该行所在的 chk
            owner = None
            for start, idx in sorted(line_of.items()):
                if no >= start:
                    owner = idx
            if owner is not None:
                errs_by[owner].append(ln)
        results = [(e, not errs_by[i], errs_by[i][:3]) for i, e in enumerate(exprs)]
        return all(ok for _, ok, _ in results), results, out
    except subprocess.TimeoutExpired:
        return False, [(e, False, ['timeout']) for e in exprs], 'timeout'
    finally:
        if path and os.path.exists(path):
            try:
                os.unlink(path)
            except OSError:
                pass


def verify_one(expr, timeout=180):
    ok, res, out = verify([expr], timeout=timeout)
    return ok, (res[0][2] if res else []), out
