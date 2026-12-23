# -*- coding: utf-8 -*-
"""
pipeline.py —— 端到端：分词 → 语用切分 → 搜索解析 → 意义解析 → 生成 Lean → 验证

产出两类结果：
  * 事实 fact  ：Γ ⊢ P        → theorem（自动尝试策略，失败则标待证）
  * 任务 task  ：Γ ⊢ ?g       → 条件 = 语境，要求 = 目标（动词标签决定形状）
"""
from __future__ import annotations
import os
import subprocess
import tempfile
from dataclasses import dataclass, field
from typing import List, Optional, Tuple

from .core import (PROP, TYPE, Const, Ctx, State, ctx_add, ctx_names, metas_of,
                   show, show_ctx)
from .emit import Emitter
from .kb import KBS, Issue, KB, link, resolve
from .lexicon import Lexicon, seed_lexicon, tokenize
from .parser import Cand, Parser

COND_MARKERS = {'设', '已知', '假设', '假定'}
TASK_MARKERS = {'证明', '求证', '证', '请证明', '验证', '判断', '判定', '检查',
                '计算', '求', '算出', '求值'}
COMPUTE_MARKERS = {'计算', '求', '算出', '求值'}
TACTICS = ['decide', 'omega', 'simp', 'rfl', 'exact?']

LEAN_BIN_CANDIDATES = [
    os.environ.get('LEAN_BIN'),
    'lean',
]


def find_lean() -> Optional[str]:
    for c in LEAN_BIN_CANDIDATES:
        if not c:
            continue
        if os.path.isabs(c) and os.path.exists(c):
            return c
        return c
    return None


def run_lean(code: str, lean_bin: Optional[str] = None, timeout: int = 180
             ) -> Tuple[Optional[bool], str]:
    bin_ = lean_bin or find_lean()
    if not bin_:
        return None, '未找到 lean 可执行文件（可用环境变量 LEAN_BIN 指定）'
    d = os.path.join(tempfile.gettempdir(), 'leannlp_check')
    os.makedirs(d, exist_ok=True)
    p = os.path.join(d, 'check.lean')
    with open(p, 'w', encoding='utf-8') as f:
        f.write(code)
    try:
        r = subprocess.run([bin_, p], capture_output=True, text=True,
                           encoding='utf-8', errors='replace', timeout=timeout)
        out = (r.stdout or '') + (r.stderr or '')
        ok = (r.returncode == 0) and ('error' not in out.lower())
        return ok, out.strip()
    except Exception as e:                                     # noqa: BLE001
        return False, f'运行 lean 失败：{e}'


# ------------------------------------------------------------------ 语用切分

def _trim_span(toks, span):
    a, b = span
    while a < b and toks[a].kind == 'punct':
        a += 1
    while b > a and toks[b - 1].kind == 'punct':
        b -= 1
    return (a, b)


def pragmatic_split(toks):
    """用语法栈的界标顺序把句子切成 条件段 / 目标段。

    返回 (条件段, 目标段, 动词标记)。界标顺序即语法栈检查顺序：
    条件标记必须先于任务标记出现，否则视为倒装并给出提示。
    """
    n = len(toks)
    ic = next((i for i, t in enumerate(toks) if t.text in COND_MARKERS), None)
    it = next((i for i, t in enumerate(toks)
               if t.text in TASK_MARKERS and (ic is None or i > ic)), None)
    verb = toks[it].text if it is not None else ''
    if ic is not None and it is not None:
        return _trim_span(toks, (ic + 1, it)), (it, n), verb
    if ic is not None:
        comma = next((i for i in range(ic + 1, n) if toks[i].kind == 'punct'), None)
        if comma is None:
            return _trim_span(toks, (ic + 1, n)), None, verb
        return _trim_span(toks, (ic + 1, comma)), _trim_span(toks, (comma + 1, n)), verb
    if it is not None:
        return None, (it, n), verb
    return None, (0, n), verb


def declare_idents(parser: Parser, toks, span, ctx: Ctx) -> Ctx:
    """条件段里未声明的标识符引入为新变量（类型待定，由后续合一确定）。"""
    st = parser.st
    for i in range(span[0], span[1]):
        t = toks[i]
        if t.kind == 'ident' and all(e.name != t.text for e in ctx):
            ty = st.fresh_meta(TYPE, ctx_names(ctx), origin=f'<{t.text}的类型>')
            ctx = ctx_add(ctx, t.text, ty, 'var')
    return ctx


# ------------------------------------------------------------------ 结果

@dataclass
class Analysis:
    text: str
    tokens: List[str] = field(default_factory=list)
    ok: bool = False
    kind: str = 'fail'                  # fact | task | fail
    verb: str = ''
    word_types: List[Tuple[str, str]] = field(default_factory=list)
    ctx: str = ''
    term: str = ''
    ty: str = ''
    conditions: List[str] = field(default_factory=list)
    requirement: str = ''
    lean: str = ''
    verified: Optional[bool] = None
    lean_output: str = ''
    proved_by: str = ''
    links: List[str] = field(default_factory=list)
    issues: List[Issue] = field(default_factory=list)
    settings: List[dict] = field(default_factory=list)
    trace: str = ''
    note: str = ''

    def report(self) -> str:
        L = [f"句子：{self.text}", f"分词：{' / '.join(self.tokens)}"]
        if self.word_types:
            L.append("词 → 类型：")
            L += [f"    {w} : {t}" for w, t in self.word_types]
        L.append(f"语境：{self.ctx or '∅'}")
        if self.kind == 'fail':
            L.append(f"解析失败：{self.note}")
        else:
            L.append(f"类型：{self.ty}")
            name = {'fact': '事实', 'task': '任务', 'np': '名词短语/实例读法'}.get(
                self.kind, self.kind)
            L.append(f"种类：{name}" + (f"（动词标签：{self.verb}）" if self.verb else ''))
            if self.note:
                L.append(f"说明：{self.note}")
            if self.conditions:
                L.append("条件：" + "；".join(self.conditions))
            if self.requirement:
                L.append(f"要求：{self.requirement}")
            if self.links:
                L.append("知识库链接：" + "；".join(self.links))
            if self.proved_by:
                L.append(f"自动证明/计算：{self.proved_by}")
        if self.settings:
            L.append("额外设定（需人工确认）：")
            for s in self.settings:
                L.append(f"    {s['name']} : {s['type']}  ← 来自「{s['origin']}」")
        for i in self.issues:
            if i.kind == 'ambiguous':
                L.append(f"歧义：「{i.origin}」可匹配 {i.candidates}（{i.detail}）")
            elif i.kind == 'ctx_missing':
                L.append(f"语境缺失：「{i.origin}」需要 {i.ty}，{i.detail}")
            elif i.kind == 'unset':
                L.append(f"未设定：「{i.origin}」类型 {i.ty}（{i.detail}）")
        if self.lean:
            body = self.lean
            k = body.rfind('end ZHLang')
            if k >= 0:
                body = body[k + len('end ZHLang'):]
            L.append("Lean 声明：")
            L += ["    " + ln for ln in body.strip().splitlines()]
        if self.verified is not None:
            L.append(f"Lean 验证：{'通过' if self.verified else '未通过'}")
            if self.lean_output and not self.verified:
                L += ["    " + ln for ln in self.lean_output.splitlines()[:12]]
        if self.trace:
            L.append("推导树：")
            L += ["    " + ln for ln in self.trace.splitlines()]
        return "\n".join(L)


# ------------------------------------------------------------------ 主流程

def default_lexicon(dict_path: Optional[str] = None) -> Lexicon:
    lx = seed_lexicon()
    p = dict_path or os.path.join(os.path.dirname(__file__), 'data', 'dict.json')
    lx.load_json(p)
    return lx


def analyze(text: str, kb_name: str = 'math', lx: Optional[Lexicon] = None,
            verify: bool = True, explicit: bool = False, max_cands: int = 8,
            lean_bin: Optional[str] = None) -> Analysis:
    lx = lx or default_lexicon()
    kb: KB = KBS[kb_name]()
    st = State()
    kb.register(st)
    toks = tokenize(text, lx)
    while toks and toks[-1].kind == 'punct' and toks[-1].text in '。！？':
        toks.pop()
    res = Analysis(text, [t.text for t in toks])
    parser = Parser(lx, kb, st, max_cands=max_cands)
    cond_span, goal_span, verb_hint = pragmatic_split(toks)
    if goal_span is None:
        res.note = '只有条件没有要求（缺少目标段）'
        return res

    ctx: Ctx = ()
    if cond_span:
        ctx = declare_idents(parser, toks, cond_span, ctx)
        cands = parser.parse(toks, cond_span[0], cond_span[1], ctx, PROP)
        if not cands:
            res.note = f'条件段「{"".join(t.text for t in toks[cond_span[0]:cond_span[1]])}」无法解析'
            res.issues = parser.issues
            return res
        best = cands[0]
        st.restore(best.snap)
        # 假设的类型是命题本身（命题即类型），不是命题的类型
        ctx = ctx_add(best.ctx, 'h1', best.term, 'hyp')

    exp = Const('Nat') if verb_hint in COMPUTE_MARKERS else PROP
    cands = parser.parse(toks, goal_span[0], goal_span[1], ctx, exp)
    np_mode = False
    if not cands:
        # 第二遍：不预设类型，识别名词短语 / 实例读法
        cands = parser.parse(toks, goal_span[0], goal_span[1], ctx, None)
        np_mode = True
    if not cands:
        res.note = (f'目标段「{"".join(t.text for t in toks[goal_span[0]:goal_span[1]])}」'
                    f'在预期类型 {show(exp)} 下无解')
        res.issues = parser.issues
        return res
    best = cands[0]
    st.restore(best.snap)

    # 词 → 类型（意义解析前的形状）
    res.word_types = [(st.meta_origin.get(m, '?'), show(st.zonk(st.meta_ty.get(m, TYPE))))
                      for m in sorted(metas_of(st.zonk(best.term)))
                      if st.meta_origin.get(m, '')]

    # 意义解析：类型 × 标签 × 语境 → 知识库声明
    term, issues = resolve(best.term, st, kb)
    res.issues = issues + parser.issues
    ty = st.infer(best.ctx, term) or best.ty
    res.ctx = show_ctx(best.ctx)
    res.term = show(term)
    res.ty = show(ty)
    res.trace = best.trace.render() if best.trace else ''
    res.kind = 'task' if (best.task or verb_hint) else 'fact'
    res.ok = True
    res.verb = (best.task.verb if best.task else
                ('compute' if verb_hint in COMPUTE_MARKERS else
                 ('prove' if verb_hint else '')))
    if np_mode:
        res.kind = 'np'
        res.note = '不是完整句子：得到的是名词短语 / 实例读法'

    em = Emitter(kb, st, explicit=explicit)
    goal = em.t(term)
    ty_s = em.t(ty)
    binders = em.binders(best.ctx)
    res.conditions = [f"({e.name} : {em.t(e.ty)})" + ('〔假设〕' if e.kind == 'hyp' else '')
                      for e in best.ctx]
    res.requirement = goal
    res.settings = [{'name': nm, 'type': em.t(t), 'origin': st.meta_origin.get(mid, '')}
                    for mid, nm in em.unset.items() for t in [em.unset_types[nm]]]

    # 知识库链接
    if res.kind != 'np':
        for l in link(ty, best.ctx, st, kb)[:3]:
            pre = '，'.join(show(p) for p in l.premises) or '无'
            res.links.append(f"{l.lemma}（未满足前提：{pre}）")

    res.lean = _build_lean(kb, em, binders, goal, ty_s, res)
    if verify:
        _verify(res, kb, em, binders, goal, ty_s, lean_bin)
    return res


def _build_lean(kb: KB, em: Emitter, binders: str, goal: str, ty_s: str,
                res: Analysis) -> str:
    head = kb.prelude + "\n" + em.axiom_block()
    if res.kind == 'np':
        return head + f"\ndef np_1 {binders} : {ty_s} := {goal}\n"
    if res.verb == 'compute':
        return head + f"\ndef task_1 {binders} : Nat := {goal}\n#eval task_1\n"
    return head + f"\ntheorem task_1 {binders} : {goal} := by sorry\n"


def _verify(res: Analysis, kb: KB, em: Emitter, binders: str, goal: str, ty_s: str,
            lean_bin: Optional[str]) -> None:
    head = kb.prelude + "\n" + em.axiom_block()
    if res.kind == 'np':
        code = head + f"\ndef np_1 {binders} : {ty_s} := {goal}\n"
        ok, out = run_lean(code, lean_bin)
        res.verified, res.lean_output, res.lean = ok, out, code
        return
    if res.verb == 'compute':
        code = head + f"\ndef task_1 {binders} : Nat := {goal}\n#eval task_1\n"
        ok, out = run_lean(code, lean_bin)
        res.verified, res.lean_output = ok, out
        for ln in out.splitlines():
            if ln.strip().isdigit():
                res.proved_by = f'计算结果 = {ln.strip()}'
                break
        return
    for tac in TACTICS:
        code = head + f"\ntheorem task_1 {binders} : {goal} := by {tac}\n"
        ok, out = run_lean(code, lean_bin)
        if ok and 'sorry' not in out:
            res.verified, res.lean_output = True, out
            res.proved_by = tac
            res.lean = code
            return
    code = head + f"\ntheorem task_1 {binders} : {goal} := by sorry\n"
    ok, out = run_lean(code, lean_bin)
    res.verified, res.lean_output = ok, out
    res.lean = code
