# -*- coding: utf-8 -*-
"""
parser.py —— 类型导向的搜索式解析

“语句操作是搜索”：一个字符串拆成词，每个词给出一组候选意义类型；
语法公式给出无类型的骨架与槽位类型要求；组合规则只有两条（顺序/逆序应用）。
搜索由**预期类型**与**合一**剪枝，每一级组合都做**语境统一**检查。

实现要点（重要）：
  搜索是带回溯的深度优先。**每个候选自带状态快照**（Cand.snap），
  消费方在使用候选前必须先 st.restore(cand.snap)，用完再回滚。
  候选必须“惰性产生、即时快照”，否则批量计算会让状态互相污染。
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Iterator, List, Optional, Tuple

from .core import (PROP, TYPE, App, Const, Ctx, CtxEntry, Lam, Meta, NatLit, Pi, Sort,
                   State, Term, Var, arrow, ctx_add, ctx_merge, ctx_names, fresh_name,
                   metas_of, pi, show, show_ctx, subst)
from .grammar import FORMULAS, Formula, Marker, Slot, GrammarStack, build_conn, segment
from .kb import Issue, KB
from .lexicon import Lexicon, Token
from .meaning import get as get_mt


@dataclass
class Trace:
    rule: str
    note: str = ''
    children: List['Trace'] = field(default_factory=list)

    def render(self, indent: int = 0) -> str:
        pad = '  ' * indent
        s = f"{pad}· {self.rule}" + (f"  [{self.note}]" if self.note else '')
        for c in self.children:
            if c is not None:
                s += '\n' + c.render(indent + 1)
        return s


@dataclass
class TaskInfo:
    verb: str                # prove | verify | compute | cond
    goal: Term
    goal_ty: Term


@dataclass
class Cand:
    ctx: Ctx
    term: Term
    ty: Term
    cost: float = 0.0
    trace: Optional[Trace] = None
    snap: Optional[tuple] = None
    task: Optional[TaskInfo] = None
    lo: int = 0                       # 覆盖的 token 起点
    hi: int = 0                       # 覆盖的 token 终点
    args: Tuple[Tuple[int, int], ...] = ()   # 中心语已填参数的位置（按参数顺序）
    reverse: bool = False             # 中心语的参数是否按表面逆序填充（系词）


@dataclass
class Binder:
    name: str
    alpha: Term
    hyp_name: Optional[str] = None
    hyp_ty: Optional[Term] = None
    snap: Optional[tuple] = None


class Parser:
    def __init__(self, lx: Lexicon, kb: KB, st: State,
                 max_cands: int = 8, max_nodes: int = 4000) -> None:
        self.lx, self.kb, self.st = lx, kb, st
        self.max_cands = max_cands
        self.max_nodes = max_nodes
        self.nodes = 0
        self.issues: List[Issue] = []
        self.stack = GrammarStack()

    # ------------------------------------------------------------ 工具
    def _tick(self) -> bool:
        self.nodes += 1
        return self.nodes <= self.max_nodes

    def issue(self, kind: str, origin: str, ty: str = '', detail: str = '',
              candidates=()) -> None:
        key = (kind, origin, ty, detail)
        if any((i.kind, i.origin, i.ty, i.detail) == key for i in self.issues):
            return
        self.issues.append(Issue(kind, origin, ty, list(candidates), detail))

    def mk(self, conn: str, ctx: Ctx):
        """产生“待定连接子”元变量（意义待知识库匹配），返回 (项, 类型)"""
        mt = get_mt(conn)
        ty = self.instantiate_mt(mt, ctx, origin=f'<{conn}>')
        m = self.st.fresh_meta(ty, ctx_names(ctx), origin=f'<{conn}>', tags=mt.tags)
        return m, ty

    def instantiate_mt(self, mt, ctx: Ctx, origin: str = '') -> Term:
        """实例化意义类型：占位符换成新鲜元变量，并按标签用知识库的类型满足。"""
        st = self.st
        mapping = {}

        def go(t: Term) -> Term:
            if isinstance(t, Meta) and t.id < 0:
                if t.id not in mapping:
                    mapping[t.id] = st.fresh_meta(TYPE, ctx_names(ctx), origin)
                return mapping[t.id]
            if isinstance(t, App):
                return App(go(t.fn), go(t.arg))
            if isinstance(t, Pi):
                return Pi(t.var, go(t.dom), go(t.cod), t.implicit)
            if isinstance(t, Lam):
                return Lam(t.var, go(t.dom), go(t.body))
            return t

        ty = go(mt.ty)
        for ph_id, ph_tags in mt.ph_tags.items():
            if ph_id not in mapping:
                continue
            m = mapping[ph_id]
            st.meta_ph_tags[m.id] = frozenset(ph_tags)
            cands = self.kb.types_by_tags(ph_tags)
            if len(cands) == 1:
                st.solve(m.id, Const(cands[0].name))
            elif not cands:
                self.issue('unset', origin, f'?{m.id}',
                           f"知识库「{self.kb.name}」没有标签 {sorted(ph_tags)} 的类型")
        return ty

    def accept(self, c: Cand, expected: Optional[Term]) -> bool:
        if expected is None:
            return True
        st = self.st
        ty = st.zonk(c.ty)
        if isinstance(expected, Sort) and isinstance(ty, Meta):
            mty = st.zonk(st.meta_ty.get(ty.id, TYPE))
            if isinstance(mty, Sort):
                # 候选的类型本身是“某个类型”，不能被强行当成 sort（如实例读法 a : B）
                return False
        return st.unify(c.ty, expected)

    def apply(self, head: Term, head_ty: Term, arg: Term, arg_ty: Term, ctx: Ctx):
        """应用 head arg，自动插入隐式参数；返回 (项, 类型) 或 None"""
        st = self.st
        t = head
        ty = st.whnf(head_ty)
        while isinstance(ty, Pi) and ty.implicit:
            m = st.fresh_meta(ty.dom, ctx_names(ctx), origin='<隐式参数>')
            t = App(t, m)
            ty = st.whnf(subst(ty.cod, ty.var, m) if ty.var else ty.cod)
        if not isinstance(ty, Pi):
            return None
        if not st.unify(ty.dom, arg_ty):
            return None
        t = App(t, arg)
        res = st.zonk(subst(ty.cod, ty.var, arg) if ty.var else ty.cod)
        return t, res

    # ------------------------------------------------------------ 单词
    def word_cands(self, tok: Token, ctx: Ctx, lo: int = 0, hi: int = 1) -> List[Cand]:
        st = self.st
        out: List[Cand] = []

        def mk_cand(term, ty, cost, trace, reverse=False):
            c = Cand(ctx, term, ty, cost, trace, None, None, lo, hi, (), reverse)
            c.snap = st.snapshot()
            return c

        if tok.kind == 'num':
            out.append(mk_cand(NatLit(tok.value), Const('Nat'), 1.0,
                               Trace('数词', f"{tok.text} = {tok.value}")))
            return out
        if tok.kind == 'punct':
            return out
        if tok.kind == 'ident':
            ty = None
            for e in reversed(ctx):
                if e.name == tok.text:
                    ty = e.ty
                    break
            if ty is None:
                self.issue('unset', tok.text, '', '标识符未在语境中声明（可由“设/任意”引入）')
                return out
            out.append(mk_cand(Var(tok.text), st.zonk(ty), 1.0, Trace('标识符', tok.text)))
            return out
        lex = self.lx.get(tok.text)
        if lex is None:
            # 未知词：不预设任何意义，类型完全由语境约束，随后交给知识库匹配
            ty = st.fresh_meta(TYPE, ctx_names(ctx), origin=tok.text)
            m = st.fresh_meta(ty, ctx_names(ctx), origin=tok.text,
                              tags=frozenset({'pos:unknown'}))
            out.append(mk_cand(m, ty, 6.0, Trace('未知词', f"{tok.text}（类型待定）")))
            return out
        if lex.ctx_ref:
            mt = get_mt(lex.ctx_ref)
            ref_ty = self.instantiate_mt(mt, ctx, origin=tok.text)
            for e in reversed(ctx):
                snap = st.snapshot()
                if st.unify(ref_ty, e.ty):
                    out.append(mk_cand(Var(e.name), st.zonk(e.ty), 2.0,
                                       Trace('语境指代', f"{tok.text} → {e.name}")))
                st.restore(snap)
            if not out:
                self.issue('ctx_missing', tok.text, show(ref_ty),
                           '语境中没有可指代的项，意义不成立')
            return out
        for name in lex.meanings:
            mt = get_mt(name)
            ty = self.instantiate_mt(mt, ctx, origin=tok.text)
            m = st.fresh_meta(ty, ctx_names(ctx), origin=tok.text, tags=lex.tags)
            out.append(mk_cand(m, ty, 1.0 + 0.5 * len(lex.meanings),
                               Trace('词', f"{tok.text} : {show(ty)}"), mt.reverse))
        return out

    # ------------------------------------------------------------ 组合
    def combine(self, c1: Cand, c2: Cand) -> List[Cand]:
        """两条组合规则：顺序应用 f a 与逆序应用 a f（中文语序）。

        每个候选在产生时立即快照，避免批量计算污染状态。
        参数填充顺序约束：中心语的参数默认按表面顺序填充；系词（是/为）相反。
        """
        out: List[Cand] = []
        for head, arg, rule, base in ((c1, c2, '顺序应用', 1.0),
                                      (c2, c1, '逆序应用', 1.4)):
            snap = self.st.snapshot()
            ctx = ctx_merge(c1.ctx, c2.ctx, self.st)
            if ctx is None:
                self.st.restore(snap)
                continue
            r = self.apply(head.term, head.ty, arg.term, arg.ty, ctx)
            if r is None:
                self.st.restore(snap)
                continue
            t, ty = r
            pen = 0.0
            if isinstance(head.term, Meta) and 'pos:noun' in self.st.meta_tags.get(
                    head.term.id, frozenset()):
                pen += 1.5                    # 名词作中心语带论元：降权
            # 参数填充顺序：与表面顺序矛盾则重罚
            if head.args:
                if head.reverse:
                    if arg.hi > min(h for _, h in head.args):
                        pen += 2.0
                else:
                    if arg.lo < max(l for l, _ in head.args):
                        pen += 2.0
            new_args = head.args + ((arg.lo, arg.hi),)
            tr = Trace(rule, f"{show(head.term)} · {show(arg.term)}",
                       [c1.trace, c2.trace])
            c = Cand(ctx, t, ty, c1.cost + c2.cost + base + pen, tr, None, None,
                     min(c1.lo, c2.lo), max(c1.hi, c2.hi), new_args, head.reverse)
            c.snap = self.st.snapshot()
            out.append(c)
            self.st.restore(snap)
        return out

    # ------------------------------------------------------------ 绑定槽位
    def parse_binder(self, tokens, a: int, b: int, ctx: Ctx, depth: int) -> List[Binder]:
        """量词槽位：把描述解析成“类型”或“谓词”，并决定绑定变量名。"""
        st = self.st
        out: List[Binder] = []
        name = None
        desc_a, desc_b = a, b
        if b > a and tokens[b - 1].kind == 'ident':
            name = tokens[b - 1].text
            desc_b = b - 1
        if name is None:
            name = fresh_name('x')
        allowed = ctx_names(ctx)
        if desc_b <= desc_a:
            alpha = st.fresh_meta(TYPE, allowed, origin=f'<{name}的类型>')
            bd = Binder(name, alpha)
            bd.snap = st.snapshot()
            out.append(bd)
            self.issue('unset', name, f'?{alpha.id}',
                       '绑定变量没有类型描述，类型待额外设定')
            return out
        # (1) 描述是一个类型
        for c in self.parse(tokens, desc_a, desc_b, ctx, TYPE, depth + 1):
            st.restore(c.snap)
            bd = Binder(name, st.zonk(c.term))
            bd.snap = st.snapshot()
            out.append(bd)
        if out:
            return out
        # (2) 描述是一个谓词 α → Prop：绑定变量 + 假设
        base = st.snapshot()
        alpha = st.fresh_meta(TYPE, allowed, origin=f'<{name}的类型>')
        for c in self.parse(tokens, desc_a, desc_b, ctx, arrow(alpha, PROP), depth + 1):
            st.restore(c.snap)
            hn = fresh_name('h')
            hty = st.zonk(App(st.zonk(c.term), Var(name)))
            bd = Binder(name, st.zonk(alpha), hn, hty)
            bd.snap = st.snapshot()
            out.append(bd)
            st.restore(base)
        return out

    # ------------------------------------------------------------ 公式
    def fill_formula(self, f: Formula, slots, markers, tokens, ctx: Ctx,
                     expected: Optional[Term], depth: int) -> List[Cand]:
        st = self.st
        results: List[Cand] = []

        def rec(idx: int, cur_ctx: Ctx, filled: List[Cand], binder: Optional[Binder],
                added: frozenset, acc_trace: List[Trace], cost: float) -> Iterator[Cand]:
            if idx == len(slots):
                yield from self._finish(f, filled, binder, ctx, cur_ctx, added,
                                        expected, acc_trace, cost)
                return
            sname, a, b = slots[idx]
            part = next(p for p in f.parts if isinstance(p, Slot) and p.name == sname)
            if part.binder:
                for bd in self.parse_binder(tokens, a, b, cur_ctx, depth):
                    st.restore(bd.snap)
                    nctx = ctx_add(cur_ctx, bd.name, bd.alpha, 'var')
                    new_added = added | {bd.name}
                    if bd.hyp_name:
                        nctx = ctx_add(nctx, bd.hyp_name, bd.hyp_ty, 'hyp')
                        new_added = new_added | {bd.hyp_name}
                    tr = Trace('绑定槽位', f"{sname} → {bd.name} : {show(bd.alpha)}"
                               + (f" + 假设 {bd.hyp_name}" if bd.hyp_name else ''))
                    yield from rec(idx + 1, nctx, filled, bd, new_added,
                                   acc_trace + [tr], cost + 2)
                return
            exp = None
            if part.mtype:
                mt = get_mt(part.mtype)
                exp = self.instantiate_mt(mt, cur_ctx, origin=f'<{f.name}:{sname}>')
            for c in self.parse(tokens, a, b, cur_ctx, exp, depth + 1):
                st.restore(c.snap)
                yield from rec(idx + 1, cur_ctx, filled + [c], binder, added,
                               acc_trace + [c.trace], cost + c.cost)

        lo = slots[0][1] if slots else 0
        hi = slots[-1][2] if slots else 0
        for c in rec(0, ctx, [], None, frozenset(), [], float(f.cost)):
            c.lo, c.hi, c.args = lo, hi, ()
            results.append(c)
        return results

    def _finish(self, f: Formula, filled: List[Cand], binder: Optional[Binder],
                base_ctx: Ctx, cur_ctx: Ctx, added: frozenset,
                expected: Optional[Term], traces: List[Trace], cost: float
                ) -> Iterator[Cand]:
        st = self.st
        snap = st.snapshot()
        # 输出语境 = 公式入口语境 + 槽位自带语境（去掉本公式自己绑定的变量）
        out_ctx = base_ctx
        for c in filled:
            extra = tuple(e for e in c.ctx if e.name not in added
                          and all(e.name != x.name for x in out_ctx))
            if extra:
                merged = ctx_merge(out_ctx, extra, st)
                if merged is not None:
                    out_ctx = merged
        if f.kind == 'quant' and binder is not None:
            body = filled[-1]
            bterm, bty = body.term, body.ty
            if binder.hyp_name:
                if f.conn == 'ex':
                    # 存在量词：假设变成合取项  ∃ x, P x ∧ Q
                    h, hty = self.mk('and', base_ctx)
                    r = self.apply(h, hty, binder.hyp_ty, PROP, cur_ctx)
                    if r is None:
                        st.restore(snap)
                        return
                    r2 = self.apply(r[0], r[1], bterm, bty, cur_ctx)
                    if r2 is None:
                        st.restore(snap)
                        return
                    bterm, bty = r2
                else:
                    # 全称量词：假设变成蕴含前件  ∀ x, P x → Q
                    bterm = Pi(binder.hyp_name, binder.hyp_ty, bterm)
                    bty = PROP
            inner = Lam(binder.name, binder.alpha, bterm)
            inner_ty = st.infer(cur_ctx, inner)
            if inner_ty is None:
                st.restore(snap)
                return
            conn, conn_ty = self.mk(f.conn, base_ctx)
            r = self.apply(conn, conn_ty, inner, inner_ty, cur_ctx)
            if r is not None:
                t, ty = r
                c = Cand(out_ctx, t, ty, cost + 2,
                         Trace('语法公式', f"{f.name}（{f.note}）", traces))
                if self.accept(c, expected):
                    c.snap = st.snapshot()
                    yield c
            st.restore(snap)
            return
        if f.conn is None:
            if not filled:
                st.restore(snap)
                return
            t, ty = filled[-1].term, filled[-1].ty
        else:
            slots = [(c.term, c.ty) for c in filled]
            r = build_conn(f, slots, lambda n: self.mk(n, base_ctx),
                           lambda h, ht, a, at: self.apply(h, ht, a, at, cur_ctx))
            if r is None:
                st.restore(snap)
                return
            t, ty = r
        c = Cand(out_ctx, t, ty, cost + 2,
                 Trace('语法公式', f"{f.name}（{f.note}）", traces))
        if f.kind == 'task':
            c.task = TaskInfo(f.verb, t, ty)
        elif f.kind == 'cond' and filled:
            c.task = TaskInfo('cond', filled[-1].term, filled[-1].ty)
            c.ctx = ctx_add(out_ctx, fresh_name('h'), filled[0].term, 'hyp')
        if self.accept(c, expected):
            c.snap = st.snapshot()
            yield c
        st.restore(snap)

    # ------------------------------------------------------------ 主搜索
    def parse(self, tokens, i: int, j: int, ctx: Ctx,
              expected: Optional[Term] = None, depth: int = 0) -> List[Cand]:
        if not self._tick():
            return []
        st = self.st
        base = st.snapshot()
        out: List[Cand] = []

        # (1) 单词
        if j - i == 1:
            for c in self.word_cands(tokens[i], ctx, i, j):
                st.restore(c.snap)
                if self.accept(c, expected):
                    c.snap = st.snapshot()
                    out.append(c)
                st.restore(base)
            st.restore(base)
            return self._trim(out)

        # (2) 语法公式
        for f in FORMULAS:
            for slots, markers in segment(f.parts, tokens, i, j):
                self.stack.push(f.name)
                for c in self.fill_formula(f, slots, markers, tokens, ctx, expected, depth):
                    out.append(c)
                    st.restore(base)
                self.stack.pop()
            if len(out) > self.max_cands * 4:
                break

        # (3) 二元组合
        for k in range(i + 1, j):
            for c1 in self.parse(tokens, i, k, ctx, None, depth + 1):
                st.restore(c1.snap)
                for c2 in self.parse(tokens, k, j, c1.ctx, None, depth + 1):
                    st.restore(c2.snap)
                    for c in self.combine(c1, c2):
                        st.restore(c.snap)
                        if self.accept(c, expected):
                            c.snap = st.snapshot()
                            out.append(c)
                        st.restore(c1.snap)
                st.restore(base)
        st.restore(base)
        return self._trim(out)

    def _trim(self, cands: List[Cand]) -> List[Cand]:
        cands.sort(key=lambda c: c.cost)
        seen = set()
        uniq = []
        for c in cands:
            key = (show(c.term), show(c.ty), show_ctx(c.ctx))
            if key in seen:
                continue
            seen.add(key)
            uniq.append(c)
        return uniq[:self.max_cands]
