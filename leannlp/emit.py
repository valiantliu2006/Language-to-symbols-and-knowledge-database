# -*- coding: utf-8 -*-
"""
emit.py —— 生成 Lean 4 源码

* 常量名必须 ASCII（Lean 4.37 不接受中文标识符），中文词 → ASCII 名由知识库给出。
* 有记号的声明（= ∧ ∨ → ¬ ∀ ∃ ∣ > < + *）按记号渲染，隐式参数交给 Lean 推断；
  若 Lean 报错，可退回 explicit=True 的全显式 @ 形式。
* 未解元变量渲染为占位常量名，并在文件头部生成对应的 axiom（额外设定）。
"""
from __future__ import annotations
from typing import Dict, List, Optional, Tuple

from .core import (PROP, TYPE, App, Const, Ctx, Lam, Meta, NatLit, Pi, Sort, Term, Var,
                   free_vars, show, subst)
from .kb import KB

APP_PREC = 1024
MAX_PREC = 1024


class Emitter:
    def __init__(self, kb: KB, st, explicit: bool = False) -> None:
        self.kb = kb
        self.st = st
        self.explicit = explicit
        self.unset: Dict[int, str] = {}          # 元变量 id → 占位常量名
        self.unset_types: Dict[str, Term] = {}

    # ------------------------------------------------------------ 工具
    def _head_args(self, t: Term) -> Tuple[Term, List[Term]]:
        args: List[Term] = []
        while isinstance(t, App):
            args.append(t.arg)
            t = t.fn
        args.reverse()
        return t, args

    def _decl(self, name: str):
        return self.kb.decls.get(name)

    def _wrap(self, s: str, own: int, need: int) -> str:
        return f"({s})" if own < need else s

    # ------------------------------------------------------------ 项
    def t(self, x: Term, need: int = 0) -> str:
        st = self.st
        x = st.zonk(x)
        if isinstance(x, Sort):
            return x.name
        if isinstance(x, Var):
            return x.name
        if isinstance(x, NatLit):
            return str(x.n)
        if isinstance(x, Const):
            return self._const(x.name)
        if isinstance(x, Meta):
            return self._meta(x)
        if isinstance(x, Lam):
            s = f"fun ({x.var} : {self.t(x.dom)}) => {self.t(x.body)}"
            return self._wrap(s, 0, need)
        if isinstance(x, Pi):
            if x.var is None or x.var not in free_vars(st.zonk(x.cod)):
                s = f"{self.t(x.dom, 26)} → {self.t(x.cod, 25)}"
                return self._wrap(s, 25, need)
            s = f"∀ ({x.var} : {self.t(x.dom)}), {self.t(x.cod)}"
            return self._wrap(s, 0, need)
        if isinstance(x, App):
            return self._app(x, need)
        return show(x)

    def _const(self, name: str) -> str:
        d = self._decl(name)
        if d is None:
            return name
        return f"@{d.lean}" if (self.explicit and d.implicit) else d.lean

    def _meta(self, m: Meta) -> str:
        if m.id not in self.unset:
            nm = f"zh_unset_{len(self.unset) + 1}"
            self.unset[m.id] = nm
            self.unset_types[nm] = self.st.zonk(self.st.meta_ty.get(m.id, TYPE))
        return self.unset[m.id]

    def _app(self, x: App, need: int) -> str:
        st = self.st
        head, args = self._head_args(x)
        d = self._decl(head.name) if isinstance(head, Const) else None
        if d is not None and d.notation is not None and not self.explicit:
            nt = d.notation
            vis = args[d.implicit:] if d.implicit else args
            if nt.kind == 'infix' and len(vis) >= 2:
                lhs = self.t(vis[0], nt.prec)
                rhs = self.t(vis[1], nt.prec + 1 if not nt.right else nt.prec)
                s = f"{lhs} {nt.sym} {rhs}"
                rest = vis[2:]
                if rest:
                    s = " ".join([s] + [self.t(a, APP_PREC) for a in rest])
                    return self._wrap(s, APP_PREC, need)
                return self._wrap(s, nt.prec, need)
            if nt.kind == 'prefix' and len(vis) >= 1:
                s = f"{nt.sym} {self.t(vis[0], nt.prec)}"
                rest = vis[1:]
                if rest:
                    s = " ".join([s] + [self.t(a, APP_PREC) for a in rest])
                    return self._wrap(s, APP_PREC, need)
                return self._wrap(s, nt.prec, need)
            if nt.kind == 'id' and len(vis) == 1:
                return self.t(vis[0], need)
            if nt.kind == 'ascribe' and len(vis) == 2:
                # 实例读法：(a : B)，由 Lean 做类型归属检查
                s = f"({self.t(vis[1])} : {self.t(vis[0])})"
                return self._wrap(s, APP_PREC, need)
            if nt.kind == 'pred_apply' and len(vis) == 2:
                s = f"{self.t(vis[0], APP_PREC + 1)} {self.t(vis[1], APP_PREC + 1)}"
                return self._wrap(s, APP_PREC, need)
            if nt.kind == 'binder' and len(args) >= 2:
                alpha = args[d.implicit] if d.implicit else args[0]
                pred = args[-1]
                pred = st.zonk(pred)
                if isinstance(pred, Lam):
                    s = (f"{nt.sym} ({pred.var} : {self.t(pred.dom)}), "
                         f"{self.t(pred.body)}")
                else:
                    xv = "x"
                    s = (f"{nt.sym} ({xv} : {self.t(alpha)}), "
                         f"{self.t(App(pred, Var(xv)))}")
                return self._wrap(s, 0, need)
        # 普通应用（声明带隐式参数时必须用 @ 全显式）
        head_s = self.t(head, APP_PREC)
        if d is not None and d.implicit and not head_s.startswith('@'):
            head_s = f"@{d.lean}"
        parts = [head_s] + [self.t(a, APP_PREC + 1) for a in args]
        s = " ".join(parts)
        return self._wrap(s, APP_PREC, need)

    # ------------------------------------------------------------ 声明
    def binders(self, ctx: Ctx) -> str:
        out = []
        for e in ctx:
            out.append(f"({e.name} : {self.t(e.ty)})")
        return " ".join(out)

    def axiom_block(self) -> str:
        if not self.unset:
            return ""
        lines = ["-- 额外设定：以下常量在知识库中找不到匹配，需要人工确认类型"]
        for nm, ty in self.unset_types.items():
            lines.append(f"axiom {nm} : {self.t(ty)}")
        return "\n".join(lines) + "\n"
