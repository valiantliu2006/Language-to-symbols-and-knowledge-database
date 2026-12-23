# -*- coding: utf-8 -*-
"""
zhkb.reverse —— 逆向生成：Lean → 中文

层级来自数学标签（语境），写法由 (rel, 层级对) 决定。
这是验证层级格的最佳切入点：连接词与定义一一对应，歧义只集中在
「是」的写法选择上，而它正好由层级决定。
"""
import re
from dataclasses import dataclass
from leantag import (Const, Lit, App, Lam, Pi, BinOp, UnOp, MathTag, MathTags,
                     TAGS, parse)

HOLE = '\x00'          # λ 的缺口标记，生成后剥掉

# ============================================================ 写法表
# (rel, 层级对) → 中文写法列表
WRITING = {
    ('pred', ('instance', 'concept')): ['是', '是…的'],
    ('eq', ('instance', 'instance')): ['是', '等于'],
    ('equiv', ('concept', 'concept')): ['是', '等同于'],
    ('elem', ('instance', 'concept')): ['属于'],
    ('subclass', ('instance', 'concept')): ['是…的一种', '是…的子类'],
}

# 写法 → rel 反查表。值是「可匹配的正则」，因为写法里带占位
WRITING_BACK = [
    (r'是.+的一种', {'subclass'}),
    (r'是.+的子类', {'subclass'}),
    (r'是.+的$', {'pred'}),
    (r'等同于', {'equiv'}),
    (r'定义为', {'define'}),
    (r'称为', {'define'}),
    (r'属于', {'elem'}),
    (r'等于', {'eq'}),
    (r'是', {'pred', 'eq', 'equiv'}),
]

BINOP_ZH = {
    '∧': '且', '∨': '或', '→': '如果{0}那么{1}', '↔': '{0}当且仅当{1}',
    '=': '等于', '≠': '不等于', '≤': '小于等于', '≥': '大于等于',
    '<': '小于', '>': '大于', '∣': '整除',
    '+': '加', '-': '减', '*': '乘', '/': '除以',
}

BINOP_ZH_ALT = {
    '∧': '而且', '∨': '或者', '→': '若{0}则{1}', '↔': '{0}等价于{1}',
    '=': '是', '≠': '不是', '≤': '不大于', '≥': '不小于',
    '<': '小于', '>': '大于', '∣': '整除',
    '+': '加', '-': '减', '*': '乘', '/': '除以',
}

# 性质名用作拼接时去掉「是」前缀
def strip_shi(zh: str) -> str:
    return zh[1:] if zh.startswith('是') and len(zh) > 1 else zh


class Reverse:
    def __init__(self, tags: MathTags = None, style: int = 0):
        self.tags = tags or TAGS
        self.style = style

    # ---------- 叶子 ----------
    def leaf(self, node, ctx):
        if isinstance(node, Lit):
            return node.value
        if isinstance(node, Const):
            nm = node.name
            if nm.startswith('.'):
                return nm[1:]
            if nm in ctx.get('holes', ()):
                return HOLE
            if nm in ctx.get('bound', ()):
                return nm
            t = self.tags.get(nm)
            return t.zh if t else nm
        return self.walk(node, ctx)

    def is_prop(self, node) -> bool:
        """性质 = 谓词或 λ（作修饰语时层级透明）"""
        if isinstance(node, Const):
            t = self.tags.get(node.name)
            return bool(t and t.cat in ('prop', 'pred'))
        if isinstance(node, Lam):
            return True
        if isinstance(node, App):
            return self.is_prop(node.fn)
        return False

    def tagof(self, node):
        if isinstance(node, Const):
            return self.tags.get(node.name)
        if isinstance(node, App) and isinstance(node.fn, Const):
            return self.tags.get(node.fn.name)
        return None

    # ---------- 主遍历 ----------
    def walk(self, node, ctx=None):
        ctx = ctx or {}
        if isinstance(node, (Lit, Const)):
            return self.leaf(node, ctx)

        if isinstance(node, App):
            fn = node.fn
            if isinstance(fn, Const) and fn.name in ('Shi.shi', 'shi'):
                return self.gen_shi(node.args, ctx)
            if isinstance(fn, Const) and fn.name in ('De.de', 'de'):
                return self.gen_de(node.args, ctx)
            # 谓词应用到绑定变量 → 「n是P」
            t = self.tagof(node)
            if (t and t.cat in ('pred', 'prop') and len(node.args) == 1
                    and isinstance(node.args[0], Const)
                    and node.args[0].name in ctx.get('bound', ())):
                v = node.args[0].name
                return f'{v}是{strip_shi(self.leaf(node.fn, ctx))}'
            parts = [self.walk(fn, ctx)] + [self.walk(a, ctx) for a in node.args]
            return ' '.join(parts)

        if isinstance(node, Lam):
            holes = set(ctx.get('holes', ())) | {node.var}
            body = self.walk(node.body, {**ctx, 'holes': holes})
            return self.clean(body) + '的'

        if isinstance(node, Pi):
            v = node.var
            bound = set(ctx.get('bound', ())) | {v}
            body = self.walk(node.body, {**ctx, 'bound': bound})
            q = '任意' if node.quant == '∀' else '存在'
            ty = node.ty.strip()
            if ty[:1] in ('<', '≤', '>', '≥'):        # 有界量词
                op, bz = ty[0], ty[1:].strip()
                wz = {'<': '小于', '≤': '不大于', '>': '大于', '≥': '不小于'}[op]
                return f'{q}{wz}{bz}的{v}，{body}'
            return f'{q}{self.zh_type(ty)}{v}，{body}'

        if isinstance(node, UnOp):
            inner = node.arg
            # ¬ (a ∣ b) → 「a不整除b」
            if isinstance(inner, BinOp) and inner.op in ('∣', '=', '<', '>', '≤', '≥'):
                tbl = BINOP_ZH if self.style == 0 else BINOP_ZH_ALT
                pat = tbl.get(inner.op, inner.op)
                l = self.walk(inner.l, ctx)
                r = self.walk(inner.r, ctx)
                neg = {'∣': '不整除', '=': '不等于', '<': '不小于',
                       '>': '不大于', '≤': '大于', '≥': '小于'}
                return f'{l}{neg.get(inner.op, "不" + pat)}{r}'
            return f'不{self.walk(inner, ctx)}'

        if isinstance(node, BinOp):
            tbl = BINOP_ZH if self.style == 0 else BINOP_ZH_ALT
            pat = tbl.get(node.op, node.op)
            l = self.walk(node.l, ctx)
            r = self.walk(node.r, ctx)
            # 性质作连接词的操作数时去掉「是」前缀（「线性且是内积的…」→「线性且内积的…」）
            if self.is_prop(node.l):
                l = strip_shi(l)
            if self.is_prop(node.r):
                r = strip_shi(r)
            if '{0}' in pat:
                return pat.format(l, r)
            return f'{l}{pat}{r}'

        return str(node)

    @staticmethod
    def clean(s: str) -> str:
        """剥掉缺口标记，并清理它留下的悬空连接字"""
        s = s.replace(HOLE, '')
        for a, b in (('的的', '的'), ('且且', '且'), ('  ', ' ')):
            s = s.replace(a, b)
        return s.strip()

    def zh_type(self, ty: str) -> str:
        m = {'Nat': '自然数', 'Nat → Nat': '函数', 'Nat → Prop': '性质',
             'Type': '类型', 'Prop': '命题'}
        return m.get(ty.strip(), ty)

    # ---------- 「是」 ----------
    def gen_shi(self, args, ctx):
        if len(args) < 3:
            return ' '.join(self.walk(a, ctx) for a in args)
        relnode, A, B = args[0], args[1], args[2]
        rel = relnode.name[1:] if isinstance(relnode, Const) and \
            relnode.name.startswith('.') else str(relnode)
        ta, tb = self.tagof(A), self.tagof(B)
        if ta and tb:
            la, lb, rk = self.tags.levels(ta, tb)
        else:
            la = lb = 'concept'
        key = (rel, (la, lb))
        ws = WRITING.get(key) or WRITING.get((rel, ('instance', 'concept'))) or ['是']
        w = ws[self.style % len(ws)]
        a = self.walk(A, ctx)
        b = self.walk(B, ctx)
        if w == '是…的':
            return f'{a}是{b}的'
        if w == '是…的一种':
            return f'{a}是{b}的一种'
        if w == '是…的子类':
            return f'{a}是{b}的子类'
        return f'{a}{w}{b}'

    # ---------- 「的」 ----------
    def gen_de(self, args, ctx):
        if len(args) < 2:
            return ' '.join(self.walk(a, ctx) for a in args)
        A, B = args[0], args[1]
        a = self.walk(A, ctx)
        b = self.walk(B, ctx)
        ta = self.tagof(A)
        # #3 实例 + 性质 → 「X 的 P 性」
        if ta and ta.cat == 'term' and self.is_prop(B):
            return f'{a}的{strip_shi(b)}性'
        # #1 / #5 性质作修饰语 → 去掉「是」前缀
        if self.is_prop(A):
            return f'{strip_shi(a)}的{b}'
        return f'{a}的{b}'

    # ---------- 对外 ----------
    def gen(self, src: str) -> str:
        return self.clean(self.walk(parse(src)))

    def gen_all(self, src: str):
        return [Reverse(self.tags, s).gen(src) for s in (0, 1)]


def detect_writing(zh: str) -> str:
    """从中文反查写法（正则模式）"""
    for pat, _ in WRITING_BACK:
        if re.search(pat, zh):
            return pat
    return ''


def check_consistency(src: str, zh: str) -> tuple:
    """层级一致性校验：从生成的写法反查 rel，应与 Lean 侧一致。
    返回 (是否一致, 说明)"""
    p = parse(src)
    if not (isinstance(p, App) and isinstance(p.fn, Const)
            and p.fn.name in ('Shi.shi', 'shi') and len(p.args) >= 3):
        return True, '非「是」结构，跳过'
    rn = p.args[0]
    rel = rn.name[1:] if isinstance(rn, Const) and rn.name.startswith('.') \
        else str(rn)
    for pat, rels in WRITING_BACK:
        if re.search(pat, zh):
            if rel in rels:
                return True, f'写法 /{pat}/ → {sorted(rels)}，含 {rel} ✓'
            return False, f'写法 /{pat}/ → {sorted(rels)}，不含 {rel} ✗'
    return False, f'写法无法反查到 {rel}'
