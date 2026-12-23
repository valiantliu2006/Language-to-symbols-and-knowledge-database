# Lean 已有实现：连接词 + 两个 KB 项 → 共同产生语义

> **编号**：05 ｜ **类型**：机制调研 + Lean 实测 ｜ **阶段**：架构转折：instance 关系优先于层级
> **状态**：机制实测有效；§四.1 关于 outParam 的结论已被后续实测更正
> **一句话摘要**：实测 typeclass + outParam、getInstances 与 getInstancePriority? 等 Lean 现成机制，论证 instance 声明即关系边、类型签名即「类型公式」，层级格降级为派生视图。
> **相关代码 / 脚本**：`probe_cand2.lean`、`probe_lean_mech2.lean`（见 [09 代码与实验资产索引](09-代码与实验资产索引.md)）
> **阅读导航**：返回 [项目总览与索引](../README.md) ｜ 前一篇：[04 性质与连接词分析](04-性质与连接词分析.md) ｜ 后一篇：[06 zhkb引擎说明](06-zhkb引擎说明.md)

> **重要更正提示**：本篇 §四.1 与文末「坑」中「outParam 未定时 `getInstances` 返回 0 候选」的结论，后来被发现源于少传参数构造了非法类型，正确实测结果见 [07 缺口确认与逆向生成](07-缺口确认与逆向生成.md)。为保留原始论证，正文未删改。

---

## 本文目录

- [零、结论：你的模型 ↔ Lean 机制的逐条对应](#零结论你的模型--lean-机制的逐条对应)
- [一、实测证据（Lean 4.37.1 实际运行）](#一实测证据lean-4371-实际运行)
  - [1. 异质连接词：结果类型由两个操作数**共同**决定](#1-异质连接词结果类型由两个操作数共同决定)
  - [2. 候选枚举 + 评分：两个 API 组合即可](#2-候选枚举--评分两个-api-组合即可)
  - [3. 相对类型：预期类型驱动 coercion](#3-相对类型预期类型驱动-coercion)
  - [4. subclass_of 与「A 是 B」](#4-subclass_of-与a-是-b)
- [二、「类型公式字符串」= instance 声明的类型签名](#二类型公式字符串-instance-声明的类型签名)
- [三、关键缺口：Lean 同优先级多候选时**静默选一个，不报歧义**](#三关键缺口lean-同优先级多候选时静默选一个不报歧义)
- [四、三个技术约束（实测踩到）](#四三个技术约束实测踩到)
  - [1. `getInstances` 需要**具体**类型，outParam 未定时报 0 候选](#1-getinstances-需要具体类型outparam-未定时报-0-候选)
  - [2. 优先级是声明时固定的整数，不是「相似度」](#2-优先级是声明时固定的整数不是相似度)
  - [3. 类型键控可能不够：element_of 与 subclass_of 类型相同](#3-类型键控可能不够element_of-与-subclass_of-类型相同)
- [五、层级格降级为派生视图](#五层级格降级为派生视图)
- [六、新架构（替换上一版提案）](#六新架构替换上一版提案)
- [七、下一步（建议顺序）](#七下一步建议顺序)
- [附：实测脚本与原始输出](#附实测脚本与原始输出)

---

> 配套实测：`probe_cand2.lean`（Lean 4.37.1 实际运行，输出见第一节）
> 结论先行：**你描述的模型在 Lean 里基本已经实现了。** 我之前提的「层级格」应该降级为派生视图，
> 不该当中介抽象 —— 关系（instance 声明）是主要的，层级是派生的。

---

## 零、结论：你的模型 ↔ Lean 机制的逐条对应

| 你的表述 | Lean 的现成机制 | 实测 |
|---|---|---|
| **连接词和前后概念共同产生语义** | `class C (α β : Type) (γ : outParam Type)` —— 结果类型 γ 由 α、β 共同决定 | ✓ 同一 `join`，操作数不同 → 结果类型不同 |
| **不完全是填公式** | instance 解析是**搜索**，不是查表；实例子句带前提、可嵌套 | ✓ |
| **找到对应知识库** | `Lean.Meta.SynthInstance.getInstances (type : Expr) : MetaM (Array Instance)` —— 返回所有可合一的实例 | ✓ 返回 3 个候选 |
| **产生确定性候选** | 同上；实例索引是 DiscrTree，按头部形状检索 | ✓ 候选集确定、可枚举、可复现 |
| **根据相似度评分** | `Lean.Meta.getInstancePriority? (declName : Name) : CoreM (Option Nat)` + `Instance.synthOrder` | ✓ prio=2000 压过 prio=1000 |
| **实例和对象的相对性关系存在知识库里** | `instance` 声明就是关系边；`class B extends A` 就是 subclass_of | ✓ |
| **相对类型来产生意义** | 预期类型驱动 coercion 插入与 instance 搜索 | ✓ `wantInt : Int := (3:Nat)` 自动插 Coe |
| **「A 是 B」** | `Coe α β` / `CoeTC` / `CoeHTCT` | ✓ |
| **类型公式字符串产生语义** | **instance 声明的类型签名本身就是「类型公式」**；语义由 (连接词, 两个项的类型) 共同选出 | ✓ 见第三节 |

**一句话**：你说的「找到对应知识库，找到两个项，用连接词构建项」，
在 Lean 里就是 **`getInstances` 找候选 → `getInstancePriority?` 评分 → 选中的 instance 构建项**。

---

## 一、实测证据（Lean 4.37.1 实际运行）

### 1. 异质连接词：结果类型由两个操作数**共同**决定

```lean
class HJoin (α β : Type) (γ : outParam Type) where join : α → β → γ
instance : HJoin Nat Nat Nat       := ⟨fun a b => a + b⟩
instance : HJoin Nat Int Int       := ⟨fun a b => Int.ofNat a + b⟩
instance : HJoin String Nat String := ⟨fun a b => a ++ toString b⟩
```

实测输出：

```
HJoin.join : Nat → Nat → Nat
HJoin.join : Nat → Int → Int
HJoin.join : String → Nat → String
3              -- HJoin.join (1:Nat) (2:Int)
"n=7"          -- HJoin.join "n=" (7:Nat)
```

**同一个连接词 `join`，操作数类型不同 → 结果类型不同、语义不同。**
这就是「连接词和前后概念共同产生语义」的现成实现 —— 不是填公式，
`outParam` 让 γ 成为 (α, β) 的**函数**。

### 2. 候选枚举 + 评分：两个 API 组合即可

```lean
instance : Ambig Nat := ⟨1⟩                      -- prio 1000（默认）
instance : Ambig Nat := ⟨2⟩                      -- prio 1000
instance (priority := 2000) : Ambig Nat := ⟨3⟩   -- prio 2000

#eval Ambig.v (α := Nat)                          -- → 3
```

用 `getInstances` + `getInstancePriority?` 枚举：

```
Ambig Nat → 3 个候选
    instAmbigNat    prio=(some 1000)
    instAmbigNat_1  prio=(some 1000)
    instAmbigNat_2  prio=(some 2000)
```

**候选集确定、可枚举、带评分** —— 你要的「确定性候选 + 相似度评分」Lean 已经有了。
API 签名（源码确认）：

```lean
-- 「Return globals and locals instances that may unify with `type`」
def Lean.Meta.SynthInstance.getInstances (type : Expr) : MetaM (Array Instance)
def Lean.Meta.getInstancePriority? (declName : Name) : CoreM (Option Nat)

structure Instance where
  val        : Expr
  synthOrder : Array Nat     -- 子目标求解顺序（不是优先级）
  freshLevels : Bool
```

> 注意：`Instance.synthOrder` 是**子目标顺序**，不是优先级；优先级要用
> `getInstancePriority?` 从 `InstanceEntry.priority` 读。我一开始搞混了。

### 3. 相对类型：预期类型驱动 coercion

```lean
instance : Coe Nat Int := ⟨Int.ofNat⟩
def wantInt : Int := (3 : Nat)     -- ✓ 预期类型 Int → 自动插 Coe，#eval → 3
def wantStr : String := (7 : Nat)  -- ✗ type mismatch（无 Coe Nat String）
```

**类型是相对的**：同一个 `(3 : Nat)`，预期类型不同 → 一个成功一个失败。
这就是「一些句式依赖对关键词的求解、相对类型产生意义」。

### 4. subclass_of 与「A 是 B」

```lean
class Pt where x : Nat
class Pt3 extends Pt where z : Nat
#check @Pt3.toPt      -- @Pt3.toPt : [self : Pt3] → Pt   ✓ extends = subclass_of
```

---

## 二、「类型公式字符串」= instance 声明的类型签名

你说「我们需要的是类型公式字符串来产生语义」—— 在 Lean 里，
**每个 instance 声明的类型签名就是那条类型公式**，而语义由
`(连接词, 两个项的类型)` 三者共同选出。

把「是」写成一个 typeclass：

```lean
-- 「是」：连接词。γ 由 (α, β) 共同决定
class Shi (α β : Type) (γ : outParam Type) where
  shi : α → β → γ

-- 实例 = 知识库里的关系边，每条就是一条「类型公式」
instance : Shi Nat (Nat → Prop) Prop := ⟨fun a p => p a⟩
  -- 7 是 素数：α=Nat（实例），β=Nat→Prop（概念）→ 谓述

instance : Shi Nat Nat Prop := ⟨fun a b => a = b⟩
  -- 7 是 8：两侧都是实例 → 相等

instance : Shi (Nat → Prop) (Nat → Prop) Prop := ⟨fun p q => ∀ n, p n ↔ q n⟩
  -- …的数 是 素数：两侧都是概念 → 概念等同（断言，不是 :=）

instance : Shi Nat (Set Nat) Prop := ⟨fun a s => a ∈ s⟩
  -- 7 属于 素数集：element_of
```

**这套写法自动获得你想要的全部性质**：

- 「7是素数」与「7属于素数集」**同义**（同一个 γ、同一个构造），
  但**不会**变成 `7 := 素数` —— 因为 `:=` 根本不在这个 typeclass 的实例里。
- **层级（实例/概念）不需要预先判定** —— 它由 instance 的类型签名隐含。
  `Shi Nat (Nat→Prop)` 的实例天然是「实例 × 概念」；`Shi (Nat→Prop) (Nat→Prop)` 天然是「概念 × 概念」。
- **相对性天然成立** —— 「欧几里得空间」在
  `Shi Type Type`（对 R）与 `Shi Type Type`（对线性空间）下由**不同的 instance** 处理，
  不需要给词条打层级标签。
- **确定性候选** —— `getInstances (Shi α β ?γ)` 给出全部可合一实例。
- **评分** —— `getInstancePriority?` 给出每条的 prio。

**这比我上一版提案（层级格 + 读法表）更接近你说的「不完全是填公式」**：
层级格是**读法表**，instance 是**关系搜索**。前者查表，后者搜索。

---

## 三、关键缺口：Lean 同优先级多候选时**静默选一个，不报歧义**

这是必须自己补的部分。实测：

```lean
instance : Ambig Nat := ⟨1⟩     -- prio 1000
instance : Ambig Nat := ⟨2⟩     -- prio 1000
instance (priority := 2000) : Ambig Nat := ⟨3⟩

#eval Ambig.v (α := Nat)        -- → 3，无任何警告
#synth Ambig Nat                -- → instAmbigNat_1（另一轮实测）
```

两个 prio=1000 的候选**并列**，Lean 直接选了一个，**不报歧义**。
（对比：PaperFormalizer 那套「停下来问作者」的机制，Lean 没有。）

**我们要补的**：在 `getInstances` + `getInstancePriority?` 之上做自己的判定：

```
候选 = getInstances (Shi α β ?γ)
对每个候选读 prio
if 最高 prio 唯一  → 钉住（pin）
if 最高 prio 并列  → 阻塞（block）：列出并列候选 + 各自会生成的 Lean 项 + 所需信息
```

这正好落在你原来的「遇到无法处理的类型时停下交给 AI 赋值」上，
但现在触发条件**精确**了：**同优先级并列**，而不是「匹配不上」。

---

## 四、三个技术约束（实测踩到）

### 1. `getInstances` 需要**具体**类型，outParam 未定时报 0 候选

实测：`getInstances (HJoin Nat Nat ?γ)` → **0 个候选**；
`getInstances (HJoin Nat Nat Nat)` → 1 个候选。

→ 所以流程必须是：**先定 γ，再枚举**。而 γ 恰恰是我们要「共同产生」的东西。
这构成一个鸡生蛋问题，需要**双向精化**：用语境/预期类型先定 γ，
或者**枚举所有 γ 的可能**再筛选。这是我们要自己写的部分。

### 2. 优先级是声明时固定的整数，不是「相似度」

`prio : Nat` 在 `instance` 声明时写死。KB 距离、语境满足度、构式标记强度
这些**动态**信号进不去。

→ 建议：prio 只承担**静态**先验（领域权威性、声明新旧），
动态相似度在我们自己的层里算（候选集仍由 `getInstances` 确定，相似度只排序不新增）。

### 3. 类型键控可能不够：element_of 与 subclass_of 类型相同

```
7是素数              → (Nat, Set Nat)  element_of
欧几里得空间是线性空间  → (Type, Type)   subclass_of
```

后者如果也写成 `(Type, Type)`，两条 instance 的**类型签名相同**，
`getInstances` 会同时返回它们 —— 变成第三节的「同优先级并列」问题。

→ 解法：把关系类型**编码进 instance 的类型**（而不是靠 prio 区分）：

```lean
-- 显式带上关系类型，签名不同 → 不会并列
class Shi (α β : Type) (rel : RelKind) (γ : outParam Type) where shi : α → β → γ
instance : Shi Nat (Set Nat) .elementOf Prop := ⟨fun a s => a ∈ s⟩
instance : Shi Type Type .subclassOf Prop := ⟨fun A B => Subclass A B⟩
```

**原则：能用类型签名区分的，绝不用 prio 区分。** prio 只用于真正的同签名并列。

---

## 五、层级格降级为派生视图

上一版我把「概念/实例/指代/性质」当成中介抽象，现在应该改：

| | 上一版（层级格） | 这一版（instance 关系） |
|---|---|---|
| 层级从哪来 | 解析时按槽位查 KB 关系判定 | **由 instance 的类型签名隐含** |
| 关系在哪 | KB 关系表（`element_of` / `subclass_of`） | **`instance` 声明本身** |
| 读法怎么选 | 查读法表（层级对 × 关系类型 × 言语行为） | **instance 搜索** |
| 候选怎么来 | 自己枚举 | **`getInstances`** |
| 评分怎么来 | 自己设计 | **`getInstancePriority?`** + 我们的动态相似度 |
| 歧义怎么报 | 自己设计 | **自己设计**（Lean 不报） |

**层级格仍然有用，但只在两处**：

1. **诊断/解释**：把选中的 instance 翻译成「实例 × 概念 → 属于」这样的可读说明，给人看。
2. **逆向生成**：Lean → 中文时，需要知道层级才能在「是 / 属于 / 是…的一种 / 定义为」之间选写法。
   逆向可以从选中的 instance 签名**反推**层级，不需要单独维护层级表。

**「找概念不是浪费的时间」在这一版里更清楚了**：找概念 = 找 instance 声明，
而 instance 声明就是 KB 里的关系边，本来就要查。

---

## 六、新架构（替换上一版提案）

```
L0  Lean 内核
L1  KB 声明层        Lean 定义（项、类型、命题）+ instance 声明（关系边）
                    —— 相对性存在这里，不在词库里
L2  连接词层         每个连接词 = 一个 typeclass（α β → outParam γ）
                    「是」「的」「且」「如果…那么」各一个
L3  类型公式层       instance 声明的类型签名 = 类型公式字符串
                    语义由 (连接词, 两个项的类型) 共同选出
L4  候选枚举         Lean.Meta.SynthInstance.getInstances  ← 确定性候选
L5  评分             getInstancePriority?（静态）+ 我们的动态相似度（KB 距离/语境/构式）
                    —— 只排序，不新增候选
L6  歧义与阻塞       最高 prio 并列 → 阻塞，列出并列候选与各自生成的项
L7  言语行为层       定义 vs 断言：定义需要构式标记（称为/定义为），不进 typeclass
L8  双向精化         先定 outParam γ（用预期类型/语境），再枚举候选
L9  验证与忠实性     Lean 编译 + 回译 + rfl + 层级一致性
```

**与上一版的关键差异**：

- 删掉「层级判定」这一步 —— 层级由 instance 签名隐含
- 删掉「读法表」—— 换成 instance 搜索
- 候选枚举与静态评分**直接用 Lean 的 API**
- 保留：动态相似度、歧义阻塞、言语行为层、双向精化

---

## 七、下一步（建议顺序）

1. **写一个最小 typeclass 版「是」**，把 `eq / pred / 概念等同 / element_of / subclass_of`
   五种读法写成 instance，验证 `getInstances` 给出确定性候选集。
2. **验证 outParam 鸡生蛋问题**：`getInstances (Shi α β ?γ)` 报 0 候选，
   试两种解法（预期类型定 γ / 枚举 γ），选一个。
3. **实现歧义阻塞**：最高 prio 并列时列出候选 + 各自生成的 Lean 项。
4. **接逆向**：从选中的 instance 签名反推层级 → 选中文写法（是/属于/是…的一种/定义为）。
5. **动态相似度**：KB 距离 + 语境满足度 + 构式标记强度，只排序不新增。
6. 保留现有 Python 原型作为**对照基线**（24 句中 23 句通过 Lean 验证），不合并。

---

## 附：实测脚本与原始输出

`probe_cand2.lean` 完整输出：

```
3
Ambig Nat → 3 个候选
    instAmbigNat  prio=(some 1000)
    instAmbigNat_1  prio=(some 1000)
    instAmbigNat_2  prio=(some 2000)
HJoin Nat Nat Nat → 1 候选
    instHJoinNat  prio=(some 1000)
HJoin Nat Int Int → 1 候选
    instHJoinNatInt  prio=(some 1000)
HJoin String Nat String → 1 候选
    instHJoinStringNat  prio=(some 1000)
HJoin.join : Nat → Nat → Nat
HJoin.join : Nat → Int → Int
HJoin.join : String → Nat → String
3
"n=7"
```

`probe_lean_mech2.lean` 补充确认：

```
"high"                          -- prio 2000 压过 100
g (n : Nat) : Int               -- Coe Nat Int 生效
5
@Pt3.toPt : [self : Pt3] → Pt   -- class extends = subclass_of
```

**踩到的坑**（记下来）：
- Lean 4.37 不接受中文 `section` 名（`expected token`）—— 与中文标识符同一限制。
- 核心库**没有** `HAdd Nat Int Int`（要自己声明 instance 才能演示异质运算）。
- `Instance.synthOrder` 是子目标顺序，**不是**优先级；优先级读 `getInstancePriority?`。
- `getInstances` 对 outParam 未定的类型返回 **0 个候选**。
