namespace ZHKb

-- ============================================================
-- 中文知识库 · Lean 侧
--   概念 = 谓词 / 子类型（未命名，可相对）
--   实例 = 项（命名实例 = 绝对实例）
--   性质 = fun (x : T) => P x（缺主语的谓词）
--   连接词 = typeclass + outParam（类型公式字符串）
--   读法集合 = instance 集合（不为 (概念,实例) 声明 instance = 尽头规则）
-- ============================================================

-- ============ 1. 概念：未命名，可相对 ============
def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ k < n, 2 ≤ k → ¬ (k ∣ n)
def Even  (n : Nat) : Prop := ∃ k ≤ n, n = k + k
def Odd   (n : Nat) : Prop := ∃ k ≤ n, n = 2 * k + 1
def Linear    (f : Nat → Nat) : Prop := ∃ a b, ∀ x, f x = a * x + b
def Quadratic (f : Nat → Nat) : Prop := ∃ a b c, a ≠ 0 ∧ ∀ x, f x = a * x * x + b * x + c
def Conservative (f : Nat → Nat) : Prop := ∀ x y, f x = f y

-- ============ 2. 命名实例：绝对实例（不能充当概念侧）============
def fnA : Nat → Nat := fun x => x * x
def fnB : Nat → Nat := fun x => x + 1
def n7 : Nat := 7
def n8 : Nat := 8

-- ============ 3. 性质 = 缺主语的谓词 ============
-- 缺口类型 T 由后面概念/实例的 KB 标签对齐，不由词自带
def pGt2      : Nat → Prop := fun x => x > 2
def pDvd6     : Nat → Prop := fun x => x ∣ 6
def pIsPrime  : Nat → Prop := Prime
def pLinear   : (Nat → Nat) → Prop := Linear
def pInnerBilinear : (Nat → Nat) → Prop := fun f => Linear f ∧ Quadratic f

-- ============ 4. 连接词 typeclass（类型公式字符串）============
inductive RelKind where
  | pred      -- 谓述：a 满足谓词 P
  | eq        -- 相等：a = b
  | equiv     -- 概念等同：∀ x, P x ↔ Q x
  | elem      -- 属于：a ∈ s
  | subclass  -- 子类：A ⊂ B（产生 instance 声明，不产生命题）
  deriving DecidableEq, Repr

/-- 「是」：γ 由 (α, β, rel) 共同决定 —— 连接词与前后概念共同产生语义 -/
class Shi (α β : Type) (rel : RelKind) (γ : outParam Type) where
  shi : α → β → γ

-- (实例, 概念) → 谓述
instance : Shi Nat (Nat → Prop) .pred Prop := ⟨fun a p => p a⟩
-- (实例, 实例) → 相等
instance : Shi Nat Nat .eq Prop := ⟨fun a b => a = b⟩
instance : Shi (Nat → Nat) (Nat → Nat) .eq Prop := ⟨fun a b => a = b⟩
-- (概念, 概念) → 概念等同（断言，不是 :=）
instance : Shi (Nat → Prop) (Nat → Prop) .equiv Prop := ⟨fun p q => ∀ n, p n ↔ q n⟩
-- (实例, 集合) → 属于（核心库无 Set，用 List）
instance : Shi Nat (List Nat) .elem Prop := ⟨fun a s => a ∈ s⟩

-- 尽头规则：刻意不为 (概念, 实例) 声明 instance
--   「二次函数是函数A」→ 无 instance 可用 → 异常（要么错，要么是等价性描述）
--   「函数B是函数A」→ 两侧命名实例 → 只能落到 .eq

/-- 「的」：装配。γ 由 (α, β) 共同决定 -/
class De (α β : Type) (γ : outParam Type) where
  de : α → β → γ

-- #1 性质 + 概念 → 限制（结果 = 谓词，层级 = head 的层级）
instance : De (Nat → Prop) (Nat → Prop) (Nat → Prop) :=
  ⟨fun P Q => fun x => Q x ∧ P x⟩
-- #3 实例 + 性质 → 「X 的性质」（结果 = 命题，层级 = 修饰语的层级）
instance : De Nat (Nat → Prop) Prop := ⟨fun a P => P a⟩
-- #2 名词 + 函数型名词 → 应用（结果层级 = meet）
instance : De Nat (Nat → Nat) Nat := ⟨fun a f => f a⟩

-- #4 名物化（性质 + 的，无 head）：性质本身已是概念，无需 instance
-- #5 性质 + 性质：与 #1 同型，已覆盖

-- ============ 5. 言语行为：定义（不由层级产生）============
-- 定义由构式标记（称为/定义为/叫做）触发，不进 typeclass
def PrimeDef : Prop := ∀ n, Prime n ↔ (2 ≤ n ∧ ∀ k < n, 2 ≤ k → ¬ (k ∣ n))

-- ============ 6. 验证样例（rel 由引擎显式给出，便于审计）============
-- 「7是素数」→ 谓述
example : Prop := Shi.shi .pred n7 Prime
-- 「7是8」→ 相等
example : Prop := Shi.shi .eq n7 n8
-- 「函数B是函数A」→ 相等（两侧命名实例）
example : Prop := Shi.shi .eq fnB fnA
-- 「…的数是素数」→ 概念等同
example : Prop := Shi.shi .equiv (fun n => 2 ≤ n ∧ ∀ k < n, 2 ≤ k → ¬ (k ∣ n)) Prime
-- 「大于2的素数」→ 限制
example : Nat → Prop := De.de pGt2 Prime
-- 「7的素数性」→ 实例 + 性质 → 命题
example : Prop := De.de n7 Prime
-- 「大于2的7」→ 性质修饰实例，产生证明义务
example : {x : Nat // x = n7 ∧ x > 2} := ⟨n7, by decide⟩

-- 「二次函数是函数A」无 instance —— 取消注释会报 synthInstanceFailed：
-- example : Prop := Shi.shi Quadratic fnA

end ZHKb
