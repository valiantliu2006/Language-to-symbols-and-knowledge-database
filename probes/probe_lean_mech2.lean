-- probe_lean_mech2.lean
-- 探测 Lean 4.37 是否已具备「连接词 + 两个 KB 项 → 共同产生语义」的机制

-- ============ 1) 异质连接词：结果类型由两个操作数「共同」决定 ============
class HJoin (α β : Type) (γ : outParam Type) where
  join : α → β → γ

instance : HJoin Nat Nat Nat := ⟨fun a b => a + b⟩
instance : HJoin Nat Int Int := ⟨fun a b => Int.ofNat a + b⟩
instance : HJoin String Nat String := ⟨fun a b => a ++ toString b⟩

-- 同一个「连接词」join，操作数不同 → 结果类型不同
#check (HJoin.join : Nat → Nat → Nat)
#check (HJoin.join : Nat → Int → Int)
#check (HJoin.join : String → Nat → String)
#eval HJoin.join (1 : Nat) (2 : Nat)
#eval HJoin.join (1 : Nat) (2 : Int)
#eval HJoin.join "n=" (7 : Nat)

-- ============ 2) instance 优先级 = 确定性候选 + 评分排序 ============
class Tag (α : Type) where tag : String
instance (priority := 2000) : Tag Nat := ⟨"high"⟩
instance (priority := 100)  : Tag Nat := ⟨"low"⟩
#eval Tag.tag (α := Nat)

-- ============ 3) 同优先级多候选：Lean 是否显式报歧义？ ============
class Ambig (α : Type) where v : Nat
instance : Ambig Nat := ⟨1⟩
instance : Ambig Nat := ⟨2⟩
#synth Ambig Nat
#eval Ambig.v (α := Nat)

-- ============ 4) Coe α β = 「A 是 B」的一种形式化 ============
instance : Coe Nat Int := ⟨Int.ofNat⟩
def g (n : Nat) : Int := n
#check g
#eval g 5

-- ============ 5) class extends = subclass_of ============
class Pt where x : Nat
class Pt3 extends Pt where z : Nat
#check @Pt3.toPt
def usePt (p : Pt3) : Nat := p.x
#eval usePt ⟨⟨1⟩, 3⟩

-- ============ 6) 候选枚举 / 按形状索引声明的 API ============
#check @Lean.Meta.synthInstance?
#check @Lean.Meta.getGlobalInstancesIndex
#check @Lean.Meta.DiscrTree.getMatch
#check @Lean.Meta.SynthInstance.getInstances
#check @Lean.Meta.SynthInstance.synthInstanceCore?

-- ============ 7) 相对类型：预期类型驱动 coercion 插入 ============
def wantInt : Int := (3 : Nat)          -- 预期类型 Int → 插入 Coe
#eval wantInt
def wantStr : String := (7 : Nat)       -- 无 Coe Nat String → 应失败
