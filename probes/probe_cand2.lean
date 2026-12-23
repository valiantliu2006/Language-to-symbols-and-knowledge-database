import Lean
open Lean Meta Elab Command

-- 三个候选：两个同优先级（默认 1000），一个高优先级 2000
class Ambig (α : Type) where v : Nat
instance : Ambig Nat := ⟨1⟩
instance : Ambig Nat := ⟨2⟩
instance (priority := 2000) : Ambig Nat := ⟨3⟩

-- 1) 编译器静默选了谁？同优先级那两个有没有报歧义？
#eval Ambig.v (α := Nat)

-- 2) 枚举全部候选 + 读各自优先级
#eval show CommandElabM Unit from do
  let ty := mkApp (mkConst ``Ambig) (mkConst ``Nat)
  let insts ← liftTermElabM (SynthInstance.getInstances ty)
  IO.println s!"Ambig Nat → {insts.size} 个候选"
  for i in insts do
    let nm := i.val.getAppFn.constName?.getD Name.anonymous
    let p ← liftCoreM (getInstancePriority? nm)
    IO.println s!"    {nm}  prio={p}"

-- 3) 异质连接词：γ 具体化后枚举候选
class HJoin (α β : Type) (γ : outParam Type) where join : α → β → γ
instance : HJoin Nat Nat Nat := ⟨fun a b => a + b⟩
instance : HJoin Nat Int Int := ⟨fun a b => Int.ofNat a + b⟩
instance : HJoin String Nat String := ⟨fun a b => a ++ toString b⟩

#eval show CommandElabM Unit from do
  for (a,b,g) in [("Nat","Nat","Nat"), ("Nat","Int","Int"), ("String","Nat","String")] do
    let ty := mkApp3 (mkConst ``HJoin) (mkConst a.toName) (mkConst b.toName) (mkConst g.toName)
    let insts ← liftTermElabM (SynthInstance.getInstances ty)
    IO.println s!"HJoin {a} {b} {g} → {insts.size} 候选"
    for i in insts do
      let nm := i.val.getAppFn.constName?.getD Name.anonymous
      let p ← liftCoreM (getInstancePriority? nm)
      IO.println s!"    {nm}  prio={p}"

-- 4) 同一个连接词，操作数不同 → 结果类型不同（语义由三者共同产生）
#check (HJoin.join : Nat → Nat → Nat)
#check (HJoin.join : Nat → Int → Int)
#check (HJoin.join : String → Nat → String)
#eval HJoin.join (1 : Nat) (2 : Int)
#eval HJoin.join "n=" (7 : Nat)
