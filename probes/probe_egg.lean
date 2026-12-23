import Lean
open Lean Meta Elab Command

class HJoin (α β : Type) (γ : outParam Type) where join : α → β → γ
instance : HJoin Nat Nat Nat := ⟨fun a b => a + b⟩
instance : HJoin Nat Int Int := ⟨fun a b => Int.ofNat a + b⟩
instance : HJoin String Nat String := ⟨fun a b => a ++ toString b⟩

-- 情形 1/2：γ 位置放元变量 vs 干脆少给参数
#eval show CommandElabM Unit from liftTermElabM do
  for (a, b) in [("Nat","Nat"), ("Nat","Int"), ("String","Nat")] do
    let α := mkConst a.toName
    let β := mkConst b.toName
    let mvar ← mkFreshExprMVar none
    let i1 ← SynthInstance.getInstances (mkApp3 (mkConst ``HJoin) α β mvar)
    let i2 ← SynthInstance.getInstances (mkApp2 (mkConst ``HJoin) α β)
    IO.println s!"HJoin {a} {b} | γ=元变量 → {i1.size} 候选 | γ 缺参 → {i2.size} 候选"

-- 情形 3：γ 具体
#eval show CommandElabM Unit from liftTermElabM do
  let ty := mkApp3 (mkConst ``HJoin) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
  let insts ← SynthInstance.getInstances ty
  IO.println s!"HJoin Nat Nat Nat（γ 具体） → {insts.size} 候选"

-- 情形 4：合成时能否自动定出 γ
#eval show CommandElabM Unit from liftTermElabM do
  let mvar ← mkFreshExprMVar none
  let ty := mkApp3 (mkConst ``HJoin) (mkConst ``Nat) (mkConst ``Int) mvar
  let r ← synthInstance? ty
  let γ ← instantiateMVars mvar
  IO.println s!"synthInstance? (γ=元变量) → {if r.isSome then "成功" else "失败"}，γ 确定为 {γ}"

-- 情形 5：rel 作为搜索输入（Shi 的情形），γ 交给 Lean
class Shi (α β : Type) (rel : Nat) (γ : outParam Type) where shi : α → β → γ
instance : Shi Nat (Nat → Prop) 1 Prop := ⟨fun a p => p a⟩
instance : Shi Nat Nat 2 Prop := ⟨fun a b => a = b⟩

#eval show CommandElabM Unit from liftTermElabM do
  let natProp ← mkArrow (mkConst ``Nat) (mkSort .zero)
  let nat := mkConst ``Nat
  for (label, β, r) in [("(Nat→Prop)", natProp, 1), ("Nat", nat, 2), ("Nat", nat, 3)] do
    let mvar ← mkFreshExprMVar none
    let ty := mkApp4 (mkConst ``Shi) nat β (mkNatLit r) mvar
    let insts ← SynthInstance.getInstances ty
    IO.println s!"Shi Nat {label} rel={r} ?γ → {insts.size} 候选"
