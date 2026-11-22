/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Simulation_IntrinsicUniversality_r3.lean.txt:178 Only self identifiers
are fresh; dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- The heterogeneous form of the locally consistent target class used in
Theorem 1.5. -/
def mw17Literal_LocallyConsistentATAM {d : ℕ} (target : PackedSystem.{u} d) : Prop :=
  target.system.LocallyConsistent

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.LocallyConsistentATAM
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_LocallyConsistentATAM
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Simulation.LocallyConsistentATAM
            ``Tile.Simulation.mw17Literal_LocallyConsistentATAM

namespace MW17.Compatibility.Ordinary.Simulation_LocallyConsistentATAM
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.LocallyConsistentATAM.{receipt_u0}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_LocallyConsistentATAM.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.LocallyConsistentATAM.{receipt_u0} =
        @Tile.Simulation.mw17Literal_LocallyConsistentATAM.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Simulation_LocallyConsistentATAM

#print axioms MW17.Compatibility.Ordinary.Simulation_LocallyConsistentATAM.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_LocallyConsistentATAM.literal_value_eq
