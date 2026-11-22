/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Simulation_IntrinsicUniversality_r3.lean.txt:115 Only self identifiers
are fresh; dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- The class of every packed aTAM system of the fixed target dimension. -/
def mw17Literal_AllATAM {d : ℕ} (_target : PackedSystem.{u} d) : Prop := True

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.AllATAM
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_AllATAM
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

namespace MW17.Compatibility.Ordinary.Simulation_AllATAM
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.AllATAM.{receipt_u0}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_AllATAM.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.AllATAM.{receipt_u0} = @Tile.Simulation.mw17Literal_AllATAM.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Simulation_AllATAM

#print axioms MW17.Compatibility.Ordinary.Simulation_AllATAM.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_AllATAM.literal_value_eq
