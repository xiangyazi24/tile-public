/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

namespace Tile.Simulation.PackedSystem
open ATAM
universe u v
section

local instance mw17Literal_instDecidableEqLabel {d : ℕ} (target : PackedSystem.{u} d) :
    DecidableEq target.Label :=
  target.labelDecidableEq

open Lean Elab Command Meta in
run_cmd do
  let native := ``Tile.Simulation.PackedSystem.instDecidableEqLabel
  let fresh := ``Tile.Simulation.PackedSystem.mw17Literal_instDecidableEqLabel
  let state := instanceExtension.getState (← getEnv)
  let some n := state.instanceNames.find? native | throwError "native instance missing"
  let some f := state.instanceNames.find? fresh | throwError "literal instance missing"
  unless n.priority == 1000 && f.priority == n.priority do throwError "instance priority differs"
  let .global := n.attrKind | throwError "native instance is not global"
  let .local := f.attrKind | throwError "literal instance is not local"
  let .defnInfo ni ← getConstInfo native | throwError "native instance is not a definition"
  let .defnInfo fi ← getConstInfo fresh | throwError "literal instance is not a definition"
  unless ni.levelParams.length == 1 && fi.levelParams.length == 1 &&
      ni.safety == .safe && fi.safety == .safe do throwError "instance universes/safety differ"
  let rec binders : Expr → List BinderInfo
    | .forallE _ _ b bi => bi :: binders b
    | _ => []
  unless binders ni.type == [.implicit, .default] && binders fi.type == [.implicit, .default] do
    throwError "literal instance binders differ"
  if (fi.value.find? (·.isConstOf native)).isSome then
    throwError "literal instance captured its own native definition"
  logInfo m!"LITERAL_INSTANCE_METADATA {native}: priority={n.priority}; no native-own capture"

theorem mw17Literal_instDecidableEqLabel_type :
    (literal_const_type% @Tile.Simulation.PackedSystem.instDecidableEqLabel.{u}) =
      (literal_const_type% @mw17Literal_instDecidableEqLabel.{u}) := rfl

theorem mw17Literal_instDecidableEqLabel_value :
    @Tile.Simulation.PackedSystem.instDecidableEqLabel.{u} =
      @mw17Literal_instDecidableEqLabel.{u} := rfl
end
end Tile.Simulation.PackedSystem

#print axioms Tile.Simulation.PackedSystem.mw17Literal_instDecidableEqLabel_type
#print axioms Tile.Simulation.PackedSystem.mw17Literal_instDecidableEqLabel_value
