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
frozen/Definitions/Def_Tile_Simulation_IntrinsicUniversality_r3.lean.txt:122 Only self identifiers
are fresh; dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- The temperature-one target class intended by the positive theorem.

Every `System` already carries a finite stable seed, so this predicate ranges
over arbitrary finite seeds rather than silently imposing the singleton-seed
restriction used inside the paper's Section 4 construction. -/
def mw17Literal_TemperatureOneATAM {d : ℕ} (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.TemperatureOneATAM
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_TemperatureOneATAM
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

namespace MW17.Compatibility.Ordinary.Simulation_TemperatureOneATAM
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.TemperatureOneATAM.{receipt_u0}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_TemperatureOneATAM.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.TemperatureOneATAM.{receipt_u0} =
        @Tile.Simulation.mw17Literal_TemperatureOneATAM.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Simulation_TemperatureOneATAM

#print axioms MW17.Compatibility.Ordinary.Simulation_TemperatureOneATAM.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_TemperatureOneATAM.literal_value_eq
