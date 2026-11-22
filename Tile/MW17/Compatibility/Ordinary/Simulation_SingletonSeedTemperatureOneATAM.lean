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
frozen/Definitions/Def_Tile_Simulation_IntrinsicUniversality_r3.lean.txt:146 Only self identifiers
are fresh; dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- The source-faithful Section 4 target class: temperature one and exactly
one occupied seed location.  It is deliberately separate from the strongest
finite-seed repair, whose additional seed-lift proof cannot be obtained by
changing this definition. -/
def mw17Literal_SingletonSeedTemperatureOneATAM {d : ℕ}
    (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne ∧
    ∃ p : Geometry.Position d, target.system.seed.support = {p}

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.SingletonSeedTemperatureOneATAM
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_SingletonSeedTemperatureOneATAM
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

namespace MW17.Compatibility.Ordinary.Simulation_SingletonSeedTemperatureOneATAM
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.SingletonSeedTemperatureOneATAM.{receipt_u0}) =
      (literal_const_type%
          @Tile.Simulation.mw17Literal_SingletonSeedTemperatureOneATAM.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.SingletonSeedTemperatureOneATAM.{receipt_u0} =
        @Tile.Simulation.mw17Literal_SingletonSeedTemperatureOneATAM.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Simulation_SingletonSeedTemperatureOneATAM

#print axioms MW17.Compatibility.Ordinary.Simulation_SingletonSeedTemperatureOneATAM.literal_type_eq
#print axioms
    MW17.Compatibility.Ordinary.Simulation_SingletonSeedTemperatureOneATAM.literal_value_eq
