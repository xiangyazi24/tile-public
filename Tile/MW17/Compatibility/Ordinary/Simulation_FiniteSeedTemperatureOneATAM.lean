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
frozen/Definitions/Def_Tile_Simulation_IntrinsicUniversality_r3.lean.txt:129 Only self identifiers
are fresh; dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- The strongest repaired target class for the positive theorem, with seed
finiteness written explicitly at the interface.  The second conjunct follows
from `System.seed_finite`; retaining it here records that the theorem covers
the full finite-seed aTAM domain rather than only singleton seeds. -/
def mw17Literal_FiniteSeedTemperatureOneATAM {d : ℕ}
    (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne ∧ target.system.seed.support.Finite

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.FiniteSeedTemperatureOneATAM
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_FiniteSeedTemperatureOneATAM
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

namespace MW17.Compatibility.Ordinary.Simulation_FiniteSeedTemperatureOneATAM
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.FiniteSeedTemperatureOneATAM.{receipt_u0}) =
      (literal_const_type%
          @Tile.Simulation.mw17Literal_FiniteSeedTemperatureOneATAM.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.FiniteSeedTemperatureOneATAM.{receipt_u0} =
        @Tile.Simulation.mw17Literal_FiniteSeedTemperatureOneATAM.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Simulation_FiniteSeedTemperatureOneATAM

#print axioms MW17.Compatibility.Ordinary.Simulation_FiniteSeedTemperatureOneATAM.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_FiniteSeedTemperatureOneATAM.literal_value_eq
