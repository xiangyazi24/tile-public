/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CleanConfinement
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Simulation_CleanConfinement_r3.lean.txt:635 Only self identifiers are
fresh; dependencies still require accepted rows. -/

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}


/-- A genuine omega assembly sequence lifts along an additive inventory
extension, stage by stage. -/
def mw17Literal_omegaSequence_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {initial : S.State} (run : S.OmegaSequence initial) :
    (S.extendInventory added).OmegaSequence (S.liftState added initial) where
  state n := S.liftState added (run.state n)
  start := by rw [run.start]
  step n := oneStep_extendInventory S added (run.step n)

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.omegaSequence_extendInventory
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_omegaSequence_extendInventory
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Simulation.omegaSequence_extendInventory
            ``Tile.Simulation.mw17Literal_omegaSequence_extendInventory

namespace MW17.Compatibility.Ordinary.Simulation_omegaSequence_extendInventory
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.omegaSequence_extendInventory.{receipt_u0}) =
      (literal_const_type%
          @Tile.Simulation.mw17Literal_omegaSequence_extendInventory.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.omegaSequence_extendInventory.{receipt_u0} =
        @Tile.Simulation.mw17Literal_omegaSequence_extendInventory.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Simulation_omegaSequence_extendInventory

#print axioms MW17.Compatibility.Ordinary.Simulation_omegaSequence_extendInventory.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_omegaSequence_extendInventory.literal_value_eq
