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
frozen/Definitions/Def_Tile_Simulation_CleanConfinement_r3.lean.txt:420 Only self identifiers are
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


/-- The single residual obligation of gate D2, at legal-state scope.

Whenever a confined legal state admits a locally enabled attachment whose cell
lies in a currently empty macroblock, that macroblock must be backed after the
placement.  The quantifier ranges over every legal state and every attachment
candidate, so discharging it is automatically robust under arbitrary
interleaving; no run, schedule, or generation index occurs. -/
def mw17Literal_FreshBlockBackedLegal
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel)),
    R.SupportConfined slice before.1 →
    S.CanAttach before cell tile →
    ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
    Blocks.NearRepresented slice
      (R.represented slice (before.1.place cell tile))
      (Blocks.blockIndex scale cell)

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.FreshBlockBackedLegal
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_FreshBlockBackedLegal
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Simulation.FreshBlockBackedLegal
            ``Tile.Simulation.mw17Literal_FreshBlockBackedLegal

namespace MW17.Compatibility.Ordinary.Simulation_FreshBlockBackedLegal
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.FreshBlockBackedLegal.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_FreshBlockBackedLegal.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.FreshBlockBackedLegal.{receipt_u0, receipt_u1} =
        @Tile.Simulation.mw17Literal_FreshBlockBackedLegal.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_FreshBlockBackedLegal

#print axioms MW17.Compatibility.Ordinary.Simulation_FreshBlockBackedLegal.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_FreshBlockBackedLegal.literal_value_eq
