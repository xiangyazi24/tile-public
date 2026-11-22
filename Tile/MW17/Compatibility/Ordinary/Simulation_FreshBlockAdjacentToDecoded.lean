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
frozen/Definitions/Def_Tile_Simulation_CleanConfinement_r3.lean.txt:546 Only self identifiers are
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


/-! ## 8. A checkable geometric discipline that discharges the obligation -/

/-- The construction discipline behind "clean mapping": a legal attachment may
break into a *fresh* macroblock only when some macroblock within one full-grid
face of it already decodes, in the predecessor state.

This is the form the obligation actually takes in a recursive macroblock
construction.  A child owner block does not decode at the moment its first tile
lands — no seal is present yet — so the fresh block can only be backed by an
already committed neighbour, typically its parent.  Read contrapositively, the
discipline is a *commit-before-reach* ordering condition: no macroblock may be
entered before a face-adjacent macroblock has committed.  That is precisely the
causal fact the propagation writer has to establish. -/
def mw17Literal_FreshBlockAdjacentToDecoded
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel)),
    S.Producible before →
    S.CanAttach before cell tile →
    ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
    ∃ q : Geometry.Position targetDim,
      Blocks.WithinOneFace (Blocks.blockIndex scale cell) (slice.embed q) ∧
        ∃ target, R.decode (Blocks.extract scale before.1 (slice.embed q)) =
          some target

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.FreshBlockAdjacentToDecoded
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_FreshBlockAdjacentToDecoded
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
            ``Tile.Simulation.FreshBlockAdjacentToDecoded
            ``Tile.Simulation.mw17Literal_FreshBlockAdjacentToDecoded

namespace MW17.Compatibility.Ordinary.Simulation_FreshBlockAdjacentToDecoded
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.FreshBlockAdjacentToDecoded.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_FreshBlockAdjacentToDecoded.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.FreshBlockAdjacentToDecoded.{receipt_u0, receipt_u1} =
        @Tile.Simulation.mw17Literal_FreshBlockAdjacentToDecoded.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_FreshBlockAdjacentToDecoded

#print axioms MW17.Compatibility.Ordinary.Simulation_FreshBlockAdjacentToDecoded.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_FreshBlockAdjacentToDecoded.literal_value_eq
