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
frozen/Definitions/Def_Tile_Simulation_CleanConfinement_r3.lean.txt:438 Only self identifiers are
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


/-- The same obligation with producibility of the predecessor available.  This
is the weaker hypothesis, hence the stronger reduction; a construction proof
may use whatever causal information producibility supplies. -/
def mw17Literal_FreshBlockBacked
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel)),
    S.Producible before →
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
  let native ← getConstInfo ``Tile.Simulation.FreshBlockBacked
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_FreshBlockBacked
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
            ``Tile.Simulation.FreshBlockBacked ``Tile.Simulation.mw17Literal_FreshBlockBacked

namespace MW17.Compatibility.Ordinary.Simulation_FreshBlockBacked
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.FreshBlockBacked.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_FreshBlockBacked.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.FreshBlockBacked.{receipt_u0, receipt_u1} =
        @Tile.Simulation.mw17Literal_FreshBlockBacked.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_FreshBlockBacked

#print axioms MW17.Compatibility.Ordinary.Simulation_FreshBlockBacked.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_FreshBlockBacked.literal_value_eq
