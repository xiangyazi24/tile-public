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
frozen/Definitions/Def_Tile_Simulation_CleanConfinement_r3.lean.txt:89 Only self identifiers are
fresh; dependencies still require accepted rows. -/

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}


/-! ## 1. The invariant -/

/-- Every occupied simulator macroblock is backed by a represented target
cell at full-grid face distance at most one.

This is `Blocks.MapsCleanlyTo` with the page-11 origin disjunct removed.  It
is deliberately *not* called clean mapping: it is strictly stronger, and the
strengthening is what makes it survive one growth step. -/
def Representation.mw17Literal_SupportConfined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  ∀ p, OccupiedBlock scale simulator p →
    NearRepresented slice (R.represented slice simulator) p

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.Representation.SupportConfined
  let fresh ← getConstInfo ``Tile.Blocks.Representation.mw17Literal_SupportConfined
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.Representation.SupportConfined
            ``Tile.Blocks.Representation.mw17Literal_SupportConfined

namespace MW17.Compatibility.Ordinary.Blocks_Representation_SupportConfined
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.Representation.SupportConfined.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Blocks.Representation.mw17Literal_SupportConfined.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.Representation.SupportConfined.{receipt_u0, receipt_u1} =
        @Tile.Blocks.Representation.mw17Literal_SupportConfined.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Blocks_Representation_SupportConfined

#print axioms MW17.Compatibility.Ordinary.Blocks_Representation_SupportConfined.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_Representation_SupportConfined.literal_value_eq
