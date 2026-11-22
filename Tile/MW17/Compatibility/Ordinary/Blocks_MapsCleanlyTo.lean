/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Clean
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Clean_r3.lean.txt:519 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- The repaired clean-mapping predicate.  All distance is measured before
projection, in the simulator macrogrid. -/
def mw17Literal_MapsCleanlyTo
    {simulatorDim targetDim : ℕ}
    {simulatorTile targetTile : Type*}
    (scale : ℕ+)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (target : Configuration (Geometry.Position targetDim) targetTile) : Prop :=
  OriginPinned scale simulator ∨
    ∀ p, OccupiedBlock scale simulator p → NearRepresented slice target p

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.MapsCleanlyTo
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_MapsCleanlyTo
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Blocks_MapsCleanlyTo
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.MapsCleanlyTo.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Blocks.mw17Literal_MapsCleanlyTo.{receipt_u0, receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.MapsCleanlyTo.{receipt_u0, receipt_u1} =
        @Tile.Blocks.mw17Literal_MapsCleanlyTo.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Blocks_MapsCleanlyTo

#print axioms MW17.Compatibility.Ordinary.Blocks_MapsCleanlyTo.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_MapsCleanlyTo.literal_value_eq
