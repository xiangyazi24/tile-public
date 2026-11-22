/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Representation
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Representation_r3.lean.txt:44 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}


/-- Apply a local decoder to every canonical embedded target macroblock.
Off-slice simulator macroblocks are intentionally not sampled. -/
def mw17Literal_represented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Configuration (Geometry.Position targetDim) targetTile := fun q =>
  R.decode (extract scale simulator (slice.embed q))

end
end Tile.Blocks.Representation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.Representation.represented
  let fresh ← getConstInfo ``Tile.Blocks.Representation.mw17Literal_represented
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

namespace MW17.Compatibility.Ordinary.Blocks_Representation_represented
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.Representation.represented.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Blocks.Representation.mw17Literal_represented.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.Representation.represented.{receipt_u0, receipt_u1} =
        @Tile.Blocks.Representation.mw17Literal_represented.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Blocks_Representation_represented

#print axioms MW17.Compatibility.Ordinary.Blocks_Representation_represented.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_Representation_represented.literal_value_eq
