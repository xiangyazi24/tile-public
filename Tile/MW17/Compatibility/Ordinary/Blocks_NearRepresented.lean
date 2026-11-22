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
frozen/Definitions/Def_Tile_Blocks_Clean_r3.lean.txt:510 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- A simulator block is supported by the represented target image when it
is the canonical block of a represented target cell or one simulator face
away from that canonical block. -/
def mw17Literal_NearRepresented
    {simulatorDim targetDim : ℕ} {targetTile : Type*}
    (slice : SliceEmbedding targetDim simulatorDim)
    (target : Configuration (Geometry.Position targetDim) targetTile)
    (p : Geometry.Position simulatorDim) : Prop :=
  ∃ q, q ∈ target.support ∧ WithinOneFace p (slice.embed q)

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.NearRepresented
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_NearRepresented
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Blocks_NearRepresented
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.NearRepresented.{receipt_u0}) =
      (literal_const_type% @Tile.Blocks.mw17Literal_NearRepresented.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.NearRepresented.{receipt_u0} =
        @Tile.Blocks.mw17Literal_NearRepresented.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Blocks_NearRepresented

#print axioms MW17.Compatibility.Ordinary.Blocks_NearRepresented.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_NearRepresented.literal_value_eq
