/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Locality
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Locality_r3.lean.txt:17 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- Target cell together with every face neighbor relevant to one attachment
test. -/
def mw17Literal_attachmentRegion {d : ℕ} (p : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  insert p (Finset.univ.image fun direction : Geometry.Direction d =>
    Geometry.Position.translate direction.step p)

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.attachmentRegion
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_attachmentRegion
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.attachmentRegion
            ``Tile.ATAM.mw17Literal_attachmentRegion

namespace MW17.Compatibility.Ordinary.ATAM_attachmentRegion

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.attachmentRegion) =
      (literal_const_type% @Tile.ATAM.mw17Literal_attachmentRegion) := rfl

theorem literal_value_eq :
    @Tile.ATAM.attachmentRegion = @Tile.ATAM.mw17Literal_attachmentRegion := rfl

end MW17.Compatibility.Ordinary.ATAM_attachmentRegion

#print axioms MW17.Compatibility.Ordinary.ATAM_attachmentRegion.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_attachmentRegion.literal_value_eq
