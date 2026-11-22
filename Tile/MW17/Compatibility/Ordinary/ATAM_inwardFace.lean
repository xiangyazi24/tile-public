/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.OneCell
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_OneCell_r3.lean.txt:26 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- The same incident face oriented inward toward the prospective placement. -/
def mw17Literal_inwardFace {d : ℕ} (p : Geometry.Position d) (e : Geometry.Direction d) :
    Geometry.Face d := (outwardFace p e).mate

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.inwardFace
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_inwardFace
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.inwardFace
            ``Tile.ATAM.mw17Literal_inwardFace

namespace MW17.Compatibility.Ordinary.ATAM_inwardFace

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.inwardFace) =
      (literal_const_type% @Tile.ATAM.mw17Literal_inwardFace) := rfl

theorem literal_value_eq :
    @Tile.ATAM.inwardFace = @Tile.ATAM.mw17Literal_inwardFace := rfl

end MW17.Compatibility.Ordinary.ATAM_inwardFace

#print axioms MW17.Compatibility.Ordinary.ATAM_inwardFace.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_inwardFace.literal_value_eq
