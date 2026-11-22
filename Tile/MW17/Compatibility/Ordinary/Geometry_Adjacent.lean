/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Grid
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Geometry_Grid_r3.lean.txt:21 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Geometry
section


/-- Two lattice positions are grid-adjacent when one is obtained from the other
by a signed unit coordinate step. -/
def mw17Literal_Adjacent {d : ℕ} (p q : Position d) : Prop :=
  ∃ e : Direction d, q = Position.translate e.step p

end
end Tile.Geometry

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.Adjacent
  let fresh ← getConstInfo ``Tile.Geometry.mw17Literal_Adjacent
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

namespace MW17.Compatibility.Ordinary.Geometry_Adjacent

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.Adjacent) =
      (literal_const_type% @Tile.Geometry.mw17Literal_Adjacent) := rfl

theorem literal_value_eq :
    @Tile.Geometry.Adjacent = @Tile.Geometry.mw17Literal_Adjacent := rfl

end MW17.Compatibility.Ordinary.Geometry_Adjacent

#print axioms MW17.Compatibility.Ordinary.Geometry_Adjacent.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_Adjacent.literal_value_eq
