/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Manhattan
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Geometry_Manhattan_r3.lean.txt:19 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Geometry
section


/-- The L1 distance between two integer-lattice positions. -/
def mw17Literal_manhattanDist {d : ℕ} (p q : Position d) : ℕ :=
  ∑ i, (q i - p i).natAbs

end
end Tile.Geometry

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.manhattanDist
  let fresh ← getConstInfo ``Tile.Geometry.mw17Literal_manhattanDist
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

namespace MW17.Compatibility.Ordinary.Geometry_manhattanDist

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.manhattanDist) =
      (literal_const_type% @Tile.Geometry.mw17Literal_manhattanDist) := rfl

theorem literal_value_eq :
    @Tile.Geometry.manhattanDist = @Tile.Geometry.mw17Literal_manhattanDist := rfl

end MW17.Compatibility.Ordinary.Geometry_manhattanDist

#print axioms MW17.Compatibility.Ordinary.Geometry_manhattanDist.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_manhattanDist.literal_value_eq
