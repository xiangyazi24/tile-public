/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Configuration
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Assembly_Configuration.lean.txt:66 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Configuration
section


/-- Place one payload at a designated location, leaving every other location
unchanged. Freshness is a separate premise of growth theorems. -/
def mw17Literal_place {ι α : Type*} [DecidableEq ι] (c : Configuration ι α)
    (p : ι) (x : α) : Configuration ι α :=
  fun q => if q = p then some x else c q

end
end Tile.Configuration

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Configuration.place
  let fresh ← getConstInfo ``Tile.Configuration.mw17Literal_place
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Configuration_place
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Configuration.place.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Configuration.mw17Literal_place.{receipt_u0, receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Configuration.place.{receipt_u0, receipt_u1} =
        @Tile.Configuration.mw17Literal_place.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Configuration_place

#print axioms MW17.Compatibility.Ordinary.Configuration_place.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Configuration_place.literal_value_eq
