/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.GridConfiguration
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Assembly_GridConfiguration_r3.lean.txt:17 Only self identifiers are
fresh; dependencies still require accepted rows. -/

namespace Tile.Configuration
section


/-- Translate a grid configuration by precomposition with subtraction. -/
def mw17Literal_translate {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    Configuration (Geometry.Position d) α :=
  fun p => c (p - v)

end
end Tile.Configuration

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Configuration.translate
  let fresh ← getConstInfo ``Tile.Configuration.mw17Literal_translate
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Configuration_translate
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Configuration.translate.{receipt_u0}) =
      (literal_const_type% @Tile.Configuration.mw17Literal_translate.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Configuration.translate.{receipt_u0} =
        @Tile.Configuration.mw17Literal_translate.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Configuration_translate

#print axioms MW17.Compatibility.Ordinary.Configuration_translate.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Configuration_translate.literal_value_eq
