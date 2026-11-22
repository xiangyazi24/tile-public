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
frozen/Definitions/Def_Tile_Assembly_Configuration.lean.txt:58 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Configuration
section


/-- Overlay a finite approximation of `base` with a later configuration:
cells belonging to `base` are revealed only through `approx`, while cells
outside `base` are taken from `later`.  This is the raw dovetail operation for
two omega assembly streams. -/
def mw17Literal_baseOverlay {ι α : Type*}
    (base approx later : Configuration ι α) : Configuration ι α :=
  fun p => match base p with
  | some _ => approx p
  | none => later p

end
end Tile.Configuration

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Configuration.baseOverlay
  let fresh ← getConstInfo ``Tile.Configuration.mw17Literal_baseOverlay
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Configuration_baseOverlay
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Configuration.baseOverlay.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Configuration.mw17Literal_baseOverlay.{receipt_u0, receipt_u1}) :=
          rfl

theorem literal_value_eq :
    @Tile.Configuration.baseOverlay.{receipt_u0, receipt_u1} =
        @Tile.Configuration.mw17Literal_baseOverlay.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Configuration_baseOverlay

#print axioms MW17.Compatibility.Ordinary.Configuration_baseOverlay.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Configuration_baseOverlay.literal_value_eq
