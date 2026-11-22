/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Stability
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Stability_r3.lean.txt:44 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- Every nontrivial binding-graph cut reaches the temperature threshold. -/
def mw17Literal_Stable {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) : Prop :=
  ∀ side, NontrivialCut assembly side →
    CutHasWeightAtLeast temperature law assembly side

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.Stable
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_Stable
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_Stable
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.Stable.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.mw17Literal_Stable.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.Stable.{receipt_u0} = @Tile.ATAM.mw17Literal_Stable.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_Stable

#print axioms MW17.Compatibility.Ordinary.ATAM_Stable.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_Stable.literal_value_eq
