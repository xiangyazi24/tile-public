/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.LocalAttachment
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_LocalAttachment_r3.lean.txt:55 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- One direction alone reaches the system threshold. -/
def mw17Literal_SingleSideSufficient {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  ∃ e, temperature ≤ contribution law assembly p tile e

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.SingleSideSufficient
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_SingleSideSufficient
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.SingleSideSufficient
            ``Tile.ATAM.mw17Literal_SingleSideSufficient

namespace MW17.Compatibility.Ordinary.ATAM_SingleSideSufficient
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.SingleSideSufficient.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.mw17Literal_SingleSideSufficient.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.SingleSideSufficient.{receipt_u0} =
        @Tile.ATAM.mw17Literal_SingleSideSufficient.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_SingleSideSufficient

#print axioms MW17.Compatibility.Ordinary.ATAM_SingleSideSufficient.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_SingleSideSufficient.literal_value_eq
