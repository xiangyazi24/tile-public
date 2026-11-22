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
frozen/Definitions/Def_Tile_ATAM_Locality_r3.lean.txt:35 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- Two raw assemblies expose the same complete finite view for an attachment
at `p`. -/
def mw17Literal_SameAttachmentView {d : ℕ} {PortState : Type*}
    (small large : RawAssembly d PortState) (p : Geometry.Position d) : Prop :=
  ∀ q ∈ attachmentRegion p, small q = large q

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.SameAttachmentView
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_SameAttachmentView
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.SameAttachmentView
            ``Tile.ATAM.mw17Literal_SameAttachmentView

namespace MW17.Compatibility.Ordinary.ATAM_SameAttachmentView
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.SameAttachmentView.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.mw17Literal_SameAttachmentView.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.SameAttachmentView.{receipt_u0} =
        @Tile.ATAM.mw17Literal_SameAttachmentView.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_SameAttachmentView

#print axioms MW17.Compatibility.Ordinary.ATAM_SameAttachmentView.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_SameAttachmentView.literal_value_eq
