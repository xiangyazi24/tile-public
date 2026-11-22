/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Binding
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Binding_r3.lean.txt:18 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- Strength across an oriented face in a raw assembly, or zero unless both
endpoint cells are occupied. -/
def mw17Literal_faceStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) : ℕ :=
  match assembly f.cell, assembly f.neighbor with
  | some tile, some neighbor => bondStrength law tile neighbor f.direction
  | _, _ => 0

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.faceStrength
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_faceStrength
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

namespace MW17.Compatibility.Ordinary.ATAM_faceStrength
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.faceStrength.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.mw17Literal_faceStrength.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.faceStrength.{receipt_u0} = @Tile.ATAM.mw17Literal_faceStrength.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_faceStrength

#print axioms MW17.Compatibility.Ordinary.ATAM_faceStrength.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_faceStrength.literal_value_eq
