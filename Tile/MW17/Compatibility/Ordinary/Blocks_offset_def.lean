/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Index
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Index_r3.lean.txt:299 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Coordinatewise Euclidean remainder packaged in the finite block range. -/
def mw17Literal_offset {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Offset d scale := fun i => by
  have hnonneg : 0 ≤ Int.emod (p i) (scaleInt scale) :=
    Int.emod_nonneg _ (scaleInt_ne_zero scale)
  have hltInt : Int.emod (p i) (scaleInt scale) < scaleInt scale := by
    have h := Int.emod_lt_abs (p i) (scaleInt_ne_zero scale)
    rw [abs_of_pos (scaleInt_pos scale)] at h
    exact h
  exact ⟨(Int.emod (p i) (scaleInt scale)).toNat,
    (Int.toNat_lt hnonneg).mpr hltInt⟩

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.offset
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_offset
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.offset
            ``Tile.Blocks.mw17Literal_offset

namespace MW17.Compatibility.Ordinary.Blocks_offset_def

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.offset) =
      (literal_const_type% @Tile.Blocks.mw17Literal_offset) := rfl

theorem literal_value_eq :
    @Tile.Blocks.offset = @Tile.Blocks.mw17Literal_offset := rfl

end MW17.Compatibility.Ordinary.Blocks_offset_def

#print axioms MW17.Compatibility.Ordinary.Blocks_offset_def.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_offset_def.literal_value_eq
