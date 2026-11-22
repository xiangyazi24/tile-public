/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.LocalConsistency
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_LocalConsistency_r3.lean.txt:22 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- Every pair of occupied face-neighbors exposes equal standard glue ports.
This is stronger and cleaner than merely saying that unequal positive glues
do not contribute a bond: local consistency forbids the unequal contact. -/
def mw17Literal_NoGlueMismatches {d : ℕ} {Label : Type*}
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p direction first second,
    assembly p = some first →
      assembly (Geometry.Position.translate direction.step p) = some second →
        first direction = second direction.opposite

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.NoGlueMismatches
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_NoGlueMismatches
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.NoGlueMismatches
            ``Tile.ATAM.mw17Literal_NoGlueMismatches

namespace MW17.Compatibility.Ordinary.ATAM_NoGlueMismatches
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.NoGlueMismatches.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.mw17Literal_NoGlueMismatches.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.NoGlueMismatches.{receipt_u0} =
        @Tile.ATAM.mw17Literal_NoGlueMismatches.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_NoGlueMismatches

#print axioms MW17.Compatibility.Ordinary.ATAM_NoGlueMismatches.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_NoGlueMismatches.literal_value_eq
