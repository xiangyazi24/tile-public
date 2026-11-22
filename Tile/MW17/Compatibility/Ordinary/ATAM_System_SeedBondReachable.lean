/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Ancestry
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Ancestry_r3.lean.txt:22 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Every occupied cell is connected by positive bonds to some cell of the
fixed seed.  The restricted relation records that every intermediate vertex is
actually occupied in the final assembly. -/
def mw17Literal_SeedBondReachable (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ ⦃p⦄, p ∈ assembly.support →
    ∃ root, root ∈ S.seed.support ∧
      Relation.ReflTransGen
        (Geometry.RestrictedEdge
          (Bonded S.glue.interactionLaw assembly) assembly.support)
        root p

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.SeedBondReachable
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_SeedBondReachable
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_System_SeedBondReachable
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.SeedBondReachable.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_SeedBondReachable.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.SeedBondReachable.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_SeedBondReachable.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_SeedBondReachable

#print axioms MW17.Compatibility.Ordinary.ATAM_System_SeedBondReachable.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_SeedBondReachable.literal_value_eq
