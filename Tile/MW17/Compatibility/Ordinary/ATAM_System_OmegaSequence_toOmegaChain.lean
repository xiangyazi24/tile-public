/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Sequence
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Sequence_r3.lean.txt:27 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Forget stability and inventory evidence, retaining the irreversible chain
of raw configurations. -/
def mw17Literal_toOmegaChain (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (run.state n).1
  mono_succ n := (run.step n).isSubconfiguration S

end
end Tile.ATAM.System.OmegaSequence

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaSequence.toOmegaChain
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaSequence.mw17Literal_toOmegaChain
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_toOmegaChain
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaSequence.toOmegaChain.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaSequence.mw17Literal_toOmegaChain.{receipt_u0}) :=
          rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaSequence.toOmegaChain.{receipt_u0} =
        @Tile.ATAM.System.OmegaSequence.mw17Literal_toOmegaChain.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_toOmegaChain

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_toOmegaChain.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_toOmegaChain.literal_value_eq
