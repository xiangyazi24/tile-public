/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Omega
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Assembly_Omega_r3.lean.txt:43 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}


/-- The first occupied stage at each cell supplies the pointwise union value.
The minimum is used only to make the definition deterministic; all occupied
stages carry the same value by chain compatibility. -/
noncomputable def mw17Literal_limit (chain : OmegaChain location payload) :
    Configuration location payload := by
  classical
  exact fun p =>
    if h : ∃ n, chain.state n p ≠ none then
      chain.state (Nat.find h) p
    else
      none

end
end Tile.Configuration.OmegaChain

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Configuration.OmegaChain.limit
  let fresh ← getConstInfo ``Tile.Configuration.OmegaChain.mw17Literal_limit
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Configuration_OmegaChain_limit
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Configuration.OmegaChain.limit.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Configuration.OmegaChain.mw17Literal_limit.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Configuration.OmegaChain.limit.{receipt_u0, receipt_u1} =
        @Tile.Configuration.OmegaChain.mw17Literal_limit.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Configuration_OmegaChain_limit

#print axioms MW17.Compatibility.Ordinary.Configuration_OmegaChain_limit.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Configuration_OmegaChain_limit.literal_value_eq
