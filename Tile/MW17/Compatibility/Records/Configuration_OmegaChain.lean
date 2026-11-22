/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Omega
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Configuration
section


/-- A `Nat`-indexed chain of immutable partial configurations. -/
structure mw17Literal_OmegaChain (location payload : Type*) where
  state : Nat → Configuration location payload
  mono_succ : ∀ n, IsSubconfiguration (state n) (state (n + 1))

def mw17Literal_OmegaChain_equiv (location payload : Type*) :
    Tile.Configuration.mw17Literal_OmegaChain location payload ≃
        Tile.Configuration.OmegaChain location payload where
  toFun x := ⟨x.state, x.mono_succ⟩
  invFun x := ⟨x.state, x.mono_succ⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Configuration

namespace MW17.Compatibility.Records.Configuration_OmegaChain
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Configuration.mw17Literal_OmegaChain
            ``Tile.Configuration.OmegaChain

theorem literal_carrier_type :
    (literal_const_type% @Tile.Configuration.OmegaChain.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Configuration.mw17Literal_OmegaChain.{receipt_u0, receipt_u1}
        replacing Tile.Configuration.mw17Literal_OmegaChain with Tile.Configuration.OmegaChain) :=
            rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Configuration.OmegaChain.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Configuration.mw17Literal_OmegaChain.mk.{receipt_u0, receipt_u1}
        replacing Tile.Configuration.mw17Literal_OmegaChain with Tile.Configuration.OmegaChain) :=
            rfl

theorem literal_field_state_type :
    (literal_const_type% @Tile.Configuration.OmegaChain.state.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Configuration.mw17Literal_OmegaChain.state.{receipt_u0,
                              receipt_u1}
        replacing Tile.Configuration.mw17Literal_OmegaChain with Tile.Configuration.OmegaChain) :=
            rfl

theorem literal_field_mono_succ_type :
    (literal_const_type% @Tile.Configuration.OmegaChain.mono_succ.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Configuration.mw17Literal_OmegaChain.mono_succ.{receipt_u0,
                              receipt_u1}
        replacing Tile.Configuration.mw17Literal_OmegaChain with Tile.Configuration.OmegaChain) :=
            rfl

end MW17.Compatibility.Records.Configuration_OmegaChain

#print axioms MW17.Compatibility.Records.Configuration_OmegaChain.literal_carrier_type
#print axioms MW17.Compatibility.Records.Configuration_OmegaChain.literal_constructor_type
#print axioms MW17.Compatibility.Records.Configuration_OmegaChain.literal_field_state_type
#print axioms MW17.Compatibility.Records.Configuration_OmegaChain.literal_field_mono_succ_type
#print axioms Tile.Configuration.mw17Literal_OmegaChain_equiv
