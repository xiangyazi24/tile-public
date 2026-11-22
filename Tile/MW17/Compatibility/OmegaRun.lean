/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.LeafRecords
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! The following declaration is the literal 7b72466 frozen OmegaRun command;
only its declaration name and the explicit universe-variable spelling are fresh. -/
namespace Tile.Model.Dynamics
universe u
structure MW17FrozenOmegaRun {State : Type u} (M : Dynamics State) (initial : State) where
  state : Nat → State
  start : state 0 = initial
  step : ∀ n, M.step (state n) (state (n + 1))
end Tile.Model.Dynamics

namespace MW17.Compatibility
universe u
run_cmd assertLiteralRecordMetadata ``Tile.Model.Dynamics.MW17FrozenOmegaRun
            ``Tile.Model.Dynamics.OmegaRun

theorem omegaRun_carrier_type :
    (literal_const_type% @Tile.Model.Dynamics.OmegaRun.{u}) =
    (literal_record_type% @Tile.Model.Dynamics.MW17FrozenOmegaRun.{u}
      replacing Tile.Model.Dynamics.MW17FrozenOmegaRun with Tile.Model.Dynamics.OmegaRun) := rfl

theorem omegaRun_constructor_type :
    (literal_const_type% @Tile.Model.Dynamics.OmegaRun.mk.{u}) =
    (literal_record_type% @Tile.Model.Dynamics.MW17FrozenOmegaRun.mk.{u}
      replacing Tile.Model.Dynamics.MW17FrozenOmegaRun with Tile.Model.Dynamics.OmegaRun) := rfl

theorem omegaRun_state_type :
    (literal_const_type% @Tile.Model.Dynamics.OmegaRun.state.{u}) =
    (literal_record_type% @Tile.Model.Dynamics.MW17FrozenOmegaRun.state.{u}
      replacing Tile.Model.Dynamics.MW17FrozenOmegaRun with Tile.Model.Dynamics.OmegaRun) := rfl

theorem omegaRun_start_type :
    (literal_const_type% @Tile.Model.Dynamics.OmegaRun.start.{u}) =
    (literal_record_type% @Tile.Model.Dynamics.MW17FrozenOmegaRun.start.{u}
      replacing Tile.Model.Dynamics.MW17FrozenOmegaRun with Tile.Model.Dynamics.OmegaRun) := rfl

theorem omegaRun_step_type :
    (literal_const_type% @Tile.Model.Dynamics.OmegaRun.step.{u}) =
    (literal_record_type% @Tile.Model.Dynamics.MW17FrozenOmegaRun.step.{u}
      replacing Tile.Model.Dynamics.MW17FrozenOmegaRun with Tile.Model.Dynamics.OmegaRun) := rfl

def omegaRun_equiv {State : Type u} (M : Tile.Model.Dynamics State) (initial : State) :
    Tile.Model.Dynamics.MW17FrozenOmegaRun M initial ≃ Tile.Model.Dynamics.OmegaRun M initial where
  toFun x := ⟨x.state, x.start, x.step⟩
  invFun x := ⟨x.state, x.start, x.step⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
end MW17.Compatibility

#print axioms MW17.Compatibility.omegaRun_carrier_type
#print axioms MW17.Compatibility.omegaRun_constructor_type
#print axioms MW17.Compatibility.omegaRun_state_type
#print axioms MW17.Compatibility.omegaRun_start_type
#print axioms MW17.Compatibility.omegaRun_step_type
#print axioms MW17.Compatibility.omegaRun_equiv
