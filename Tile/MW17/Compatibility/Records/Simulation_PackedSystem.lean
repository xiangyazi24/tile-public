/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- A heterogeneous target TAS together with the decidable equality required
by the standard finite-inventory model.  Packing only changes the metalanguage
carrier; it does not quotient or relabel the target system. -/
structure mw17Literal_PackedSystem (d : ℕ) where
  Label : Type u
  labelDecidableEq : DecidableEq Label
  system : @System d Label labelDecidableEq

def mw17Literal_PackedSystem_equiv (d : ℕ) :
    Tile.Simulation.mw17Literal_PackedSystem.{u} d ≃ Tile.Simulation.PackedSystem.{u} d where
  toFun x := ⟨x.Label, x.labelDecidableEq, x.system⟩
  invFun x := ⟨x.Label, x.labelDecidableEq, x.system⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_PackedSystem
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_PackedSystem
            ``Tile.Simulation.PackedSystem

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.PackedSystem.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PackedSystem.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_PackedSystem with Tile.Simulation.PackedSystem) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.PackedSystem.mk.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PackedSystem.mk.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_PackedSystem with Tile.Simulation.PackedSystem) := rfl

theorem literal_field_Label_type :
    (literal_const_type% @Tile.Simulation.PackedSystem.Label.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PackedSystem.Label.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_PackedSystem with Tile.Simulation.PackedSystem) := rfl

theorem literal_field_labelDecidableEq_type :
    (literal_const_type% @Tile.Simulation.PackedSystem.labelDecidableEq.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PackedSystem.labelDecidableEq.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_PackedSystem with Tile.Simulation.PackedSystem) := rfl

theorem literal_field_system_type :
    (literal_const_type% @Tile.Simulation.PackedSystem.system.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PackedSystem.system.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_PackedSystem with Tile.Simulation.PackedSystem) := rfl

end MW17.Compatibility.Records.Simulation_PackedSystem

#print axioms MW17.Compatibility.Records.Simulation_PackedSystem.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_PackedSystem.literal_constructor_type
#print axioms MW17.Compatibility.Records.Simulation_PackedSystem.literal_field_Label_type
#print axioms MW17.Compatibility.Records.Simulation_PackedSystem.literal_field_labelDecidableEq_type
#print axioms MW17.Compatibility.Records.Simulation_PackedSystem.literal_field_system_type
#print axioms Tile.Simulation.mw17Literal_PackedSystem_equiv
