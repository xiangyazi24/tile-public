/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Schema
import Tile.ATAM.Glue
import Tile.Model.Dynamics
import Tile.Model.Interaction

set_option autoImplicit false

/-! Literal frozen schemas from 7b72466: GluePhysics, Dynamics, InteractionLaw.
Only the self type in each literal constructor/projection schema is native.
No dependency on an unverified generic record is introduced. -/
namespace MW17.Compatibility
open Lean
universe u

run_cmd assertLiteralRecordSchema ``Tile.ATAM.GluePhysics 1 [.default] [`strength] [[.default]]

theorem gluePhysics_carrier_type :
    (literal_const_type% @Tile.ATAM.GluePhysics.{u}) =
      ((Label : Type u) → Type u) := rfl

theorem gluePhysics_constructor_type :
    (literal_const_type% @Tile.ATAM.GluePhysics.mk.{u}) =
      ({Label : Type u} → (Label → ℕ) → Tile.ATAM.GluePhysics Label) := rfl

theorem gluePhysics_strength_type :
    (literal_const_type% @Tile.ATAM.GluePhysics.strength.{u}) =
      ({Label : Type u} → Tile.ATAM.GluePhysics Label → Label → ℕ) := rfl

theorem gluePhysics_beta {Label : Type u} (f : Label → ℕ) :
    (Tile.ATAM.GluePhysics.mk f).strength = f := rfl

theorem gluePhysics_eta {Label : Type u} (g : Tile.ATAM.GluePhysics Label) :
    Tile.ATAM.GluePhysics.mk g.strength = g := by cases g; rfl

run_cmd assertLiteralRecordSchema ``Tile.Model.Dynamics 1 [.default] [`step] [[.default, .default]]

theorem dynamics_carrier_type :
    (literal_const_type% @Tile.Model.Dynamics.{u}) =
      ((State : Type u) → Type u) := rfl

theorem dynamics_constructor_type :
    (literal_const_type% @Tile.Model.Dynamics.mk.{u}) =
      ({State : Type u} → (State → State → Prop) → Tile.Model.Dynamics State) := rfl

theorem dynamics_step_type :
    (literal_const_type% @Tile.Model.Dynamics.step.{u}) =
      ({State : Type u} → Tile.Model.Dynamics State → State → State → Prop) := rfl

theorem dynamics_beta {State : Type u} (f : State → State → Prop) :
    (Tile.Model.Dynamics.mk f).step = f := rfl

theorem dynamics_eta {State : Type u} (g : Tile.Model.Dynamics State) :
    Tile.Model.Dynamics.mk g.step = g := by cases g; rfl

run_cmd assertLiteralRecordSchema ``Tile.Model.InteractionLaw 1 [.default] [`strength, `symmetric]
            [[.default, .default], [.default, .default]]

theorem interactionLaw_carrier_type :
    (literal_const_type% @Tile.Model.InteractionLaw.{u}) =
      ((PortState : Type u) → Type u) := rfl

theorem interactionLaw_constructor_type :
    (literal_const_type% @Tile.Model.InteractionLaw.mk.{u}) =
      ({PortState : Type u} → (strength : PortState → PortState → ℕ) →
        (∀ a b, strength a b = strength b a) → Tile.Model.InteractionLaw PortState) := rfl

theorem interactionLaw_strength_type :
    (literal_const_type% @Tile.Model.InteractionLaw.strength.{u}) =
      ({PortState : Type u} → Tile.Model.InteractionLaw PortState →
        PortState → PortState → ℕ) := rfl

theorem interactionLaw_symmetric_type :
    (literal_const_type% @Tile.Model.InteractionLaw.symmetric.{u}) =
      ({PortState : Type u} → (law : Tile.Model.InteractionLaw PortState) →
        ∀ a b, law.strength a b = law.strength b a) := rfl

theorem interactionLaw_strength_beta {PortState : Type u}
    (strength : PortState → PortState → ℕ)
    (symmetric : ∀ a b, strength a b = strength b a) :
    (Tile.Model.InteractionLaw.mk strength symmetric).strength = strength := rfl

theorem interactionLaw_symmetric_beta {PortState : Type u}
    (strength : PortState → PortState → ℕ)
    (symmetric : ∀ a b, strength a b = strength b a) :
    (Tile.Model.InteractionLaw.mk strength symmetric).symmetric = symmetric := rfl

theorem interactionLaw_eta {PortState : Type u} (law : Tile.Model.InteractionLaw PortState) :
    Tile.Model.InteractionLaw.mk law.strength law.symmetric = law := by cases law; rfl

end MW17.Compatibility

#print axioms MW17.Compatibility.gluePhysics_carrier_type
#print axioms MW17.Compatibility.gluePhysics_constructor_type
#print axioms MW17.Compatibility.gluePhysics_strength_type
#print axioms MW17.Compatibility.gluePhysics_beta
#print axioms MW17.Compatibility.gluePhysics_eta
#print axioms MW17.Compatibility.dynamics_carrier_type
#print axioms MW17.Compatibility.dynamics_constructor_type
#print axioms MW17.Compatibility.dynamics_step_type
#print axioms MW17.Compatibility.dynamics_beta
#print axioms MW17.Compatibility.dynamics_eta
#print axioms MW17.Compatibility.interactionLaw_carrier_type
#print axioms MW17.Compatibility.interactionLaw_constructor_type
#print axioms MW17.Compatibility.interactionLaw_strength_type
#print axioms MW17.Compatibility.interactionLaw_symmetric_type
#print axioms MW17.Compatibility.interactionLaw_strength_beta
#print axioms MW17.Compatibility.interactionLaw_symmetric_beta
#print axioms MW17.Compatibility.interactionLaw_eta
