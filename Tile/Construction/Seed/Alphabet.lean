/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.GlobalInventory.Roles
import Mathlib.Tactic.DeriveFintype

/-!
# Closed carrier for the paper-path Section 4 replacement

The historical global inventory contains 98 glue identities and 102 roles for
the reader, selector, and return/readback fragments.  This module preserves
those carriers as one disjoint summand, adds the chronology-safe read/write
bit carrier as a second named summand, adds the fixed File 4 serial-handoff
kernel as a third named summand, and adds its fixed prepared-fixture masks as a
fourth named summand.

This is a closed, code-independent carrier, not the final platform tile table.
No constructor contains a coordinate, route or word index, target tile id,
tape address, counter width, or stage number.  Later files may add further
named finite summands only by editing this inductive definition and repeating
the whole-inventory cardinality and interaction audit.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Alphabet

open Tile.ATAM

set_option backward.isDefEq.respectTransparency false in
/-- Private labels of the chronology-safe read/write bit atom. -/
inductive ReadWriteGlue where
  | w0a | w0b | w0c
  | w1a | w1b | w1c
  | blockIn
  | complete
  | r0a | r0b
  | r1a | r1b
  | u0 | d0
  | u1 | d1
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Private labels of the fixed one-direction word-handoff kernel.  No label
contains a word index, word length, bit prefix, or assembly history. -/
inductive WordGlue where
  | run0 | run1
  | merge0 | merge1
  | bridge | forkIn
  | armN | armS
  | nTurn | sTurn
  | nLane | sLane
  | start0In | start1In
  | endIn | done
  | seedBond
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- The single private bond identity used inside the prepared word fixture. -/
inductive FixtureGlue where
  | bond
  deriving DecidableEq, Fintype, Repr

/-- One closed glue carrier for the preserved inventory and the new bit atom. -/
inductive Glue where
  | legacy : Tile.Construction.GlobalInventory.GlobalGlue -> Glue
  | readWrite : ReadWriteGlue -> Glue
  | word : WordGlue -> Glue
  | fixture : FixtureGlue -> Glue
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- The eighteen fixed-orientation roles of the read/write bit atom. -/
inductive ReadWriteRole where
  | root0 | rise0 | turn0 | preBlock0
  | root1 | rise1 | turn1 | preBlock1
  | blocker
  | entry
  | return0 | return1
  | branch0 | branch1
  | up0 | down0 | up1 | down1
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- The nineteen fixed-orientation roles of the one-direction word-handoff
kernel.  Fixture/support roles are deliberately not included here. -/
inductive WordRole where
  | out0 | out1
  | wire0 | wire1
  | mergeFrom0 | mergeFrom1 | bridge | fork | seedFork
  | northStep | northTurn | northLane | start0
  | southStep | southTurn | southLane | start1
  | wordEnd | emptyDone
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Fixed local masks for the corrected connected word fixture. -/
inductive FixtureRole where
  | roofStart | roofMid | roofTee | roofEndTee
  | vStraight | vTap | vEnd | vEndTap
  | seedSupport | zLeaf | zSouthTap
  deriving DecidableEq, Fintype, Repr

/-- One closed role carrier for the preserved inventory and the new bit atom. -/
inductive Role where
  | legacy : Tile.Construction.GlobalInventory.Role -> Role
  | readWrite : ReadWriteRole -> Role
  | word : WordRole -> Role
  | fixture : FixtureRole -> Role
  deriving DecidableEq, Fintype, Repr

def embedLegacyGlue : Tile.Construction.GlobalInventory.GlobalGlue -> Glue :=
  Glue.legacy

def embedReadWriteGlue : ReadWriteGlue -> Glue :=
  Glue.readWrite

def embedWordGlue : WordGlue -> Glue :=
  Glue.word

def embedFixtureGlue : FixtureGlue -> Glue :=
  Glue.fixture

def embedLegacyRole : Tile.Construction.GlobalInventory.Role -> Role :=
  Role.legacy

def embedReadWriteRole : ReadWriteRole -> Role :=
  Role.readWrite

def embedWordRole : WordRole -> Role :=
  Role.word

def embedFixtureRole : FixtureRole -> Role :=
  Role.fixture

theorem embedLegacyGlue_injective : Function.Injective embedLegacyGlue := by
  intro first second h
  exact Glue.legacy.inj h

theorem embedReadWriteGlue_injective :
    Function.Injective embedReadWriteGlue := by
  intro first second h
  exact Glue.readWrite.inj h

theorem embedWordGlue_injective : Function.Injective embedWordGlue := by
  intro first second h
  exact Glue.word.inj h

theorem embedFixtureGlue_injective : Function.Injective embedFixtureGlue := by
  intro first second h
  exact Glue.fixture.inj h

theorem embedLegacyRole_injective : Function.Injective embedLegacyRole := by
  intro first second h
  exact Role.legacy.inj h

theorem embedReadWriteRole_injective :
    Function.Injective embedReadWriteRole := by
  intro first second h
  exact Role.readWrite.inj h

theorem embedWordRole_injective : Function.Injective embedWordRole := by
  intro first second h
  exact Role.word.inj h

theorem embedFixtureRole_injective : Function.Injective embedFixtureRole := by
  intro first second h
  exact Role.fixture.inj h

theorem legacyGlue_ne_readWriteGlue
    (legacy : Tile.Construction.GlobalInventory.GlobalGlue) (readWrite : ReadWriteGlue) :
    embedLegacyGlue legacy ≠ embedReadWriteGlue readWrite := by
  simp [embedLegacyGlue, embedReadWriteGlue]

theorem legacyGlue_ne_wordGlue
    (legacy : Tile.Construction.GlobalInventory.GlobalGlue) (word : WordGlue) :
    embedLegacyGlue legacy ≠ embedWordGlue word := by
  simp [embedLegacyGlue, embedWordGlue]

theorem readWriteGlue_ne_wordGlue
    (readWrite : ReadWriteGlue) (word : WordGlue) :
    embedReadWriteGlue readWrite ≠ embedWordGlue word := by
  simp [embedReadWriteGlue, embedWordGlue]

theorem legacyGlue_ne_fixtureGlue
    (legacy : Tile.Construction.GlobalInventory.GlobalGlue) (fixture : FixtureGlue) :
    embedLegacyGlue legacy ≠ embedFixtureGlue fixture := by
  simp [embedLegacyGlue, embedFixtureGlue]

theorem readWriteGlue_ne_fixtureGlue
    (readWrite : ReadWriteGlue) (fixture : FixtureGlue) :
    embedReadWriteGlue readWrite ≠ embedFixtureGlue fixture := by
  simp [embedReadWriteGlue, embedFixtureGlue]

theorem wordGlue_ne_fixtureGlue
    (word : WordGlue) (fixture : FixtureGlue) :
    embedWordGlue word ≠ embedFixtureGlue fixture := by
  simp [embedWordGlue, embedFixtureGlue]

theorem legacyRole_ne_readWriteRole
    (legacy : Tile.Construction.GlobalInventory.Role) (readWrite : ReadWriteRole) :
    embedLegacyRole legacy ≠ embedReadWriteRole readWrite := by
  simp [embedLegacyRole, embedReadWriteRole]

theorem legacyRole_ne_wordRole
    (legacy : Tile.Construction.GlobalInventory.Role) (word : WordRole) :
    embedLegacyRole legacy ≠ embedWordRole word := by
  simp [embedLegacyRole, embedWordRole]

theorem readWriteRole_ne_wordRole
    (readWrite : ReadWriteRole) (word : WordRole) :
    embedReadWriteRole readWrite ≠ embedWordRole word := by
  simp [embedReadWriteRole, embedWordRole]

theorem legacyRole_ne_fixtureRole
    (legacy : Tile.Construction.GlobalInventory.Role) (fixture : FixtureRole) :
    embedLegacyRole legacy ≠ embedFixtureRole fixture := by
  simp [embedLegacyRole, embedFixtureRole]

theorem readWriteRole_ne_fixtureRole
    (readWrite : ReadWriteRole) (fixture : FixtureRole) :
    embedReadWriteRole readWrite ≠ embedFixtureRole fixture := by
  simp [embedReadWriteRole, embedFixtureRole]

theorem wordRole_ne_fixtureRole
    (word : WordRole) (fixture : FixtureRole) :
    embedWordRole word ≠ embedFixtureRole fixture := by
  simp [embedWordRole, embedFixtureRole]

/-- Closed constructor coverage: there is no fifth, implicit glue family. -/
theorem glue_cases (glue : Glue) :
    (∃ legacy, glue = .legacy legacy) ∨
      (∃ readWrite, glue = .readWrite readWrite) ∨
      (∃ word, glue = .word word) ∨
      (∃ fixture, glue = .fixture fixture) := by
  cases glue with
  | legacy legacy => exact Or.inl ⟨legacy, rfl⟩
  | readWrite readWrite => exact Or.inr (Or.inl ⟨readWrite, rfl⟩)
  | word word => exact Or.inr (Or.inr (Or.inl ⟨word, rfl⟩))
  | fixture fixture => exact Or.inr (Or.inr (Or.inr ⟨fixture, rfl⟩))

/-- Closed constructor coverage: there is no fifth, implicit role family. -/
theorem role_cases (role : Role) :
    (∃ legacy, role = .legacy legacy) ∨
      (∃ readWrite, role = .readWrite readWrite) ∨
      (∃ word, role = .word word) ∨
      (∃ fixture, role = .fixture fixture) := by
  cases role with
  | legacy legacy => exact Or.inl ⟨legacy, rfl⟩
  | readWrite readWrite => exact Or.inr (Or.inl ⟨readWrite, rfl⟩)
  | word word => exact Or.inr (Or.inr (Or.inl ⟨word, rfl⟩))
  | fixture fixture => exact Or.inr (Or.inr (Or.inr ⟨fixture, rfl⟩))

theorem readWriteGlue_card : Fintype.card ReadWriteGlue = 16 := by
  decide

theorem wordGlue_card : Fintype.card WordGlue = 17 := by
  decide

theorem fixtureGlue_card : Fintype.card FixtureGlue = 1 := by
  decide

private def glueSumEquiv : Glue ≃ (Tile.Construction.GlobalInventory.GlobalGlue ⊕ ReadWriteGlue ⊕
    WordGlue ⊕ FixtureGlue) where
  toFun
    | .legacy a => .inl a
    | .readWrite a => .inr (.inl a)
    | .word a => .inr (.inr (.inl a))
    | .fixture a => .inr (.inr (.inr (a)))
  invFun
    | .inl a => .legacy a
    | .inr (.inl a) => .readWrite a
    | .inr (.inr (.inl a)) => .word a
    | .inr (.inr (.inr (a))) => .fixture a
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | (a | (a | a))) <;> rfl

theorem glue_card : Fintype.card Glue = 132 := by
  rw [Fintype.card_congr glueSumEquiv]
  simp only [Fintype.card_sum, Tile.Construction.GlobalInventory.card_globalGlue,
    readWriteGlue_card, wordGlue_card, fixtureGlue_card]

theorem readWriteRole_card : Fintype.card ReadWriteRole = 18 := by
  decide

theorem wordRole_card : Fintype.card WordRole = 19 := by
  decide

theorem fixtureRole_card : Fintype.card FixtureRole = 11 := by
  decide

private def roleSumEquiv : Role ≃ (Tile.Construction.GlobalInventory.Role ⊕ ReadWriteRole ⊕
    WordRole ⊕ FixtureRole) where
  toFun
    | .legacy a => .inl a
    | .readWrite a => .inr (.inl a)
    | .word a => .inr (.inr (.inl a))
    | .fixture a => .inr (.inr (.inr (a)))
  invFun
    | .inl a => .legacy a
    | .inr (.inl a) => .readWrite a
    | .inr (.inr (.inl a)) => .word a
    | .inr (.inr (.inr (a))) => .fixture a
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | (a | (a | a))) <;> rfl

theorem role_card : Fintype.card Role = 150 := by
  rw [Fintype.card_congr roleSumEquiv]
  simp only [Fintype.card_sum, Tile.Construction.GlobalInventory.card_role,
    readWriteRole_card, wordRole_card, fixtureRole_card]

/-- Unit-strength aTAM physics shared by both carrier summands. -/
def physics : GluePhysics Glue where
  strength := fun _ => 1

@[simp]
theorem physics_strength (glue : Glue) : physics.strength glue = 1 := rfl

#print axioms glue_cases
#print axioms role_cases
#print axioms glue_card
#print axioms role_card

end Tile.Construction.Seed.Alphabet
