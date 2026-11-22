/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.SelectClassifierSourceWrite

@[expose] public section


/-! The paper's four named semantic TAKE pairs and its narrowed store test. -/
set_option autoImplicit false

namespace Tile.Construction.Take.Prime

open Tile.ATAM
open Tile.Construction.Native.CommonSelectSourceDecoder
open Tile.Construction.Select.Select (zp)

/-- Exactly the four source-state-name pairs in the repaired TAKE contract. -/
def SemTake (s t : StateName) : Prop :=
  (s = .q 0 ∧ t = .q 2282) ∨
  (s = .q 1 ∧ t = .q 1046) ∨
  (s = .q 1666 ∧ t = .q 2282) ∨
  (s = .q 2357 ∧ t = .q 1046)

/-- Inspect one shared semantic pair on the upward even read-zero/write-one
store face. The station index is geometric and does not enter the label. -/
def TakePrime (i : Fin 4) (_k : Nat) (τ : TileType 3 (GluePort String)) : Prop :=
  ∃ s t : StateName, SemTake s t ∧
    τ zp = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
      (storeLabel i .e true s t))

/-- Every narrowed TAKE still satisfies the old broad written-one test. -/
theorem takePrime_sourceWrite (i : Fin 4) (k : Nat)
    (τ : TileType 3 (GluePort String)) :
    TakePrime i k τ → SourceWrite i true τ := by
  rintro ⟨s, t, _, h⟩
  exact ⟨.e, s, t, h⟩

/-- Written-bit separation excludes the broad written-zero column. -/
theorem takePrime_not_sourceWrite_false (i : Fin 4) (k : Nat)
    (τ : TileType 3 (GluePort String)) :
    TakePrime i k τ → ¬ SourceWrite i false τ := by
  intro h
  exact sourceWrite_not_both i τ (takePrime_sourceWrite i k τ h)

/-- The unchanged native PASS test is disjoint from the narrowed TAKE test. -/
theorem takePrime_not_pass (i : Fin 4) (k : Nat)
    (τ : TileType 3 (GluePort String)) :
    TakePrime i k τ → ¬ IsPass i k τ :=
  takePrime_not_sourceWrite_false i k τ

#check (SemTake : StateName → StateName → Prop)
#check (TakePrime : Fin 4 → Nat → TileType 3 (GluePort String) → Prop)
#check (takePrime_sourceWrite : ∀ (i : Fin 4) (k : Nat)
  (τ : TileType 3 (GluePort String)), TakePrime i k τ → SourceWrite i true τ)
#print axioms SemTake
#print axioms TakePrime
#print axioms takePrime_sourceWrite
#print axioms takePrime_not_sourceWrite_false
#print axioms takePrime_not_pass

end Tile.Construction.Take.Prime
