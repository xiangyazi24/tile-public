/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralWestSpelling

@[expose] public section


/-!
The DELAY west chain has one receiver for each entrance or internal edge
within its own keyed family.  The proof decodes the source edge number;
it never searches the generated DELAY stock or distinguishes duplicate
station occurrences.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralWestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralWest

def incomingCode : WestPort → Nat
  | .entrance => 0
  | .edge i => i.val + 1
  | .arrive => 30

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, incomingCode, hi]
  · simp [incoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective incoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

theorem west_fibre_xp (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    (westFamily μ p k).fibre xp (some (label μ p k (incoming i))) =
      {westTile μ p k i} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨j, hj⟩ := Family.mem_stock.mp ht
    change westTile μ p k j = t at hj
    rw [← hj] at hface ⊢
    have hport : incoming j = incoming i := by
      have h := (west_faces μ p k j).1
      rw [h] at hface
      exact congrArg WestLabel.port (Option.some.inj hface)
    have : j = i := incoming_injective hport
    subst j
    simp
  · intro ht
    have ht' : t = westTile μ p k i := by simpa using ht
    subst t
    exact ⟨Family.gen_mem_stock (westFamily μ p k) i,
      (west_faces μ p k i).1⟩

/-- The same singleton survives the finite product over actual driver states.
Distinct states may share a reset key; the proof identifies the physical tile
by its face labels, so it does not require an occurrence index inverse. -/
theorem allWestFamily_fibre_xp (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    allWestFamily.fibre xp
        (some (label μ p (keyOf s) (incoming i))) =
      {westTile μ p (keyOf s) i} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨⟨⟨⟨μ', p', s'⟩, hcontinue⟩, j⟩, htile⟩ :=
      Family.mem_stock.mp ht
    change westTile μ' p' (keyOf s') j = t at htile
    rw [← htile] at hface ⊢
    rw [(west_faces μ' p' (keyOf s') j).1] at hface
    have hlabel := Option.some.inj hface
    have hμ : μ' = μ := congrArg WestLabel.mode hlabel
    have hp : p' = p := congrArg WestLabel.parity hlabel
    have hk : keyOf s' = keyOf s := congrArg WestLabel.key hlabel
    have hj : j = i := incoming_injective (congrArg WestLabel.port hlabel)
    subst μ'; subst p'; subst j
    rw [hk]
    simp
  · intro ht
    have ht' : t = westTile μ p (keyOf s) i := by simpa using ht
    subst t
    have hstock := Family.gen_mem_stock allWestFamily
      (⟨(μ, p, s), hs⟩, i)
    exact ⟨hstock, (west_faces μ p (keyOf s) i).1⟩

end Tile.Section4.U4.DelayStructuralWestReceivers

#check Tile.Section4.U4.DelayStructuralWestReceivers.allWestFamily_fibre_xp
#print axioms Tile.Section4.U4.DelayStructuralWestReceivers.allWestFamily_fibre_xp
