/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact physical fibres at all working-reset forward boundaries and at the
   two genuine reverse merges. All sets are the production source family. -/
module
public import Tile.Section4.Round3.WorkingResetBoundaryRoles
public import Tile.Section4.Round3.WorkingResetEdgeSources

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points reset_path_lengths)
open Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)

private theorem boundary_fibre_of_unique (b : Boundary) (e : Direction 3) (next : ResetRole)
    (hnext : faces next e = some (boundaryLabel b))
    (hunique : ∀ r, faces r e = some (boundaryLabel b) → r = next) :
    family.fibre e (some (boundaryLabel b)) = {faces next} := by
  ext t
  rw [mem_fibre_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl, he⟩
    exact congrArg faces (hunique r he)
  · rintro rfl
    exact ⟨next, rfl, hnext⟩

theorem tailFork_family_fibre :
    family.fibre xp (some (finalLabel .tail)) = {resetFork true} :=
  boundary_fibre_of_unique .tailFork xp (.inr true) rfl tailFork_forward_unique

theorem arrive_family_fibre :
    family.fibre xp (some (finalLabel .west)) = {resetFork false} :=
  boundary_fibre_of_unique .arrive xp (.inr false) rfl arrive_forward_unique

theorem lowerFirst_family_fibre :
    family.fibre zp (some (firstLabel .lowerFirst)) =
      {resetTile .lowerFirst (firstIndex .lowerFirst)} :=
  boundary_fibre_of_unique .lowerFirst zp (.inl ⟨.lowerFirst, firstIndex .lowerFirst⟩)
    (first_receives .lowerFirst) lowerFirst_forward_unique

theorem lowerMiddle_family_fibre :
    family.fibre zp (some (firstLabel .lowerMiddle)) =
      {resetTile .lowerMiddle (firstIndex .lowerMiddle)} :=
  boundary_fibre_of_unique .lowerMiddle zp (.inl ⟨.lowerMiddle, firstIndex .lowerMiddle⟩)
    (first_receives .lowerMiddle) lowerMiddle_forward_unique

theorem westIn_family_fibre :
    family.fibre xp (some (firstLabel .west)) = {resetTile .west (firstIndex .west)} :=
  boundary_fibre_of_unique .westIn xp (.inl ⟨.west, firstIndex .west⟩)
    (first_receives .west) westIn_forward_unique

theorem upper_family_fibre :
    family.fibre zm (some (firstLabel .head)) = {resetTile .head (firstIndex .head)} :=
  boundary_fibre_of_unique .upper zm (.inl ⟨.head, firstIndex .head⟩)
    (first_receives .head) upper_forward_unique

theorem returnEntry_family_fibre_empty :
    family.fibre zp (some returnEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨r, rfl, he⟩ := (mem_fibre_iff zp returnEntry t).mp ht
  exact returnEntry_forward_absent r he

/-- Genuine two-image reverse merge; these images are not replaced by an
unjustified singleton. Their occurrence neighbors must instead be occupied. -/
theorem westIn_reverse_family_fibre :
    family.fibre xm (some (firstLabel .west)) =
      {resetTile .lowerFirst (lastIndex .lowerFirst),
       resetTile .lowerMiddle (lastIndex .lowerMiddle)} := by
  ext t
  rw [mem_fibre_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl, he⟩
    rcases westIn_reverse_source r he with h | h
    · exact Or.inl (congrArg faces h)
    · exact Or.inr (congrArg faces h)
  · rintro (rfl | rfl)
    · exact ⟨.inl ⟨.lowerFirst, lastIndex .lowerFirst⟩, rfl, last_exposes .lowerFirst⟩
    · exact ⟨.inl ⟨.lowerMiddle, lastIndex .lowerMiddle⟩, rfl, last_exposes .lowerMiddle⟩

theorem upper_reverse_family_fibre :
    family.fibre zp (some (firstLabel .head)) = {resetFork true, resetFork false} := by
  ext t
  rw [mem_fibre_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl, he⟩
    rcases upper_reverse_source r he with h | h
    · exact Or.inl (congrArg faces h)
    · exact Or.inr (congrArg faces h)
  · rintro (rfl | rfl)
    · exact ⟨.inr true, rfl, rfl⟩
    · exact ⟨.inr false, rfl, rfl⟩

/-- The physical merge images remain distinct after the family quotient. -/
theorem westIn_reverse_images_distinct :
    resetTile .lowerFirst (lastIndex .lowerFirst) ≠
      resetTile .lowerMiddle (lastIndex .lowerMiddle) := by
  intro h
  let d := WorkingResetGeometry.incomingDir .lowerFirst (lastIndex .lowerFirst)
  have he : resetTile .lowerFirst (lastIndex .lowerFirst) d =
      some (edge .lowerFirst ((lastIndex .lowerFirst).val - 1)) := by
    rw [WorkingResetGeometry.resetTile_incoming]
    have hn : (lastIndex .lowerFirst).val ≠ 0 := by
      simp only [lastIndex, reset_path_lengths]
      decide
    rw [if_neg hn]
  rw [h] at he
  have hp := (resetTile_edge_source .lowerMiddle .lowerFirst (lastIndex .lowerMiddle)
    ((lastIndex .lowerFirst).val - 1) d he).1
  cases hp

theorem upper_reverse_images_distinct : resetFork true ≠ resetFork false := by
  intro h
  have he : boundaryLabel .tailFork = boundaryLabel .arrive :=
    Option.some.inj (congrFun h xp)
  have hb := boundaryLabel_injective he
  cases hb

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.tailFork_family_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.lowerFirst_family_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.westIn_family_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.upper_family_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.returnEntry_family_fibre_empty
#print axioms Tile.Section4.Round3.WorkingResetFibres.westIn_reverse_family_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.upper_reverse_family_fibre
#print axioms Tile.Section4.Round3.WorkingResetFibres.westIn_reverse_images_distinct
#print axioms Tile.Section4.Round3.WorkingResetFibres.upper_reverse_images_distinct
