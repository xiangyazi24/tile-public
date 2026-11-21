/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact physical fibres at all working-reset forward boundaries and at the
   two genuine reverse merges. All sets are the production source family. -/
module
public import Tile.Construction.Reset.WorkingResetBoundaryRoles
public import Tile.Construction.Reset.WorkingResetEdgeSources

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Stitch (ResetPhase points reset_path_lengths)
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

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

end Tile.Construction.Reset.WorkingResetFibres

#print axioms Tile.Construction.Reset.WorkingResetFibres.tailFork_family_fibre
#print axioms Tile.Construction.Reset.WorkingResetFibres.lowerFirst_family_fibre
#print axioms Tile.Construction.Reset.WorkingResetFibres.westIn_family_fibre
#print axioms Tile.Construction.Reset.WorkingResetFibres.upper_family_fibre
#print axioms Tile.Construction.Reset.WorkingResetFibres.returnEntry_family_fibre_empty
