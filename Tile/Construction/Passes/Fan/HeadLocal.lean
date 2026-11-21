/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadFibre

@[expose] public section


/-! Source local-step facts for the straight FAN head sections. The two
continuing forks are handled separately because their side gates remain
pending. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadLocal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.HeadBays
open Tile.Construction.Passes.Fan.HeadSegments
open Tile.Construction.Passes.Fan.HeadFibre

private theorem forkBay_some_point (q : Pt) (k : Bay)
    (h : forkBay (-1) q = some k) :
    q = (-1,18,-1) ∨ q = (-1,18,-22) ∨ q = (-1,18,-43) := by
  unfold forkBay at h
  split_ifs at h with h0 h1 h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- The only fork indices in the head source are 49, 92, and the terminal
135. Thus every live nonfork edge uses the serial tile without a gate override. -/
theorem head_fork_none (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    forkBay (-1) (point (headPoints (-1)) i) = none := by
  cases hb : forkBay (-1) (point (headPoints (-1)) i) with
  | none => rfl
  | some k =>
    rcases forkBay_some_point _ k hb with hpoint | hpoint | hpoint
    · have heq : i = bayForkIndex 0 := by
        apply headPosition_injective
        simp [headPosition,hpoint,(bay_source_point 0).1]
      exact False.elim (hfork.1 (by simpa [bayForkIndex,bayForkNat] using congrArg Fin.val heq))
    · have heq : i = bayForkIndex 1 := by
        apply headPosition_injective
        simp [headPosition,hpoint,(bay_source_point 1).1]
      exact False.elim (hfork.2 (by simpa [bayForkIndex,bayForkNat] using congrArg Fin.val heq))
    · have heq : i = bayForkIndex 2 := by
        apply headPosition_injective
        simp [headPosition,hpoint,(bay_source_point 2).1]
      have hv := congrArg Fin.val heq
      simp [bayForkIndex,bayForkNat] at hv
      have hlen := headPoints_length
      omega

def headPriorPosition (i : Fin (headPoints (-1)).length) : Position 3 :=
  if h : i.val = 0 then pos (-1) 8 5
  else headPosition ⟨i.val - 1, by omega⟩

/-- The incoming source face points to the entry parent at index zero and
to the preceding head cell thereafter. -/
theorem head_prior_neighbor (i : Fin (headPoints (-1)).length) :
    nbr (headPosition i)
      (toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i)) = headPriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by rw [headPoints_length]; decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (headPoints (-1)).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (headPoints (-1)).length := by
      dsimp [j]
      omega
    have hnext : headNext j hj = i := Fin.ext (by dsimp [headNext,j]; omega)
    have hprior : prior (headPoints (-1)) (-1,8,5) i =
        point (headPoints (-1)) j := by
      simp [prior,hz,j]
    have hrev := head_reverse j hj
    rw [hnext] at hrev
    have hstep := head_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (headPosition j) (headDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [headPriorPosition,hz,j] using hback

theorem head_prior_occupied (i : Fin (headPoints (-1)).length) :
    nbr (headPosition i)
      (toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i)) ∈ headOccupied i := by
  rw [head_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [headPriorPosition,hz,headOccupied]
  · let j : Fin (headPoints (-1)).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : headPosition j ∈
        (Finset.range i.val).image headPositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [headPositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [headPriorPosition,hz,j] using hmem)

/-- A head edge cannot reverse into its predecessor: that would revisit a
cell of the source polyline, contrary to its waypoint-segment no-repeat proof. -/
theorem head_forward_ne_prior (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    headDirection i hi ≠
      toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i) := by
  intro he
  have hnext := head_neighbor i hi
  have hprev := head_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : headPosition (headNext i hi) = pos (-1) 8 5 := by
      simpa [headPriorPosition,hz] using hprev
    exact head_parent_fresh (by
      have hpt : point (headPoints (-1)) (headNext i hi) = ((-1,8,5) : Pt) :=
        ptPos_injective (by simpa only [headPosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (headNext i hi).isLt)
  · let j : Fin (headPoints (-1)).length := ⟨i.val - 1, by omega⟩
    have heq : headPosition (headNext i hi) = headPosition j := by
      simpa [headPriorPosition,hz,j] using hprev
    have hidx := headPosition_injective (headNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [headNext,j] at hv
    omega

#print axioms head_fork_none
#print axioms head_forward_ne_prior

end Tile.Construction.Passes.Fan.HeadLocal
