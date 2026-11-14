/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Symbolic provenance of non-edge labels in the actual working-reset source. -/
module
public import Tile.Section4.Round3.WorkingResetBoundaryLabels
public import Tile.Section4.Round3.P5TWorkingResetGeometryCompat

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points reset_path_lengths)
open Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.Section4.Round3.WorkingResetGeometry (incomingDir)

theorem points_pos (p : ResetPhase) : 0 < (points p).length := by
  rw [reset_path_lengths]
  cases p <;> decide

def firstIndex (p : ResetPhase) : Fin (points p).length := ⟨0, points_pos p⟩
def lastIndex (p : ResetPhase) : Fin (points p).length :=
  ⟨(points p).length - 1, by have := points_pos p; omega⟩

/-- Every boundary occurrence in a serial role is at a true phase endpoint.
The incoming-first priority of resetTile is preserved in the proof. -/
theorem resetTile_boundary_source
    (p : ResetPhase) (i : Fin (points p).length) (b : Boundary) (d : Direction 3)
    (h : resetTile p i d = some (boundaryLabel b)) :
    (i = firstIndex p ∧ firstBoundary p = b ∧ d = incomingDir p i) ∨
    (i = lastIndex p ∧ finalBoundary p = b ∧ d = finalDirection p) := by
  change (if d = incomingDir p i then
      some (if i.val = 0 then firstLabel p else edge p (i.val - 1))
    else if hn : i.val + 1 < (points p).length then
      if d = Q6StructuralNativeReturn.toward ((points p)[i.val]) ((points p)[i.val + 1]'hn)
        then some (edge p i.val) else none
    else if d = finalDirection p then some (finalLabel p) else none) = _ at h
  by_cases hd : d = incomingDir p i
  · rw [if_pos hd] at h
    by_cases hi : i.val = 0
    · rw [if_pos hi] at h
      exact Or.inl ⟨Fin.ext hi, (firstLabel_eq_boundary_iff p b).mp (Option.some.inj h), hd⟩
    · rw [if_neg hi] at h
      exact False.elim (boundaryLabel_ne_edge b p _ (Option.some.inj h).symm)
  · rw [if_neg hd] at h
    by_cases hn : i.val + 1 < (points p).length
    · rw [dif_pos hn] at h
      split_ifs at h
      · exact False.elim (boundaryLabel_ne_edge b p _ (Option.some.inj h).symm)
    · rw [dif_neg hn] at h
      split_ifs at h with hout
      · refine Or.inr ⟨Fin.ext ?_, (finalLabel_eq_boundary_iff p b).mp (Option.some.inj h), hout⟩
        have := i.isLt
        change i.val = (points p).length - 1
        omega

/-- Exact three labeled faces of either actual reset fork. -/
theorem resetFork_boundary_source (first : Bool) (d : Direction 3) (b : Boundary)
    (h : resetFork first d = some (boundaryLabel b)) :
    (d = Q6StructuralReturn.xp ∧ b = if first then .tailFork else .arrive) ∨
    (d = Q6StructuralReturn.zm ∧ b = if first then .lowerFirst else .lowerMiddle) ∨
    (d = Q6StructuralReturn.zp ∧ b = .upper) := by
  have hf : resetFork first d =
      if d = Q6StructuralReturn.xp then
        some (boundaryLabel (if first then .tailFork else .arrive))
      else if d = Q6StructuralReturn.zm then
        some (boundaryLabel (if first then .lowerFirst else .lowerMiddle))
      else if d = Q6StructuralReturn.zp then some (boundaryLabel .upper) else none := by
    cases first <;> rfl
  rw [hf] at h
  by_cases hx : d = Q6StructuralReturn.xp
  · rw [if_pos hx] at h
    exact Or.inl ⟨hx, (boundaryLabel_injective (Option.some.inj h)).symm⟩
  · rw [if_neg hx] at h
    by_cases hz : d = Q6StructuralReturn.zm
    · rw [if_pos hz] at h
      exact Or.inr (Or.inl ⟨hz, (boundaryLabel_injective (Option.some.inj h)).symm⟩)
    · rw [if_neg hz] at h
      by_cases hu : d = Q6StructuralReturn.zp
      · rw [if_pos hu] at h
        exact Or.inr (Or.inr ⟨hu, (boundaryLabel_injective (Option.some.inj h)).symm⟩)
      · rw [if_neg hu] at h
        cases h

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.resetTile_boundary_source
#print axioms Tile.Section4.Round3.WorkingResetFibres.resetFork_boundary_source
