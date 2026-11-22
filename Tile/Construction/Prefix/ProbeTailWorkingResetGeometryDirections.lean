/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

@[expose] public section


/-! Symbolic input/output directions of the actual working-reset source
paths. Only five final outward steps are closed endpoint checks. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.WorkingReset (producer finalDirection)
open Tile.Construction.Prefix.PolylineAdjacency
open Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

private theorem middle_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val+1]'(by simp <;> omega) = xs[i.val] := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt]

private theorem previous_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val]'(by simp <;> omega) =
      if h : i.val = 0 then a else xs[i.val-1]'(by omega) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Fin.val_mk, dif_neg (Nat.succ_ne_zero j), Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_append_left (show j < xs.length by omega)]

private theorem next_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = xs[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

private theorem final_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : ¬ i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = z := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val + 1 - xs.length = 0 := by omega
  simp only [he, List.getElem_cons_zero]

private theorem points_length_pos (p : ResetPhase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

/-- Each last source point is adjacent to its declared outward direction. -/
private theorem final_toward (p : ResetPhase) :
    toward ((points p)[(points p).length-1]'(by
      have := points_length_pos p; omega)) (exitPoint p) = finalDirection p := by
  cases p <;> rfl

/-- Every internal edge reverses its direction at the next source point. -/
theorem internal_toward_opposite (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val + 1 < (points p).length) :
    (toward ((points p)[i.val]) ((points p)[i.val+1]'hi)).opposite =
      toward ((points p)[i.val+1]'hi) ((points p)[i.val]) := by
  have h := chain_indexed (producer p :: (points p ++ [exitPoint p]))
    (extended_chain p) (i.val+1) (by simp <;> omega)
  rw [middle_get, next_get _ _ _ i hi] at h
  exact h.2.2.2.symm

/-- Exact source input direction. -/
def incomingDir (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  toward ((points p)[i.val])
    (if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega))

/-- Exact source output direction, including the five final seams. -/
def outgoingDir (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  if h : i.val+1 < (points p).length then
    toward ((points p)[i.val]) ((points p)[i.val+1]'h)
  else finalDirection p

/-- No source input hides an outgoing port, for any symbolic phase index. -/
theorem incoming_ne_outgoing (p : ResetPhase) (i : Fin (points p).length) :
    incomingDir p i ≠ outgoingDir p i := by
  have hc := Tile.Construction.Prefix.ProbeTailSealGeometry.chain_no_backtrack
    (producer p :: (points p ++ [exitPoint p]))
    (extended_nodup p) (extended_chain p) i.val (by simp <;> omega)
  rw [middle_get, previous_get] at hc
  by_cases hi : i.val+1 < (points p).length
  · rw [next_get _ _ _ i hi] at hc
    simpa only [incomingDir, outgoingDir, dif_pos hi] using hc
  · rw [final_get _ _ _ i hi] at hc
    have hj : i.val = (points p).length-1 := by omega
    have hout : toward ((points p)[i.val]) (exitPoint p) = finalDirection p := by
      simpa only [hj] using final_toward p
    rw [hout] at hc
    simpa only [incomingDir, outgoingDir, dif_neg hi] using hc

end Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections
#print axioms
    Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.internal_toward_opposite
#print axioms Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incoming_ne_outgoing
