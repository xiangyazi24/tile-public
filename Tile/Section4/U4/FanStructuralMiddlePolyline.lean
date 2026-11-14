/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralHeadSegments

@[expose] public section


/-! Waypoint-level adjacency and distinctness for the source middle lower path. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralMiddlePolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralHeadPolyline
open Tile.Section4.U4.FanStructuralHeadSegments (ptPos_injective)
open Tile.Section4.Round3.Q6StructuralPolylineAdjacency

def middleNext (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    Fin (lowerPoints false 31).length := ⟨i.val + 1,hi⟩

def middleDirection (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) : Direction 3 :=
  toward (point (lowerPoints false 31) i)
    (point (lowerPoints false 31) (middleNext i hi))

def middlePosition (i : Fin (lowerPoints false 31).length) : Position 3 :=
  let q := point (lowerPoints false 31) i
  pos q.1 q.2.1 q.2.2

def middlePositionNat (k : Nat) : Position 3 :=
  if h : k < (lowerPoints false 31).length then middlePosition ⟨k,h⟩
  else pos 0 0 0

def middleOccupied (i : Fin (lowerPoints false 31).length) : Finset (Position 3) :=
  insert (pos 31 8 5) ((Finset.range i.val).image middlePositionNat)

def middleSegments : List (Pt × Pt) :=
  (lowerCorners false 31).zip (lowerCorners false 31).tail

theorem middle_goodSegments : GoodSegments middleSegments := by decide +kernel

theorem middleSegments_first :
    middleSegments.head? = some (((31,8,4) : Pt),((31,9,4) : Pt)) := by decide +kernel

theorem middle_flatMap_head :
    (middleSegments.flatMap (fun ab =>
      Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)).head? =
      some ((31,9,4) : Pt) := by decide +kernel

theorem middle_first_link : Link ((31,8,4) : Pt) ((31,9,4) : Pt) := by decide +kernel

theorem middlePoints_eq_segments :
    lowerPoints false 31 = [((31,8,4) : Pt)] ++
      middleSegments.flatMap (fun ab =>
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2) := by
  rw [lowerPoints]
  change polyline (lowerCorners false 31) = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

theorem middle_chain : Chain (lowerPoints false 31) := by
  let ys := middleSegments.flatMap (fun ab =>
    Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ middle_goodSegments
  have hjoin : ∀ q r, ([((31,8,4) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((31,8,4) : Pt) := by simpa using hq.symm
    have hr' : r = ((31,9,4) : Pt) := by
      rw [show ys.head? = some ((31,9,4) : Pt) from middle_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact middle_first_link
  have hc := chain_append [((31,8,4) : Pt)] ys (by trivial) hys hjoin
  simpa only [middlePoints_eq_segments] using hc

theorem middle_segment_nodup :
    ∀ ab ∈ middleSegments,
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2).Nodup := by
  decide +kernel

theorem middle_segment_pairwise :
    middleSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment cd.1 cd.2)) := by
  have h : middleSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2,
        q ∉ Tile.Section4.Round3.Q6StructuralGuide.axisSegment cd.1 cd.2) := by
    decide +kernel
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem middle_first_fresh :
    ∀ ab ∈ middleSegments,
      ((31,8,4) : Pt) ∉
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2 := by
  decide +kernel

theorem middlePoints_nodup : (lowerPoints false 31).Nodup := by
  rw [middlePoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((31,8,4) : Pt) ∉ middleSegments.flatMap
        (fun ab => Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2) ∧
      (middleSegments.flatMap
        (fun ab => Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (middle_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨middle_segment_nodup, middle_segment_pairwise⟩⟩)

theorem middle_point_x_ge (q : Pt) (hq : q ∈ lowerPoints false 31) :
    30 ≤ q.1 := by
  rw [middlePoints_eq_segments] at hq
  rcases List.mem_append.mp hq with hfirst | hseg
  · simp at hfirst
    simp [hfirst]
  · obtain ⟨ab,hab,hmem⟩ := List.mem_flatMap.mp hseg
    have hb : ∀ ab ∈ middleSegments, ∀ q ∈
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2,
        30 ≤ q.1 := by decide +kernel
    exact hb ab hab q hmem

theorem middlePosition_injective
    (i j : Fin (lowerPoints false 31).length)
    (h : middlePosition i = middlePosition j) : i = j := by
  have hp : point (lowerPoints false 31) i = point (lowerPoints false 31) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff middlePoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem middle_parent_fresh :
    ((31,8,5) : Pt) ∉ lowerPoints false 31 := by
  rw [middlePoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ middleSegments,
        ((31,8,5) : Pt) ∉
          Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2 := by decide +kernel
    exact (hfresh ab hab) hseg

theorem middle_reverse (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    toward (point (lowerPoints false 31) (middleNext i hi))
      (point (lowerPoints false 31) i) = (middleDirection i hi).opposite := by
  have hlink := chain_indexed (lowerPoints false 31) middle_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (lowerPoints false 31) (middleNext i hi))
      (point (lowerPoints false 31) i) =
    (Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) (middleNext i hi))).opposite at hrev
  simpa only [middleDirection, toward_eq] using hrev

theorem middle_neighbor (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    nbr (middlePosition i) (middleDirection i hi) =
      middlePosition (middleNext i hi) := by
  have hlink := chain_indexed (lowerPoints false 31) middle_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (middlePosition i)
    (Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) (middleNext i hi))) =
    middlePosition (middleNext i hi) at hg
  simpa only [middleDirection, toward_eq] using hg

theorem middle_next_vacant (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middlePosition (middleNext i hi) ∉ middleOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (lowerPoints false 31) (middleNext i hi) = ((31,8,5) : Pt) :=
      ptPos_injective (by simpa only [middlePosition] using hparent)
    exact middle_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (middleNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (lowerPoints false 31).length := by omega
    have hpos : middlePosition ⟨j,hjb⟩ = middlePosition (middleNext i hi) := by
      simpa only [middlePositionNat, dif_pos hjb] using he
    have hidx := middlePosition_injective ⟨j,hjb⟩ (middleNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [middleNext, Fin.val_mk] at hv
    omega

def middlePriorPosition (i : Fin (lowerPoints false 31).length) : Position 3 :=
  if h : i.val = 0 then pos 31 8 5
  else middlePosition ⟨i.val - 1, by omega⟩

theorem middle_prior_neighbor (i : Fin (lowerPoints false 31).length) :
    nbr (middlePosition i)
      (toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i)) = middlePriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (lowerPoints false 31).length := by
      dsimp [j]
      omega
    have hnext : middleNext j hj = i := Fin.ext (by dsimp [middleNext,j]; omega)
    have hprior : prior (lowerPoints false 31) (31,8,5) i =
        point (lowerPoints false 31) j := by
      simp [prior,hz,j]
    have hrev := middle_reverse j hj
    rw [hnext] at hrev
    have hstep := middle_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (middlePosition j) (middleDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [middlePriorPosition,hz,j] using hback

theorem middle_prior_occupied (i : Fin (lowerPoints false 31).length) :
    nbr (middlePosition i)
      (toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i)) ∈ middleOccupied i := by
  rw [middle_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [middlePriorPosition,hz,middleOccupied]
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : middlePosition j ∈
        (Finset.range i.val).image middlePositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [middlePositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [middlePriorPosition,hz,j] using hmem)

theorem middle_forward_ne_prior (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middleDirection i hi ≠
      toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i) := by
  intro he
  have hnext := middle_neighbor i hi
  have hprev := middle_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : middlePosition (middleNext i hi) = pos 31 8 5 := by
      simpa [middlePriorPosition,hz] using hprev
    exact middle_parent_fresh (by
      have hpt : point (lowerPoints false 31) (middleNext i hi) = ((31,8,5) : Pt) :=
        ptPos_injective (by simpa only [middlePosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (middleNext i hi).isLt)
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have heq : middlePosition (middleNext i hi) = middlePosition j := by
      simpa [middlePriorPosition,hz,j] using hprev
    have hidx := middlePosition_injective (middleNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [middleNext,j] at hv
    omega

#print axioms middle_chain
#print axioms middlePoints_nodup
#print axioms middle_next_vacant
#print axioms middle_forward_ne_prior

end Tile.Section4.U4.FanStructuralMiddlePolyline
