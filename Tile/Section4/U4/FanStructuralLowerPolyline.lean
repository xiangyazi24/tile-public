/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralHeadSegments

@[expose] public section


/-! Waypoint-level adjacency and distinctness for the source first lower path. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralLowerPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralHeadPolyline
open Tile.Section4.U4.FanStructuralHeadSegments (ptPos_injective)
open Tile.Section4.Round3.Q6StructuralPolylineAdjacency

def lowerNext (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    Fin (lowerPoints true 31).length := ⟨i.val + 1,hi⟩

def lowerDirection (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) : Direction 3 :=
  toward (point (lowerPoints true 31) i)
    (point (lowerPoints true 31) (lowerNext i hi))

def lowerPosition (i : Fin (lowerPoints true 31).length) : Position 3 :=
  let q := point (lowerPoints true 31) i
  pos q.1 q.2.1 q.2.2

def lowerPositionNat (k : Nat) : Position 3 :=
  if h : k < (lowerPoints true 31).length then lowerPosition ⟨k,h⟩
  else pos 0 0 0

def lowerOccupied (i : Fin (lowerPoints true 31).length) : Finset (Position 3) :=
  insert (pos 31 8 5) ((Finset.range i.val).image lowerPositionNat)

def lowerSegments : List (Pt × Pt) :=
  (lowerCorners true 31).zip (lowerCorners true 31).tail

theorem lower_goodSegments : GoodSegments lowerSegments := by decide +kernel

theorem lowerSegments_first :
    lowerSegments.head? = some (((31,8,4) : Pt),((31,9,4) : Pt)) := by decide +kernel

theorem lower_flatMap_head :
    (lowerSegments.flatMap (fun ab =>
      Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)).head? =
      some ((31,9,4) : Pt) := by decide +kernel

theorem lower_first_link : Link ((31,8,4) : Pt) ((31,9,4) : Pt) := by decide +kernel

theorem lowerPoints_eq_segments :
    lowerPoints true 31 = [((31,8,4) : Pt)] ++
      lowerSegments.flatMap (fun ab =>
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2) := by
  rw [lowerPoints]
  change polyline (lowerCorners true 31) = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

theorem lower_chain : Chain (lowerPoints true 31) := by
  let ys := lowerSegments.flatMap (fun ab =>
    Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ lower_goodSegments
  have hjoin : ∀ q r, ([((31,8,4) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((31,8,4) : Pt) := by simpa using hq.symm
    have hr' : r = ((31,9,4) : Pt) := by
      rw [show ys.head? = some ((31,9,4) : Pt) from lower_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact lower_first_link
  have hc := chain_append [((31,8,4) : Pt)] ys (by trivial) hys hjoin
  simpa only [lowerPoints_eq_segments] using hc

theorem lower_segment_nodup :
    ∀ ab ∈ lowerSegments,
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2).Nodup := by
  decide +kernel

theorem lower_segment_pairwise :
    lowerSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment cd.1 cd.2)) := by
  have h : lowerSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2,
        q ∉ Tile.Section4.Round3.Q6StructuralGuide.axisSegment cd.1 cd.2) := by
    decide +kernel
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem lower_first_fresh :
    ∀ ab ∈ lowerSegments,
      ((31,8,4) : Pt) ∉
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2 := by
  decide +kernel

theorem lowerPoints_nodup : (lowerPoints true 31).Nodup := by
  rw [lowerPoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((31,8,4) : Pt) ∉ lowerSegments.flatMap
        (fun ab => Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2) ∧
      (lowerSegments.flatMap
        (fun ab => Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (lower_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨lower_segment_nodup, lower_segment_pairwise⟩⟩)

theorem lower_point_x_ge (q : Pt) (hq : q ∈ lowerPoints true 31) :
    30 ≤ q.1 := by
  rw [lowerPoints_eq_segments] at hq
  rcases List.mem_append.mp hq with hfirst | hseg
  · simp at hfirst
    simp [hfirst]
  · obtain ⟨ab,hab,hmem⟩ := List.mem_flatMap.mp hseg
    have hb : ∀ ab ∈ lowerSegments, ∀ q ∈
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2,
        30 ≤ q.1 := by decide +kernel
    exact hb ab hab q hmem

theorem lowerPosition_injective
    (i j : Fin (lowerPoints true 31).length)
    (h : lowerPosition i = lowerPosition j) : i = j := by
  have hp : point (lowerPoints true 31) i = point (lowerPoints true 31) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff lowerPoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem lower_parent_fresh :
    ((31,8,5) : Pt) ∉ lowerPoints true 31 := by
  rw [lowerPoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ lowerSegments,
        ((31,8,5) : Pt) ∉
          Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2 := by decide +kernel
    exact (hfresh ab hab) hseg

theorem lower_reverse (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    toward (point (lowerPoints true 31) (lowerNext i hi))
      (point (lowerPoints true 31) i) = (lowerDirection i hi).opposite := by
  have hlink := chain_indexed (lowerPoints true 31) lower_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (lowerPoints true 31) (lowerNext i hi))
      (point (lowerPoints true 31) i) =
    (Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) (lowerNext i hi))).opposite at hrev
  simpa only [lowerDirection, toward_eq] using hrev

theorem lower_neighbor (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    nbr (lowerPosition i) (lowerDirection i hi) =
      lowerPosition (lowerNext i hi) := by
  have hlink := chain_indexed (lowerPoints true 31) lower_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (lowerPosition i)
    (Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) (lowerNext i hi))) =
    lowerPosition (lowerNext i hi) at hg
  simpa only [lowerDirection, toward_eq] using hg

theorem lower_next_vacant (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerPosition (lowerNext i hi) ∉ lowerOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (lowerPoints true 31) (lowerNext i hi) = ((31,8,5) : Pt) :=
      ptPos_injective (by simpa only [lowerPosition] using hparent)
    exact lower_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (lowerNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (lowerPoints true 31).length := by omega
    have hpos : lowerPosition ⟨j,hjb⟩ = lowerPosition (lowerNext i hi) := by
      simpa only [lowerPositionNat, dif_pos hjb] using he
    have hidx := lowerPosition_injective ⟨j,hjb⟩ (lowerNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [lowerNext, Fin.val_mk] at hv
    omega

def lowerPriorPosition (i : Fin (lowerPoints true 31).length) : Position 3 :=
  if h : i.val = 0 then pos 31 8 5
  else lowerPosition ⟨i.val - 1, by omega⟩

theorem lower_prior_neighbor (i : Fin (lowerPoints true 31).length) :
    nbr (lowerPosition i)
      (toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i)) = lowerPriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (lowerPoints true 31).length := by
      dsimp [j]
      omega
    have hnext : lowerNext j hj = i := Fin.ext (by dsimp [lowerNext,j]; omega)
    have hprior : prior (lowerPoints true 31) (31,8,5) i =
        point (lowerPoints true 31) j := by
      simp [prior,hz,j]
    have hrev := lower_reverse j hj
    rw [hnext] at hrev
    have hstep := lower_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (lowerPosition j) (lowerDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [lowerPriorPosition,hz,j] using hback

theorem lower_prior_occupied (i : Fin (lowerPoints true 31).length) :
    nbr (lowerPosition i)
      (toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i)) ∈ lowerOccupied i := by
  rw [lower_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [lowerPriorPosition,hz,lowerOccupied]
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : lowerPosition j ∈
        (Finset.range i.val).image lowerPositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [lowerPositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [lowerPriorPosition,hz,j] using hmem)

theorem lower_forward_ne_prior (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerDirection i hi ≠
      toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i) := by
  intro he
  have hnext := lower_neighbor i hi
  have hprev := lower_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : lowerPosition (lowerNext i hi) = pos 31 8 5 := by
      simpa [lowerPriorPosition,hz] using hprev
    exact lower_parent_fresh (by
      have hpt : point (lowerPoints true 31) (lowerNext i hi) = ((31,8,5) : Pt) :=
        ptPos_injective (by simpa only [lowerPosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (lowerNext i hi).isLt)
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have heq : lowerPosition (lowerNext i hi) = lowerPosition j := by
      simpa [lowerPriorPosition,hz,j] using hprev
    have hidx := lowerPosition_injective (lowerNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [lowerNext,j] at hv
    omega

#print axioms lower_chain
#print axioms lowerPoints_nodup
#print axioms lower_next_vacant
#print axioms lower_forward_ne_prior

end Tile.Section4.U4.FanStructuralLowerPolyline
