/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralHeadBays
public import Tile.Section4.Round3.Q6StructuralPolylineAdjacency

@[expose] public section


/-! The FAN head uses the same axis interpolation as the generic Q6 source
path lemma. This module transports its adjacency proof across the two source
namespaces and checks only the twenty waypoint pairs. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralHeadPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.Round3.Q6StructuralPolylineAdjacency

theorem axisSegment_eq (a b : Pt) :
    axisSegment a b = Tile.Section4.Round3.Q6StructuralGuide.axisSegment a b := rfl

theorem toward_eq (a b : Pt) :
    toward a b = Tile.Section4.Round3.Q6StructuralNativeReturn.toward a b := rfl

theorem polyline_eq (xs : List Pt) :
    polyline xs = Tile.Section4.Round3.Q6StructuralGuide.polyline xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [polyline, Tile.Section4.Round3.Q6StructuralGuide.polyline,
        axisSegment_eq, ih]

theorem q6_polyline_flatMap (xs : List Pt) :
    Tile.Section4.Round3.Q6StructuralGuide.polyline xs =
      match xs with
      | [] => []
      | a :: _ => a :: (xs.zip xs.tail).flatMap
          (fun ab => Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [Tile.Section4.Round3.Q6StructuralGuide.polyline, ih]
      simp

def headCorners : List Pt :=
  headFirstCorners (-1) ++ headBayCorners (-1) (-1) (-21) ++
    headBayCorners (-1) (-22) (-42)

def headSegments : List (Pt × Pt) := headCorners.zip headCorners.tail

/-- Adjoining waypoint pairs meet and each source axis segment has a first
step. This finite check ranges over the twenty source corner pairs. -/
theorem head_goodSegments : GoodSegments headSegments := by decide

theorem headSegments_first :
    headSegments.head? = some (((-1,8,6) : Pt),((-3,8,6) : Pt)) := by decide

theorem head_flatMap_head :
    (headSegments.flatMap (fun ab =>
      Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)).head? =
      some ((-2,8,6) : Pt) := by decide

theorem head_first_link :
    Link ((-1,8,6) : Pt) ((-2,8,6) : Pt) := by decide

/-- The source waypoint expansion, with each segment excluding its starting
corner and including its endpoint. -/
theorem headPoints_eq_segments :
    headPoints (-1) = [((-1,8,6) : Pt)] ++
      headSegments.flatMap (fun ab =>
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2) := by
  rw [headPoints]
  change polyline headCorners = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

/-- Every consecutive pair of the complete head polyline is adjacent, via
source waypoint composition rather than a full-index cell calculation. -/
theorem head_chain : Chain (headPoints (-1)) := by
  let ys := headSegments.flatMap (fun ab =>
    Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ head_goodSegments
  have hjoin : ∀ q r, ([((-1,8,6) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((-1,8,6) : Pt) := by simpa using hq.symm
    have hr' : r = ((-2,8,6) : Pt) := by
      rw [show ys.head? = some ((-2,8,6) : Pt) from head_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact head_first_link
  have hc := chain_append [((-1,8,6) : Pt)] ys (by trivial) hys hjoin
  simpa only [headPoints_eq_segments] using hc

/-- Every waypoint segment is monotone in one coordinate, so it does not
repeat one of its own source cells. -/
theorem head_segment_nodup :
    ∀ ab ∈ headSegments,
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2).Nodup := by
  decide

/-- Distinct source waypoint segments have disjoint half-open cell ranges.
This is a check of the thirty source waypoint pairs, not the full head list. -/
theorem head_segment_pairwise :
    headSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)
      (Tile.Section4.Round3.Q6StructuralGuide.axisSegment cd.1 cd.2)) := by
  have h : headSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2,
        q ∉ Tile.Section4.Round3.Q6StructuralGuide.axisSegment cd.1 cd.2) := by
    decide
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem head_first_fresh :
    ∀ ab ∈ headSegments,
      ((-1,8,6) : Pt) ∉
        Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2 := by
  decide

/-- The source head never revisits a lattice cell. This composes the
half-open waypoint segment disjointness with the first corner. -/
theorem headPoints_nodup : (headPoints (-1)).Nodup := by
  rw [headPoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((-1,8,6) : Pt) ∉ headSegments.flatMap
        (fun ab => Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2) ∧
      (headSegments.flatMap
        (fun ab => Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (head_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨head_segment_nodup, head_segment_pairwise⟩⟩)

#print axioms head_chain
#print axioms headPoints_nodup

end Tile.Section4.U4.FanStructuralHeadPolyline
