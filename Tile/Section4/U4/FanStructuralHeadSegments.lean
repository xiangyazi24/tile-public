/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralHeadPolyline

@[expose] public section


/-! Source-indexed geometry for the three straight head segments. The fork
cells at 49 and 92 are excluded from the singleton route induction because
their gate faces produce pending moves. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralHeadSegments

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralHeadPolyline
open Tile.Section4.Round3.Q6StructuralPolylineAdjacency

def headNext (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    Fin (headPoints (-1)).length := ⟨i.val + 1, hi⟩

def headDirection (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) : Direction 3 :=
  toward (point (headPoints (-1)) i) (point (headPoints (-1)) (headNext i hi))

def headPosition (i : Fin (headPoints (-1)).length) : Position 3 :=
  let q := point (headPoints (-1)) i
  pos q.1 q.2.1 q.2.2

def headMove (p : Parity) (i : Fin (headPoints (-1)).length) :
    PhysicalMove 3 Label :=
  (headPosition i, roleTile p (.head i))

def headPositionNat (k : Nat) : Position 3 :=
  if h : k < (headPoints (-1)).length then headPosition ⟨k,h⟩
  else pos 0 0 0

/-- The entry parent and all previously traversed head cells. Pending gates
are not included; they remain vacant and enabled beside later segments. -/
def headOccupied (i : Fin (headPoints (-1)).length) : Finset (Position 3) :=
  insert (pos (-1) 8 5) ((Finset.range i.val).image headPositionNat)

theorem ptPos_injective :
    Function.Injective (fun q : Pt => pos q.1 q.2.1 q.2.2) := by
  intro a b h
  apply Prod.ext
  · have hx := congrFun h 0
    simpa [pos] using hx
  · apply Prod.ext
    · have hy := congrFun h 1
      simpa [pos] using hy
    · have hz := congrFun h 2
      simpa [pos] using hz

theorem headPosition_injective
    (i j : Fin (headPoints (-1)).length)
    (h : headPosition i = headPosition j) : i = j := by
  have hp : point (headPoints (-1)) i = point (headPoints (-1)) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff headPoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem head_parent_fresh :
    ((-1,8,5) : Pt) ∉ headPoints (-1) := by
  rw [headPoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ headSegments,
        ((-1,8,5) : Pt) ∉
          Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2 := by decide
    exact (hfresh ab hab) hseg

theorem head_reverse (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    toward (point (headPoints (-1)) (headNext i hi))
      (point (headPoints (-1)) i) = (headDirection i hi).opposite := by
  have hlink := chain_indexed (headPoints (-1)) head_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (headPoints (-1)) (headNext i hi))
      (point (headPoints (-1)) i) =
    (Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (headPoints (-1)) i)
      (point (headPoints (-1)) (headNext i hi))).opposite at hrev
  simpa only [headDirection, toward_eq] using hrev

theorem head_neighbor (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    nbr (headPosition i) (headDirection i hi) =
      headPosition (headNext i hi) := by
  have hlink := chain_indexed (headPoints (-1)) head_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (headPosition i)
    (Tile.Section4.Round3.Q6StructuralNativeReturn.toward
      (point (headPoints (-1)) i) (point (headPoints (-1)) (headNext i hi))) =
    headPosition (headNext i hi) at hg
  simpa only [headDirection, toward_eq] using hg

/-- The successor is outside the source prefix and distinct from the entry
parent, by the waypoint-segment disjointness theorem. -/
theorem head_next_vacant (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    headPosition (headNext i hi) ∉ headOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (headPoints (-1)) (headNext i hi) = ((-1,8,5) : Pt) :=
      ptPos_injective (by simpa only [headPosition] using hparent)
    exact head_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (headNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (headPoints (-1)).length := by omega
    have hpos : headPosition ⟨j,hjb⟩ = headPosition (headNext i hi) := by
      simpa only [headPositionNat, dif_pos hjb] using he
    have hidx := headPosition_injective ⟨j,hjb⟩ (headNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [headNext, Fin.val_mk] at hv
    omega

theorem headOccupied_succ (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    headOccupied (headNext i hi) = insert (headPosition i) (headOccupied i) := by
  simp only [headOccupied, headNext, Fin.val_mk, Finset.range_add_one,
    Finset.image_insert]
  have he : headPositionNat i.val = headPosition i := by
    simp only [headPositionNat, dif_pos i.isLt]
  rw [he]
  simp only [Finset.insert_comm]

#print axioms head_reverse
#print axioms head_neighbor
#print axioms head_next_vacant

end Tile.Section4.U4.FanStructuralHeadSegments
