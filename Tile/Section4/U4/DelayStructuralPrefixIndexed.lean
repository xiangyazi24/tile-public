/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralPrefixAdjacency
public import Tile.Section4.U4.DelayStructuralPrefixReceivers
public import Tile.Section4.U4.DelayStructuralStagePrefixBoundary
public import Tile.Section4.U4.DelayStructuralIndexedRoute

@[expose] public section


/-! Indexed source geometry for the actual reachable serial prefix. The
source Nodup theorem supplies vacancies, and its unit chain supplies ports. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralPrefixIndexed
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralRouteGeometry Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralStageGeometry Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.DelayStructuralPrefixGeometry Tile.Section4.U4.DelayStructuralPrefixAdjacency
open Tile.Section4.U4.DelayStructuralPrefixReceivers Tile.Section4.U4.DelayStructuralIndexedRoute

abbrev count (s : DState) := (prefixPoints 31 0 (keyOf s)).length

def sourceMove (μ : Mode) (p : Parity) (s : DState) (n : Nat) : PhysicalMove 3 Label :=
  ((prefixPiece μ p (keyOf s) 31 0)[n]?).getD (pos 31 1 0, fun _ => none)

theorem sourceMove_at (μ : Mode) (p : Parity) (s : DState) (i : Fin (count s)) :
    sourceMove μ p s i.val =
      (pointPosition (point (prefixPoints 31 0 (keyOf s)) i),
       prefixTile μ p (keyOf s) 31 0 i) := by
  simp [sourceMove,prefixPiece,List.finRange,List.getElem?_ofFn,i.isLt,pointPosition]

theorem source_eq_range (μ : Mode) (p : Parity) (s : DState) :
    prefixPiece μ p (keyOf s) 31 0 = (List.range (count s)).map (sourceMove μ p s) := by
  apply List.ext_getElem
  · simp [prefixPiece,count]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,List.getElem?_eq_getElem,hn]

theorem pointPosition_injective : Function.Injective pointPosition := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp [pointPosition,pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

theorem source_injective (μ : Mode) (p : Parity) (s : DState)
    (i j : Nat) (hi : i < count s) (hj : j < count s)
    (he : (sourceMove μ p s i).1 = (sourceMove μ p s j).1) : i = j := by
  rw [sourceMove_at μ p s ⟨i,hi⟩,sourceMove_at μ p s ⟨j,hj⟩] at he
  exact (prefixPoints_nodup s).getElem_inj_iff.mp (pointPosition_injective he)

def prefixOccupied (μ : Mode) (p : Parity) (s : DState) (n : Nat) : Finset (Position 3) :=
  rangeOccupied {pos 31 1 0} (sourceMove μ p s) n

/-- Every future source cell is absent from the producer cut and earlier cells. -/
theorem future_vacant (μ : Mode) (p : Parity) (s : DState)
    (n m : Nat) (hnm : n ≤ m) (hm : m < count s) :
    (sourceMove μ p s m).1 ∉ prefixOccupied μ p s n := by
  intro h
  rcases Finset.mem_union.mp h with hb | hp
  · have he := Finset.mem_singleton.mp hb
    have hmem : (sourceMove μ p s m).1 ∈ serialPrefixPositions (keyOf s) := by
      rw [sourceMove_at μ p s ⟨m,hm⟩]
      exact List.mem_map_of_mem (List.mem_finRange ⟨m,hm⟩)
    have hh := DelayStructuralStagePrefixBoundary.serial_boundary (keyOf s) _ hmem
    rw [he] at hh
    norm_num [DelayStructuralStagePrefixBoundary.BoundaryRegion,pos] at hh
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
    have hjn := Finset.mem_range.mp hj
    have := source_injective μ p s j m (by omega) hm he
    omega

/-- Consecutive source points have the physical forward edge and opposite input. -/
theorem internal_geometry (s : DState) (i : Fin (count s)) (hi : i.val+1 < count s) :
    nbr (pointPosition (point (prefixPoints 31 0 (keyOf s)) i))
      (prefixOutgoing (keyOf s) i) =
        pointPosition (point (prefixPoints 31 0 (keyOf s)) ⟨i.val+1,hi⟩) ∧
    prefixIncoming (keyOf s) ⟨i.val+1,hi⟩ = (prefixOutgoing (keyOf s) i).opposite := by
  have h := List.isChain_iff_getElem.mp (prefixPoints_chain s) i.val hi
  have hg := adjacent_geometry _ _ h
  simpa [prefixOutgoing,hi,prefixIncoming,prior,point] using hg

/-- No actual prefix placement repeats a physical location. -/
theorem source_nodup (μ : Mode) (p : Parity) (s : DState) :
    ((prefixPiece μ p (keyOf s) 31 0).map Prod.fst).Nodup := by
  rw [prefixPiece_positions]
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro i j he
  apply Fin.ext
  exact (prefixPoints_nodup s).getElem_inj_iff.mp (pointPosition_injective he)

/-- The source head is exactly the reset receiving placement. -/
theorem source_head (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (fallback : PhysicalMove 3 Label) :
    (prefixPiece μ p (keyOf s) 31 0).headD fallback =
      (pos 31 2 0,prefixTile μ p (keyOf s) 31 0
        (DelayStructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive)) := by
  have hpos := DelayStructuralRouteEntry.prefixPoints_pos 31 0 (keyOf s) hlive
  have hh := DelayStructuralRouteEntry.prefixPoints_head 31 0 (keyOf s) hlive
  have hp : point (prefixPoints 31 0 (keyOf s))
      (DelayStructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive) = (31,2,0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hpos] at hh
    simpa [point,DelayStructuralRouteEntry.firstIndex] using hh
  rw [source_eq_range]
  have hn : count s = (count s-1)+1 := by change 0 < count s at hpos; omega
  rw [hn,List.range_succ_eq_map]
  simp only [List.map_cons,List.headD_cons]
  have hat := sourceMove_at μ p s (DelayStructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive)
  simp only [DelayStructuralRouteEntry.firstIndex] at hat
  rw [hat]
  simpa only [DelayStructuralRouteEntry.firstIndex, hp, pointPosition] using
    congrArg (fun q => (pointPosition q, prefixTile μ p (keyOf s) 31 0
      (DelayStructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive))) hp

/-- The input neighbor is the initial producer or a strictly earlier source cell. -/
theorem predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (i : Fin (count s)) :
    nbr (pointPosition (point (prefixPoints 31 0 (keyOf s)) i))
      (prefixIncoming (keyOf s) i) ∈ prefixOccupied μ p s i.val := by
  by_cases hz : i.val = 0
  · have hh := DelayStructuralRouteEntry.prefixPoints_head 31 0 (keyOf s) hlive
    have hpoint : point (prefixPoints 31 0 (keyOf s)) i = (31,2,0) := by
      have hzero : 0 < (prefixPoints 31 0 (keyOf s)).length := by change 0 < count s; have := i.isLt; omega
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hzero] at hh
      simpa [point,hz] using hh
    have hp : nbr (pointPosition (point (prefixPoints 31 0 (keyOf s)) i))
        (prefixIncoming (keyOf s) i) = pos 31 1 0 := by
      simp only [prefixIncoming,prior,hz,if_pos rfl,hpoint]
      funext j
      fin_cases j <;> simp [pointPosition,toward,nbr,Position.translate_apply,Direction.step,pos,ym,Tile.Geometry.AxisSign.coefficient]
    rw [hp]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · have hj : i.val-1+1 = i.val := by omega
    have hg := internal_geometry s ⟨i.val-1,by omega⟩ (by change i.val-1+1 < count s; have := i.isLt; omega)
    have he : (⟨i.val-1+1,by omega⟩ : Fin (count s)) = i := Fin.ext hj
    rw [he] at hg
    rw [hg.2,←hg.1,nbr_nbr_opposite]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨i.val-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [sourceMove_at μ p s ⟨i.val-1,by omega⟩]

/-- A source input cannot mask its next output: that would revisit an occupied cell. -/
theorem internal_ports_distinct (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (i : Fin (count s)) (hi : i.val+1 < count s) :
    prefixOutgoing (keyOf s) i ≠ prefixIncoming (keyOf s) i := by
  intro he
  have ho := predecessor_occupied μ p s hlive i
  rw [←he,(internal_geometry s i hi).1] at ho
  apply future_vacant μ p s i.val (i.val+1) (by omega) hi
  rw [sourceMove_at μ p s ⟨i.val+1,hi⟩]
  exact ho

#print axioms predecessor_occupied
#print axioms internal_ports_distinct
#print axioms source_nodup
#print axioms source_head
#print axioms source_injective
#print axioms future_vacant
#print axioms internal_geometry
end Tile.Section4.U4.DelayStructuralPrefixIndexed
