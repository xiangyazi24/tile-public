/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.HeadIndexed

@[expose] public section


/-! The continuing head reaches the next generation's reader. The only
initial occupied cell is the fork parent; every later blocker is a source
predecessor, and every receiver is proved against the full DELAY family. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.HeadConsumer
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.HeadGeometry
open Tile.Construction.Passes.Delay.HeadIndexed Tile.Construction.Passes.Delay.HeadReceivers
open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.IndexedRoute
open Tile.Construction.Passes.Delay.SerialClassifier

def headOccupied (μ : Mode) (p : Parity) (s : DState) (n : Nat) : Finset (Position 3) :=
  rangeOccupied {pos (-1) 8 5} (sourceMove μ p s) n

/-- Nodup of the actual source list supplies every future-cell vacancy. -/
theorem source_future_vacant (μ : Mode) (p : Parity) (s : DState)
    (n m : Nat) (hnm : n ≤ m) (hm : m < 52) :
    (sourceMove μ p s m).1 ∉ headOccupied μ p s n := by
  intro h
  rcases Finset.mem_union.mp h with hinit | hprefix
  · rw [sourceMove_position] at hinit
    exact route_initial_vacant ⟨m,hm⟩ (Finset.mem_singleton.mp hinit)
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hprefix
    have hjn : j < n := Finset.mem_range.mp hj
    have := sourceMove_position_injective μ p s j m (by omega) hm heq
    omega

/-- The incoming face looks at the fork parent or an earlier source cell. -/
theorem head_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (i : Fin (headPoints (-1) 0).length) :
    nbr (headPosition i) (headIncoming i) ∈ headOccupied μ p s i.val := by
  by_cases hz : i.val = 0
  · rw [(head_predecessor_geometry i).1 hz]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · rw [(head_predecessor_geometry i).2 (by omega)]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨i.val-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [sourceMove_head μ p s ⟨i.val-1,by omega⟩]

/-- Head outputs are unmasked by the incoming-face assignment. -/
theorem head_output_face (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i (headOutgoing i) =
      some (.route μ p k (.headEdge i.val)) := by
  simp only [headTile,headOutgoing,hi,dite_true]
  apply serialTile_internal_out
  simpa [headIncoming,headOutgoing,hi] using head_ports_distinct i

/-- At the last head cell the outgoing face launches the next reader. -/
theorem head_final_output (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : ¬i.val+1 < (headPoints (-1) 0).length) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i zp = some (nextLaunch μ p k) := by
  simp only [headTile]
  apply serialTile_final_out _ _ _ _ _ i hi zp _ rfl
  simpa [headIncoming,headOutgoing,hi] using head_ports_distinct i

/-- No third head face carries glue. -/
theorem head_other_empty (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (e : Direction 3)
    (hin : e ≠ headIncoming i) (hout : e ≠ headOutgoing i) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i e = none := by
  simp only [headIncoming] at hin
  by_cases hi : i.val+1 < (headPoints (-1) 0).length
  · simp only [headOutgoing,hi,dite_true] at hout
    simp [headTile,serialTile,hi,hin,hout]
  · simp only [headOutgoing,hi,dite_false] at hout
    simp [headTile,serialTile,hi,hin,hout]

/-- A shared internal/final local step reaches the exact next source move. -/
theorem head_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (headPoints (-1) 0).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (headOccupied μ p s i.val)
      ⟨sourceMove μ p s i.val,headOutgoing i,sourceMove μ p s (i.val+1)⟩ := by
  have hn : i.val < 51 := by have := i.isLt; have := head_length; omega
  refine ⟨?_,source_future_vacant μ p s i.val (i.val+1) (by omega) (by omega),?_,?_⟩
  · rw [sourceMove_head μ p s i]
    by_cases hi : i.val+1 < (headPoints (-1) 0).length
    · rw [sourceMove_head μ p s ⟨i.val+1,hi⟩]
      exact (head_internal_geometry i hi).1
    · have he : i.val+1 = 51 := by have := head_length; omega
      rw [he,sourceMove_exit]
      exact (head_final_geometry i hi).2.2
  · rw [sourceMove_head μ p s i]
    by_cases hi : i.val+1 < (headPoints (-1) 0).length
    · rw [sourceMove_head μ p s ⟨i.val+1,hi⟩]
      have hf := head_output_face μ p (keyOf s) i hi
      simp only [indexedIncoming,hf,hpositive,↓reduceIte]
      ext t
      rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
        (canonicalIndex_checkB S.tileSet) (_,_) t]
      rw [hstock,← Tile.Construction.Family.Family.mem_fibre,
          delayFamily_headEdge_fibre μ p s hs i hi]
    · have he : i.val+1 = 51 := by have := head_length; omega
      rw [he,sourceMove_exit,(head_final_geometry i hi).2.1]
      have hf := head_final_output μ p (keyOf s) i hi
      simp only [indexedIncoming,hf,hpositive,↓reduceIte]
      ext t
      rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
        (canonicalIndex_checkB S.tileSet) (_,_) t]
      rw [hstock,← Tile.Construction.Family.Family.mem_fibre]
      change t ∈ delayFamily.fibre zm (some (.north μ (.lo p.flip (nextState (keyOf s)) 3))) ↔ _
      rw [Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_launch_fibre]
      rfl
  · intro d hd
    rw [sourceMove_head μ p s i]
    by_cases hin : d = headIncoming i
    · left; subst d; exact head_predecessor_occupied μ p s i
    · right
      have hf := head_other_empty μ p (keyOf s) i d hin hd
      simp [indexedIncoming,hf]

/-- All 51 head cells, followed by the next reader, form a source route
from the single fork-parent cut. No geometric or receiver premise remains. -/
theorem head_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    RouteOK S (canonicalIndex S.tileSet) {pos (-1) 8 5}
      (headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ++ [headExit μ p s]) := by
  change RouteOK S (canonicalIndex S.tileSet) {pos (-1) 8 5} (sourceMoves μ p s)
  rw [sourceMoves_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s) (headOccupied μ p s) 52
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => ⟨headOutgoing ⟨k,by rw [head_length]; omega⟩,
      head_localStep S hstock hpositive μ p s hs ⟨k,by rw [head_length]; omega⟩⟩)
    52 0 (by omega)
  have hzero : headOccupied μ p s 0 = {pos (-1) 8 5} := by
    simp [headOccupied,rangeOccupied]
  have hrange : List.range' 0 52 = List.range 52 := by decide
  simpa only [hzero,hrange] using h

#print axioms head_localStep
#print axioms head_route_ok
end Tile.Construction.Passes.Delay.HeadConsumer
