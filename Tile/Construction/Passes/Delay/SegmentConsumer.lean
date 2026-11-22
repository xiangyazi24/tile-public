/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SegmentIndexedGeometry

@[expose] public section


/-! The actual source reset-segment route. All cuts are the driver parent,
the unselected exit guard, and the already placed source prefix. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.SegmentConsumer
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute
open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentReceivers
open Tile.Construction.Passes.Delay.SegmentIndexed
open Tile.Construction.Passes.Delay.SegmentIndexedGeometry
open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.Inventory

/-- Exact accumulated driver cut before the current indexed source cell. -/
def segmentOccupied (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (n : Nat) : Finset (Position 3) :=
  rangeOccupied (segmentInitial final) (sourceMove μ p s first final) n

/-- Every future source position is vacant at the current driver cut. -/
theorem source_future_vacant (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n m : Nat) (hnm : n ≤ m) (hm : m < 79) :
    (sourceMove μ p s first final m).1 ∉ segmentOccupied μ p s first final n := by
  intro h
  rcases Finset.mem_union.mp h with hinit | hprefix
  · rw [sourceMove_position] at hinit
    exact segment_initial_vacant first final m hm hinit
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hprefix
    have hjn : j < n := Finset.mem_range.mp hj
    have hidx := sourceMove_position_injective μ p s first final j m (by omega) hm heq
    omega

/-- The input neighbor is the initial fork parent or the immediately
preceding source cell, already present in the accumulated cut. -/
theorem source_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (sourceMove μ p s first final n).1 (segmentInput first n) ∈
      segmentOccupied μ p s first final n := by
  rw [sourceMove_position,(segment_edge_geometry first final n hn).2]
  by_cases hz : n = 0
  · simp only [hz,ite_true]
    apply Finset.mem_union.mpr
    left
    simp [segmentInitial]
  · simp only [hz,ite_false]
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨n-1,Finset.mem_range.mpr (by omega),?_⟩
    exact sourceMove_position μ p s first final (n-1)

/-- Indexed incoming sets are the family fibre when the source face has
positive glue strength. -/
private theorem indexedIncoming_singleton (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (tile target : PhysicalTile 3 Label) (out : Direction 3) (g : Label)
    (hface : tile out = some g)
    (hfibre : delayFamily.fibre out.opposite (some g) = {target}) :
    indexedIncoming S (canonicalIndex S.tileSet) tile out = {target} := by
  simp only [indexedIncoming,hface,hpositive,↓reduceIte]
  ext t
  rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
    (canonicalIndex_checkB S.tileSet) (out.opposite,some g) t]
  rw [hstock,← Tile.Construction.Family.Family.mem_fibre,hfibre]

/-- Every source output has exactly its indexed next tile as receiver.
The internal ranges share one proof each; only the three source splices
and selected fork exit require boundary cases. -/
theorem source_edge_receiver (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    ∃ g : Label,
      (sourceMove μ p s first final n).2 (segmentOutput first final n) = some g ∧
      delayFamily.fibre (segmentOutput first final n).opposite (some g) =
        {(sourceMove μ p s first final (n+1)).2} := by
  by_cases hl : n < (lowerPoints 31 0 first).length
  · let i : Fin (lowerPoints 31 0 first).length := ⟨n,hl⟩
    have hout : segmentOutput first final n = lowerOutgoing first i := by
      simp [segmentOutput,hl,i]
    rw [hout,sourceMove_lower μ p s first final i]
    by_cases hnext : n+1 < (lowerPoints 31 0 first).length
    · rw [sourceMove_lower μ p s first final ⟨n+1,hnext⟩]
      exact ⟨.route μ p (keyOf s) (.lowerEdge first n),
        lower_output_face μ p (keyOf s) first i hnext,
        delayFamily_lowerEdge_fibre μ p s hs first i hnext⟩
    · have hn46 : n = 46 := by have hlen := lower_length first; omega
      have hdir : lowerOutgoing first i = xm := by simp [lowerOutgoing,i,hnext]
      rw [hdir]
      have hnextMove := sourceMove_west μ p s first final ⟨0,by decide⟩
      simp only [Nat.add_zero] at hnextMove
      rw [hn46,hnextMove]
      refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance),
        lower_final_output μ p (keyOf s) first i hnext,?_⟩
      simpa [Tile.Construction.Passes.Delay.West.incoming,xm,xp,Direction.opposite,
          AxisSign.opposite] using
        Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre μ p s
            ⟨0,by decide⟩ hs
  · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
    by_cases hw : n < 77
    · let i : Fin 30 := ⟨n-47,by omega⟩
      have he : n = 47+i.val := by dsimp [i]; omega
      have hout : segmentOutput first final n = xm := by simp [segmentOutput,hl,hw]
      rw [hout,he,sourceMove_west μ p s first final i]
      by_cases hi : i.val+1 < 30
      · have hadd : 47+i.val+1 = 47+(i.val+1) := by omega
        rw [hadd,sourceMove_west μ p s first final ⟨i.val+1,hi⟩]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s)
          (Tile.Construction.Passes.Delay.West.incoming ⟨i.val+1,hi⟩)),?_,?_⟩
        · have hf := (Tile.Construction.Passes.Delay.West.west_edge_matches μ p (keyOf s) i
            hi).trans
            (Tile.Construction.Passes.Delay.West.west_faces μ p (keyOf s) ⟨i.val+1,hi⟩).1
          simp only [westTile,hf,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using
            Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre
            μ p s ⟨i.val+1,hi⟩ hs
      · have hi29 : i = ⟨29,Nat.lt_succ_self 29⟩ := by
          apply Fin.ext
          change i.val = 29
          have h := i.isLt
          omega
        simp only [hi29,Fin.val_mk]
        rw [show (47 : Nat)+29+1 = 77 by omega,sourceMove_fork]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive),?_,?_⟩
        · simp only [westTile,Tile.Construction.Passes.Delay.West.west_last_out,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using delayFamily_west_arrive_fibre μ p
            s hs
    · have hn77 : n = 77 := by omega
      subst n
      rw [sourceMove_fork,sourceMove_exit]
      cases final
      · refine ⟨.route μ p (keyOf s) (.lowerStart false),?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_lowerStart_fibre μ p s hs false
      · refine ⟨.route μ p (keyOf s) .upperStart,?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_upperStart_fibre μ p s hs

/-- Every nonselected face is empty or blocked by the exact accumulated
cut. At the middle fork, the carried guard blocks its unselected exit. -/
theorem source_other_blocked (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) (d : Direction 3)
    (hout : d ≠ segmentOutput first final n) :
    nbr (sourceMove μ p s first final n).1 d ∈ segmentOccupied μ p s first final n ∨
      (sourceMove μ p s first final n).2 d = none := by
  by_cases hin : d = segmentInput first n
  · left; subst d
    exact source_predecessor_occupied μ p s first final n hn
  · by_cases hl : n < (lowerPoints 31 0 first).length
    · right
      rw [sourceMove_lower μ p s first final ⟨n,hl⟩]
      apply lower_other_empty
      · simpa only [segmentInput,hl,dite_true] using hin
      · simpa only [segmentOutput,hl,dite_true] using hout
    · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
      have hxp : d ≠ xp := by simpa only [segmentInput,hl,dite_false] using hin
      by_cases hw : n < 77
      · right
        let i : Fin 30 := ⟨n-47,by omega⟩
        have he : 47+i.val = n := by dsimp [i]; omega
        have hm := sourceMove_west μ p s first final i
        rw [he] at hm
        rw [hm]
        have hxm : d ≠ xm := by simpa only [segmentOutput,hl,dite_false,hw,ite_true] using hout
        simp [westTile,Tile.Construction.Passes.Delay.West.westTile,hxp,hxm]
      · have hn77 : n = 77 := by omega
        subst n
        rw [sourceMove_fork]
        have hsel : d ≠ (if final then zp else zm) := by
          simpa [segmentOutput,lower_length] using hout
        by_cases hguard : d = (if final then zm else zp)
        · left
          subst d
          have hg : nbr (pos (-1) 8 5) (if final then zm else zp) =
              (if final then pos (-1) 8 4 else pos (-1) 8 6) := by cases final <;> decide
          rw [hg]
          apply Finset.mem_union.mpr
          left
          simp [segmentInitial]
        · right
          cases final <;> simp_all [middleForkTile]

/-- One local step for an arbitrary source segment index, with all cut
premises discharged by actual prefix occupancy. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    LocalStepOK S (canonicalIndex S.tileSet) (segmentOccupied μ p s first final n)
      ⟨sourceMove μ p s first final n,segmentOutput first final n,
        sourceMove μ p s first final (n+1)⟩ := by
  refine ⟨?_,source_future_vacant μ p s first final n (n+1) (by omega) (by omega),?_,?_⟩
  · simpa only [sourceMove_position] using (segment_edge_geometry first final n hn).1
  · obtain ⟨g,hface,hfibre⟩ := source_edge_receiver μ p s hs first final n hn
    exact indexedIncoming_singleton S hstock hpositive _ _ _ g hface hfibre
  · intro d hd
    obtain hblocked | hempty := source_other_blocked μ p s first final n hn d hd
    · exact Or.inl hblocked
    · right
      simp [indexedIncoming,hempty]

/-- The complete actual reset segment, including its selected exit, is a
route from the exact parent/guard cut. One indexed induction covers all 79
placements; no external vacancy, Nodup or receiver premises are carried. -/
theorem segment_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
      (segmentPiece μ p (keyOf s) first 31 0 ++ [segmentExitMove μ p s final]) := by
  change RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
    (sourceMoves μ p s first final)
  rw [sourceMoves_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s first final) (segmentOccupied μ p s first final) 79
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => ⟨segmentOutput first final k,
      source_localStep S hstock hpositive μ p s hs first final k (by omega)⟩)
    79 0 (by omega)
  have hzero : segmentOccupied μ p s first final 0 = segmentInitial final := by
    simp [segmentOccupied,rangeOccupied]
  have hrange : List.range' 0 79 = List.range 79 := by decide
  simpa only [hzero,hrange] using h

#print axioms source_future_vacant
#print axioms source_predecessor_occupied
#print axioms source_edge_receiver
#print axioms segment_route_ok
end Tile.Construction.Passes.Delay.SegmentConsumer
