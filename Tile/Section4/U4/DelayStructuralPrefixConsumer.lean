/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralIndexedRoute
public import Tile.Section4.U4.DelayStructuralPrefixAdjacency
public import Tile.Section4.U4.DelayStructuralPrefixReceivers
public import Tile.Section4.U4.DelayStructuralStageGeometry
public import Tile.Section4.U4.DelayStructuralGateTerminal
public import Tile.Section4.U4.DelayStructuralPrefixIndexed

@[expose] public section


/-! Every internal edge of the actual reachable prefix is forced by the full
DELAY inventory. Geometry is symbolic; receiver classification is source-derived. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralPrefixConsumer
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralRouteGeometry Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralStageGeometry Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralPrefixReceivers Tile.Section4.U4.DelayStructuralPrefixIndexed
open Tile.Section4.U4.DelayStructuralIndexedRoute Tile.Section4.U4.DelayStructuralSerialClassifier

theorem prefix_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hlive : (keyOf s).live = true)
    (i : Fin (count s)) (hi : i.val+1 < count s) :
    LocalStepOK S (canonicalIndex S.tileSet) (prefixOccupied μ p s i.val)
      ⟨sourceMove μ p s i.val,prefixOutgoing (keyOf s) i,sourceMove μ p s (i.val+1)⟩ := by
  refine ⟨?_,future_vacant μ p s i.val (i.val+1) (by omega) hi,?_,?_⟩
  · rw [sourceMove_at μ p s i,sourceMove_at μ p s ⟨i.val+1,hi⟩]
    exact (internal_geometry s i hi).1
  · rw [sourceMove_at μ p s i,sourceMove_at μ p s ⟨i.val+1,hi⟩]
    have hf : prefixTile μ p (keyOf s) 31 0 i (prefixOutgoing (keyOf s) i) =
        some (prefixEdge μ p (keyOf s) i.val) := by
      simp only [prefixTile,prefixOutgoing,hi,↓reduceDIte]
      apply serialTile_internal_out
      simpa [prefixOutgoing,hi,prefixIncoming] using (internal_ports_distinct μ p s hlive i hi).symm
    simp only [indexedIncoming,hf,hpositive,↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (_,_) t]
    rw [hstock,← Family.mem_fibre,delayFamily_prefixEdge_fibre μ p s hlive i hi
      (internal_geometry s i hi).2]
  · intro d hd
    rw [sourceMove_at μ p s i]
    by_cases hin : d = prefixIncoming (keyOf s) i
    · left; subst d; exact predecessor_occupied μ p s hlive i
    · right
      have hf : prefixTile μ p (keyOf s) 31 0 i d = none := by
        have hout : d ≠ FanStructuralGuide.toward
            (point (prefixPoints 31 0 (keyOf s)) i)
            (point (prefixPoints 31 0 (keyOf s)) ⟨i.val+1,hi⟩) := by
          simpa [prefixOutgoing,hi] using hd
        simp [prefixTile,serialTile,hi,show d ≠ FanStructuralGuide.toward
          (point (prefixPoints 31 0 (keyOf s)) i)
          (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hin,hout]
      simp [indexedIncoming,hf]

/-- The entire serial prefix is a checked route from its reset producer cut. -/
theorem prefix_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hlive : (keyOf s).live = true) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 1 0}
      (prefixPiece μ p (keyOf s) 31 0) := by
  rw [source_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s) (prefixOccupied μ p s) (count s)
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => ⟨prefixOutgoing (keyOf s) ⟨k,by change k < count s; omega⟩,
      prefix_localStep S hstock hpositive μ p s hlive ⟨k,by omega⟩ hk⟩)
    (count s) 0 (by omega)
  have hr : List.range' 0 (count s) = List.range (count s) := by
    apply List.ext_getElem <;> simp
  simpa [prefixOccupied,rangeOccupied,hr] using h

/-- A final source tile has only its occupied input and the receiver-free gate output. -/
theorem final_index_terminal (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (hf : (keyOf s).final = true)
    (i : Fin (count s)) (hi : ¬i.val+1 < count s) :
    ∀ d, nbr (sourceMove μ p s i.val).1 d ∈
        [pos 31 1 0] ++ (prefixPiece μ p (keyOf s) 31 0).map Prod.fst ∨
      incomingTiles S (sourceMove μ p s i.val).2 d = ∅ := by
  intro d
  by_cases hin : d = prefixIncoming (keyOf s) i
  · left
    have ho := predecessor_occupied μ p s hlive i
    rw [sourceMove_at μ p s i,hin]
    rcases Finset.mem_union.mp ho with hb | hp
    · exact List.mem_append_left _ (by simpa using hb)
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
      apply List.mem_append_right
      rw [source_eq_range,List.map_map]
      apply List.mem_map.mpr
      exact ⟨j,List.mem_range.mpr (by have := Finset.mem_range.mp hj; have := i.isLt; omega),he⟩
  · right
    rw [sourceMove_at μ p s i]
    have hfinal : prefixFinal μ p (keyOf s) = some (zp,.gate μ ((keyOf s).launchParity p)) := by
      cases hk : keyOf s with
      | idle ph => simp [hk,DKey.final] at hf
      | dormant => simp [hk,DKey.final] at hf
      | deposit ph bit first final =>
        have ht : final = true := by simpa [hk,DKey.final] using hf
        simp [prefixFinal,ht,DKey.launchParity]
    have htile : prefixTile μ p (keyOf s) 31 0 i d =
        if d = zp then some (.gate μ ((keyOf s).launchParity p)) else none := by
      simp [prefixTile,serialTile,hi,hfinal,show d ≠ FanStructuralGuide.toward
        (point (prefixPoints 31 0 (keyOf s)) i)
        (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hin]
    by_cases hz : d = zp
    · subst d
      exact DelayStructuralGateTerminal.gate_incoming_empty S hstock μ _ _ (by simpa using htile)
    · simp only [hz,if_false] at htile
      rw [← indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
        (canonicalIndex_checkB S.tileSet)]
      simp [indexedIncoming,htile]

/-- The last placement of a reachable final prefix leaves no open receiving face. -/
theorem final_terminal (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (hf : (keyOf s).final = true)
    (e : PhysicalMove 3 Label) (he : (prefixPiece μ p (keyOf s) 31 0).getLast? = some e) :
    ∀ d, nbr e.1 d ∈ [pos 31 1 0] ++ (prefixPiece μ p (keyOf s) 31 0).map Prod.fst ∨
      incomingTiles S e.2 d = ∅ := by
  have hn : 0 < count s := DelayStructuralRouteEntry.prefixPoints_pos 31 0 (keyOf s) hlive
  have hlen : (prefixPiece μ p (keyOf s) 31 0).length = count s := by simp [prefixPiece,count]
  have hh : sourceMove μ p s (count s-1) = e := by
    unfold sourceMove
    rw [List.getLast?_eq_getElem?,hlen] at he
    rw [he]
    rfl
  have ht := final_index_terminal S hstock μ p s hlive hf
    ⟨count s-1,by omega⟩ (by change ¬count s-1+1 < count s; omega)
  simpa only [hh] using ht

#print axioms final_terminal
#print axioms final_index_terminal
#print axioms prefix_localStep
#print axioms prefix_route_ok
end Tile.Section4.U4.DelayStructuralPrefixConsumer
