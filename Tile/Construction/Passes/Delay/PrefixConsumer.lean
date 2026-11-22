/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.IndexedRoute
public import Tile.Construction.Passes.Delay.PrefixAdjacency
public import Tile.Construction.Passes.Delay.PrefixReceivers
public import Tile.Construction.Passes.Delay.StageGeometry
public import Tile.Construction.Passes.Delay.GateTerminal
public import Tile.Construction.Passes.Delay.PrefixIndexed

@[expose] public section


/-! Every internal edge of the actual reachable prefix is forced by the full
DELAY inventory. Geometry is symbolic; receiver classification is source-derived. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.PrefixConsumer
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.PrefixIndexed
open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.SerialClassifier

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
    rw [hstock,← Tile.Construction.Family.Family.mem_fibre,
        delayFamily_prefixEdge_fibre μ p s hlive i hi
      (internal_geometry s i hi).2]
  · intro d hd
    rw [sourceMove_at μ p s i]
    by_cases hin : d = prefixIncoming (keyOf s) i
    · left; subst d; exact predecessor_occupied μ p s hlive i
    · right
      have hf : prefixTile μ p (keyOf s) 31 0 i d = none := by
        have hout : d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
            (point (prefixPoints 31 0 (keyOf s)) i)
            (point (prefixPoints 31 0 (keyOf s)) ⟨i.val+1,hi⟩) := by
          simpa [prefixOutgoing,hi] using hd
        simp [prefixTile,serialTile,hi,show d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point (prefixPoints 31 0 (keyOf s)) i)
          (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hin,hout]
      simp [indexedIncoming,hf]

#print axioms prefix_localStep
end Tile.Construction.Passes.Delay.PrefixConsumer
