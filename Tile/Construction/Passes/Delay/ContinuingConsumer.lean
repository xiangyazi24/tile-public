/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.IndexedRoute
public import Tile.Construction.Passes.Delay.PrefixAdjacency
public import Tile.Construction.Passes.Delay.PrefixReceivers
public import Tile.Construction.Passes.Delay.SegmentReceivers
public import Tile.Construction.Passes.Delay.StageGeometry
public import Tile.Construction.Passes.Delay.PrefixConsumer
public import Tile.Construction.Passes.Delay.TailForkReceivers
public import Tile.Construction.Passes.Delay.ContinuingIndexed

@[expose] public section


/-! The continuing reset route includes the fork and its first lower receiver.
The upper cap is already occupied, so the fork has one enabled successor. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.ContinuingConsumer
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.PrefixIndexed (count)
open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.ContinuingIndexed
open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.IndexedRoute

private theorem live (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) =
    true) :
    (keyOf s).live = true := by
  cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]

private theorem final_port (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    prefixFinal μ p (keyOf s) = some (xm,.route μ p (keyOf s) .tailFork) := by
  cases hk : keyOf s with
  | dormant => simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hs
  | idle ph => rfl
  | deposit ph bit first final =>
    cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,prefixFinal]

/-- All prefix edges retain their source receiver after adding the cap blocker. -/
theorem prefix_step (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing
        (keyOf s) = true)
    (i : Fin (count s)) :
    ∃ out, LocalStepOK S (canonicalIndex S.tileSet) (occupied μ p s i.val)
      ⟨sourceMove μ p s i.val,out,sourceMove μ p s (i.val+1)⟩ := by
  have hsub := prefix_occupied_subset μ p s i.val (by omega)
  by_cases hi : i.val+1 < count s
  · refine ⟨prefixOutgoing (keyOf s) i,?_,future_vacant μ p s hs _ _ (by omega) (by omega),?_,?_⟩
    · rw [source_prefix μ p s i.val i.isLt,source_prefix μ p s (i.val+1) hi]
      exact (Tile.Construction.Passes.Delay.PrefixConsumer.prefix_localStep S hstock hpositive μ p s
          (live s hs) i hi).1
    · rw [source_prefix μ p s i.val i.isLt,source_prefix μ p s (i.val+1) hi]
      exact (Tile.Construction.Passes.Delay.PrefixConsumer.prefix_localStep S hstock hpositive μ p s
          (live s hs) i hi).2.2.1
    · intro d hd
      rw [source_prefix μ p s i.val i.isLt]
      rcases (Tile.Construction.Passes.Delay.PrefixConsumer.prefix_localStep S hstock hpositive μ p
          s (live s hs) i hi).2.2.2 d hd with hb | he
      · exact Or.inl (hsub hb)
      · exact Or.inr he
  · have he : i.val+1 = count s := by omega
    have hgeo : nbr (sourceMove μ p s i.val).1 xm = (sourceMove μ p s (i.val+1)).1 := by
      rw [last_position μ p s hs i he,he,source_fork]
      change nbr (pos 32 8 5) xm = pos 31 8 5
      decide
    have hocc : nbr (sourceMove μ p s i.val).1 (prefixIncoming (keyOf s) i) ∈
        occupied μ p s i.val := by
      rw [source_prefix μ p s i.val i.isLt,
          Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at μ p s i]
      exact hsub (Tile.Construction.Passes.Delay.PrefixIndexed.predecessor_occupied μ p s
          (live s hs) i)
    have hneq : xm ≠ prefixIncoming (keyOf s) i := by
      intro hh
      rw [←hh,hgeo] at hocc
      exact future_vacant μ p s hs _ _ (by omega) (by omega) hocc
    have hface : prefixTile μ p (keyOf s) 31 0 i xm = some (.route μ p (keyOf s) .tailFork) := by
      simp [prefixTile,serialTile,hi,final_port μ p s hs,
        show xm ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
            (point (prefixPoints 31 0 (keyOf s)) i)
          (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hneq]
    refine ⟨xm,hgeo,future_vacant μ p s hs _ _ (by omega) (by omega),?_,?_⟩
    · rw
        [source_prefix μ p s i.val i.isLt,Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at
        μ p s i,he,source_fork]
      simp only [forkMove,indexedIncoming,hface,hpositive,↓reduceIte]
      ext t
      rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
        (canonicalIndex_checkB S.tileSet) (_,_) t]
      rw [hstock,← Tile.Construction.Family.Family.mem_fibre]
      change t ∈ delayFamily.fibre xp (some (.route μ p (keyOf s) .tailFork)) ↔ _
      rw [Tile.Construction.Passes.Delay.TailForkReceivers.delayFamily_tailFork_fibre μ p s hs]
    · intro d hd
      by_cases hin : d = prefixIncoming (keyOf s) i
      · left; rw [hin]; exact hocc
      · right
        rw [source_prefix μ p s i.val i.isLt,
            Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at μ p s i]
        have hface : prefixTile μ p (keyOf s) 31 0 i d = none := by
          simp [prefixTile,serialTile,hi,final_port μ p s hs,hd,
            show d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
                (point (prefixPoints 31 0 (keyOf s)) i)
              (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hin]
        simp [indexedIncoming,hface]

/-- The fork's incoming neighbor and upper cap block its two other live faces. -/
theorem fork_step (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing
        (keyOf s) = true) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied μ p s (count s))
      ⟨sourceMove μ p s (count s),zm,sourceMove μ p s (count s+1)⟩ := by
  refine ⟨?_,future_vacant μ p s hs _ _ (by omega) (by omega),?_,?_⟩
  · rw [source_fork,source_lower,lowerMove_position]
    change nbr (pos 31 8 5) zm = pos 31 8 4
    decide
  · rw [source_fork,source_lower]
    have hf : (forkMove μ p s).2 zm = some (.route μ p (keyOf s) (.lowerStart true)) := by
      simp [forkMove,tailForkTile,zm,xp]
    simp only [indexedIncoming,hf,hpositive,↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (_,_) t]
    rw [hstock,← Tile.Construction.Family.Family.mem_fibre]
    change t ∈ delayFamily.fibre zp (some (.route μ p (keyOf s) (.lowerStart true))) ↔ _
    rw [Tile.Construction.Passes.Delay.SegmentStarts.delayFamily_lowerStart_fibre μ p s hs true]
    rfl
  · intro d hd
    rw [source_fork]
    by_cases hx : d = xp
    · left; subst d
      have hn : 0 < count s := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos
          31 0 (keyOf s) (live s hs)
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨count s-1,Finset.mem_range.mpr (by omega),?_⟩
      rw [last_position μ p s hs ⟨count s-1,by omega⟩ (by change count s-1+1 = count s; omega)]
      change pos 32 8 5 = nbr (pos 31 8 5) xp
      decide
    · by_cases hz : d = zp
      · left; subst d
        apply Finset.mem_union_left
        change nbr (pos 31 8 5) zp ∈ {pos 31 1 0,pos 31 8 6}
        rw [show nbr (pos 31 8 5) zp = pos 31 8 6 by decide]
        simp
      · right
        have hf : (forkMove μ p s).2 d = none := by simp [forkMove,tailForkTile,hx,hd,hz]
        simp [indexedIncoming,hf]

/-- The whole continuing source route is checked with exactly the producer and cap blockers. -/
theorem continuing_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing
        (keyOf s) = true) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 1 0,pos 31 8 6} (sourceMoves μ p s) := by
  rw [source_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s) (occupied μ p s) (count s+2)
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => by
      by_cases hi : k < count s
      · exact prefix_step S hstock hpositive μ p s hs ⟨k,hi⟩
      · have he : k = count s := by omega
        subst k
        exact ⟨zm,fork_step S hstock hpositive μ p s hs⟩)
    (count s+2) 0 (by omega)
  simpa [occupied,rangeOccupied,←List.range_eq_range'] using h

#print axioms fork_step
#print axioms continuing_route_ok
#print axioms prefix_step
end Tile.Construction.Passes.Delay.ContinuingConsumer
