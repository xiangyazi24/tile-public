/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Probe.StationChain
import Tile.Construction.Chain.Render
import Tile.Construction.FrameZero.ProbeTailOwnFibre
import Tile.Construction.FrameZero.ProbeSemantics
import Tile.Construction.Passes.Lift.ProbeTransition
import Tile.Construction.Probe.RowReset

/-! # Forward bonds of the installed PROBE intake chronology

The typed station chain retains each current state and its actual successor. A shared
nonterminal port survives the source terminal-fork repair; its closed spelling then survives
the installed seam repair, even when that repair changes another face of the fork.
-/
set_option autoImplicit false
namespace Tile.Construction.Probe.ForwardChain
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain
open Tile.Construction.Prefix.ProbeReader (Label physicalSpell labelSpell)
open Tile.Construction.Probe.StationChain (FLink NonTerm)
open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.ProbeTailRoutePt
  (cp nbr_xp nbr_xm nbr_yp nbr_ym nbr_zp nbr_zm)
open Tile.Construction.Prefix.ProbeTailRouteProbeGeom
open Tile.Construction.Probe.TailRouteProbeDecoder
open Tile.Construction.FrameZero.ProbeTailRouteProbeChain
open Tile.Construction.Probe.StationChain
open Tile.Construction.Prefix.ProbeState (State step)
open Tile.Construction.Prefix.ProbeReader
  (Parity Label transition rawTile readerPiece readerPos)
open Tile.Construction.Prefix.ProbeStore
  (tile2 startTile startSecondTile bridgeStartTile northCornerTile
   northRunCount sourceStartY sourceStoreY storeX start_to_store)
open Tile.Construction.Prefix.ProbeStationShift
  (storeBridge returnBridge store_bridge_bond)
open Tile.Construction.Prefix.ProbeNativeReturn
  (returnPoints evenReturnPoints oddReturnPoints)
open Tile.Construction.Prefix.ProbeGuide
  (guideTile guidePiece thisPoint incoming outgoing guide_port_match)
open Tile.Construction.Prefix.ProbeStation
  (forkTile stationPiece fork_guide_bond fork_launch_port)


attribute [local simp] opp_xp opp_xm opp_yp opp_ym opp_zp opp_zm


private structure Span (xs : List TMove) (a z : TMove) : Prop where
  chain : List.IsChain FLink xs
  head : xs.head? = some a
  last : xs.getLast? = some z


private theorem Span.one (a : TMove) : Span [a] a a :=
  ⟨List.isChain_singleton a, rfl, rfl⟩


private theorem Span.join {xs ys : List TMove} {a z b w : TMove}
    (hx : Span xs a z) (hy : Span ys b w) (hzw : FLink z b) :
    Span (xs ++ ys) a w := by
  refine ⟨chain_join z b hx.chain hy.chain hx.last hy.head hzw, ?_, ?_⟩
  · simp [List.head?_append, hx.head]
  · simp [List.getLast?_append, hy.last]


private theorem two_link {a c : Position 3} {di o co : Direction 3}
    {lin mid lout : Label}
    (hg : nbr a o = c) (hd : di ≠ o) (hn : NonTerm mid) :
    FLink (a, tile2 di lin o mid)
      (c, tile2 o.opposite mid co lout) :=
  fl o mid hg (tile2_out' di o lin mid hd.symm)
    (tile2_in o.opposite co mid lout) hn


private def sa (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos 0 (sourceStartY b) 0, startTile p s b)


private def sc (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos (storeX p) (sourceStartY b) 2, northCornerTile p s b)


private def runMove (p : Parity) (s : State) (b : Bool) (i : Nat) : TMove :=
  (runP p b i, runNF (transition p s b) i)


private def termFirst (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos (storeX p) (sourceStoreY (step s b).1 + 1) 2,
    termNF (transition p s b))


private def termLast (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos 2 (sourceStoreY (step s b).1 + 1) 0,
    tile2 zp
      (if p then .north (.oddRepair (transition p s b) 4)
       else .north (.evenDrop (transition p s b) 1))
      xp (.north (.returnPath (transition p s b) 0)))


private def loFirst (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos (if p then 7 else 5) 1 0, loNF p (step s b).2 0)


private def loLast (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos 7 1 0, loNF p (step s b).2 (if p then 0 else 2))


private def gm (p : Parity) (q : State) (i : Fin 63) : TMove :=
  (cp (thisPoint i), guideTile p q i)


/-! The start and terminal contain only a fixed number of two-label tiles. -/


private theorem start_chain (p : Parity) (s : State) (b : Bool) :
    List.IsChain FLink (startL p s b) := by
  cases p <;> simp only [startL, Bool.false_eq_true, ↓reduceIte]
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩
    all_goals
      simp only [startTile, startSecondTile, bridgeStartTile, northCornerTile,
        Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_zp, nbr_xm, nbr_xp, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩
    all_goals
      simp only [startTile, startSecondTile, bridgeStartTile, northCornerTile,
        Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_zp, nbr_xm, nbr_xp, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _


private theorem start_span (p : Parity) (s : State) (b : Bool) :
    Span (startL p s b) (sa p s b) (sc p s b) := by
  refine ⟨start_chain p s b, ?_, ?_⟩
  · cases p <;> rfl
  · cases p <;> rfl


private theorem reader_start (p : Parity) (s : State) (b : Bool) :
    FLink (readerPos b .branchLow, rawTile p s b .branchLow) (sa p s b) := by
  refine fl xm (.north (.sa p s b)) ?_ ?_ ?_ (nt_north _)
  · cases b <;>
      simp [sa, readerPos, Tile.Construction.Prefix.PrefixStructuralReader.readerPos, sourceStartY,
        nbr_xm, pos_eq_iff]
  · cases b <;> simp [rawTile, xm, yp, ym]
  · change startTile p s b xp = _
    exact start_to_store p s b


private theorem count_pos (b w : Bool) : 0 < northRunCount b w := by
  cases b <;> cases w <;> norm_num [northRunCount]


private theorem run_step (p : Parity) (s : State) (b : Bool) (i : Nat)
    (hi : i + 1 < kOf (transition p s b)) :
    FLink (runMove p s b i) (runMove p s b (i + 1)) := by
  have hn : i + 1 ≠ kOf (transition p s b) := by omega
  refine fl yp (.north (.northPath (transition p s b) (i + 1))) ?_ ?_ ?_
    (nt_north _)
  · simp [runMove, runP, nbr_yp, pos_eq_iff, Nat.cast_add, add_assoc]
  · simp [runMove, runNF, tile2, hn, yp, ym]
  · simp [runMove, runNF, tile2]


private theorem run_span (p : Parity) (s : State) (b : Bool) :
    Span (runL p s b) (runMove p s b 0)
      (runMove p s b (kOf (transition p s b) - 1)) := by
  have hk : 0 < kOf (transition p s b) := count_pos b (step s b).1
  change Span ((List.range (kOf (transition p s b))).map (runMove p s b)) _ _
  exact ⟨range_chain _ _ (run_step p s b),
    head_range_map _ hk _, last_range_map _ hk _⟩


private theorem corner_run (p : Parity) (s : State) (b : Bool) :
    FLink (sc p s b) (runMove p s b 0) := by
  refine fl yp (.north (.northPath (transition p s b) 0)) ?_ ?_ ?_ (nt_north _)
  · simp [sc, runMove, runP, nbr_yp, pos_eq_iff]
  · simp [sc, northCornerTile, tile2, yp, zm]
  · simp [runMove, runNF, tile2]


private theorem run_store_bridge (p : Parity) (s : State) (b : Bool) :
    FLink (runMove p s b (kOf (transition p s b) - 1)) (storeBridge p s b) := by
  have hk : 0 < kOf (transition p s b) := count_pos b (step s b).1
  have hl : kOf (transition p s b) - 1 + 1 = kOf (transition p s b) := by omega
  have hcast : ((kOf (transition p s b) - 1 : Nat) : Int) + 1 =
      (kOf (transition p s b) : Int) := by exact_mod_cast hl
  have hc : sourceStartY b + (kOf (transition p s b) : Int) =
      sourceStoreY (step s b).1 - 1 := run_count b (step s b).1
  change sourceStartY b + (kOf (transition p s b) : Int) = sourceStoreY (step s b).1 - 1 at hc
  refine fl yp (.north (.bridge (transition p s b) 0 false)) ?_ ?_ ?_ (nt_north _)
  · change nbr (runP p b (kOf (transition p s b) - 1)) yp =
      pos (storeX p) (sourceStoreY (step s b).1) 2
    have hcell : sourceStartY b + 1 + ((kOf (transition p s b) - 1 : Nat) : Int) + 1 =
        sourceStoreY (step s b).1 := by omega
    simpa only [runP, nbr_yp, hcell]
  · simp [runMove, runNF, tile2, hl, yp, ym]
  · simp [storeBridge, tile2]


private theorem term_chain (p : Parity) (s : State) (b : Bool) :
    List.IsChain FLink (termL p s b) := by
  cases p <;> simp only [termL, Bool.false_eq_true, ↓reduceIte]
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩⟩
    all_goals
      simp only [termNF, transition, Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_xp, nbr_zm, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩⟩⟩
    all_goals
      simp only [termNF, transition, Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_xp, nbr_zm, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _


private theorem term_span (p : Parity) (s : State) (b : Bool) :
    Span (termL p s b) (termFirst p s b) (termLast p s b) := by
  refine ⟨term_chain p s b, ?_, ?_⟩
  · cases p <;> rfl
  · cases p <;> rfl


private theorem bridge_term (p : Parity) (s : State) (b : Bool) :
    FLink (storeBridge p s b) (termFirst p s b) := by
  refine fl yp (.north (.bridge (transition p s b) 0 true)) ?_
    (store_bridge_bond p s b) ?_ (nt_north _)
  · simp [storeBridge, termFirst, nbr_yp, pos_eq_iff]
  · cases p <;> simp [termFirst, termNF, transition, tile2]


/-! The return path: no unfolding of its internal point census. -/


private theorem ret_input (p : Parity) (s : State) (b : Bool) (i : Nat) :
    (retMove p s b i).2 (rin p (step s b).1 i) =
      some (if i = cDown p (step s b).1 + 1 then
        .north (.bridge (transition p s b) 1 true)
      else .north (.returnPath (transition p s b) i)) := by
  change retNF (transition p s b) i (rin p (step s b).1 i) = _
  rw [retNF_tr]
  exact tile2_in _ _ _ _


private theorem ret_output (p : Parity) (s : State) (b : Bool) (i : Nat)
    (hi : i < rlen p (step s b).1) :
    (retMove p s b i).2 (rout p (step s b).1 i) =
      some (if i = cDown p (step s b).1 then
        .north (.bridge (transition p s b) 1 false)
      else if i + 1 < rlen p (step s b).1 then
        .north (.returnPath (transition p s b) (i + 1))
      else .north (.lo p (step s b).2 0)) := by
  change retNF (transition p s b) i (rout p (step s b).1 i) = _
  rw [retNF_tr]
  exact tile2_out' _ _ _ _ (ret_in_ne_out p (step s b).1 i hi).symm


private theorem ret_step (p : Parity) (s : State) (b : Bool) (i : Nat)
    (hi : i + 1 < rlen p (step s b).1) (hc : i ≠ cDown p (step s b).1) :
    FLink (retMove p s b i) (retMove p s b (i + 1)) := by
  have hc' : i + 1 ≠ cDown p (step s b).1 + 1 := by omega
  refine fl (rout p (step s b).1 i)
    (.north (.returnPath (transition p s b) (i + 1)))
    (ret_adj p (step s b).1 i hi hc) ?_ ?_ (nt_north _)
  · rw [ret_output p s b i (by omega)]
    simp [hc, hi]
  · rw [← ret_in_succ p (step s b).1 i hi, ret_input]
    simp [hc', hc]


private theorem retA_span (p : Parity) (s : State) (b : Bool) :
    Span (retA p s b) (retMove p s b 0)
      (retMove p s b (cDown p (step s b).1)) := by
  have hc := cDown_lt p (step s b).1
  unfold retA
  refine ⟨range_chain _ _ ?_, head_range_map _ (by omega) _, ?_⟩
  · intro i hi
    exact ret_step p s b i (by omega) (by omega)
  · simpa using last_range_map (cDown p (step s b).1 + 1)
      (by omega) (retMove p s b)


private theorem retB_span (p : Parity) (s : State) (b : Bool) :
    Span (retB p s b) (retMove p s b (cDown p (step s b).1 + 1))
      (retMove p s b (rlen p (step s b).1 - 1)) := by
  have hc := cDown_lt p (step s b).1
  let d := cDown p (step s b).1 + 1
  let n := rlen p (step s b).1 - d
  have hn : 0 < n := by dsimp [n, d]; omega
  change Span ((List.range n).map (fun j => retMove p s b (d + j))) _ _
  refine ⟨range_chain n _ ?_, ?_, ?_⟩
  · intro i hi
    have hi' : d + i + 1 < rlen p (step s b).1 := by
      dsimp [n, d] at hi ⊢
      omega
    have hd : d + i ≠ cDown p (step s b).1 := by dsimp [d]; omega
    simpa only [Nat.add_assoc] using ret_step p s b (d + i) hi' hd
  · simpa using head_range_map n hn (fun j => retMove p s b (d + j))
  · have he : d + (n - 1) = rlen p (step s b).1 - 1 := by
      dsimp [n, d]
      omega
    simpa only [he] using last_range_map n hn (fun j => retMove p s b (d + j))


private theorem ret_into_bridge (p : Parity) (s : State) (b : Bool) :
    FLink (retMove p s b (cDown p (step s b).1)) (returnBridge p s b) := by
  have hc := cDown_lt p (step s b).1
  refine fl ym (.north (.bridge (transition p s b) 1 false))
    (ret_bridge_in p (step s b).1) ?_ ?_ (nt_north _)
  · rw [← rout_cDown p (step s b).1, ret_output p s b _ (by omega)]
    simp
  · simp [returnBridge, tile2]


private theorem ret_out_of_bridge (p : Parity) (s : State) (b : Bool) :
    FLink (returnBridge p s b) (retMove p s b (cDown p (step s b).1 + 1)) := by
  refine fl ym (.north (.bridge (transition p s b) 1 true))
    (ret_bridge_out p (step s b).1) ?_ ?_ (nt_north _)
  · simp [returnBridge, tile2, ym, yp]
  · rw [opp_ym, ← rin_cIn p (step s b).1, ret_input]
    simp


/-- Only endpoints of the existing four polylines are reduced here. -/
private theorem ret_zero_cell (p w : Bool) :
    rcell p w 0 = pos 3 (sourceStoreY w + 1) 0 := by
  cases p <;> cases w <;> rfl


private theorem ret_last_cell (p w : Bool) :
    rcell p w (rlen p w - 1) = pos (if p then 6 else 4) 1 0 := by
  cases p <;> cases w <;> rfl


private theorem term_ret (p : Parity) (s : State) (b : Bool) :
    FLink (termLast p s b) (retMove p s b 0) := by
  refine fl xp (.north (.returnPath (transition p s b) 0)) ?_ ?_ ?_ (nt_north _)
  · change nbr (pos 2 (sourceStoreY (step s b).1 + 1) 0) xp =
      rcell p (step s b).1 0
    rw [ret_zero_cell, nbr_xp]
    rfl
  · change (tile2 zp
      (if p then .north (.oddRepair (transition p s b) 4)
        else .north (.evenDrop (transition p s b) 1))
      xp (.north (.returnPath (transition p s b) 0))) xp = _
    exact tile2_out' _ _ _ _ (by simp [xp, zp])
  · change (retMove p s b 0).2 xm = _
    rw [← rin_zero p (step s b).1, ret_input]
    simp


/-! The LO tail and the guide. -/


private theorem lo_span (p : Parity) (s : State) (b : Bool) :
    Span (loL p s b) (loFirst p s b) (loLast p s b) := by
  refine ⟨?_, ?_, ?_⟩
  · cases p <;> simp only [loL, Bool.false_eq_true, ↓reduceIte]
    · refine List.isChain_cons_cons.mpr ⟨?_,
        List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩
      all_goals
        simp only [loNF, Bool.false_eq_true, ↓reduceIte,
          Nat.reduceEqDiff, or_false, false_and]
        apply two_link
        · simp [nbr_xp, pos_eq_iff]
        · simp [xm, xp]
        · exact nt_north _
    · exact List.isChain_singleton _
  · cases p <;> rfl
  · cases p <;> rfl


private theorem ret_lo (p : Parity) (s : State) (b : Bool) :
    FLink (retMove p s b (rlen p (step s b).1 - 1)) (loFirst p s b) := by
  have hp := rlen_pos p (step s b).1
  have hc := cDown_lt p (step s b).1
  have hd : rlen p (step s b).1 - 1 ≠ cDown p (step s b).1 := by omega
  have hn : ¬ (rlen p (step s b).1 - 1 + 1 < rlen p (step s b).1) := by omega
  refine fl xp (.north (.lo p (step s b).2 0)) ?_ ?_ ?_ (nt_north _)
  · change nbr (rcell p (step s b).1 (rlen p (step s b).1 - 1)) xp =
      pos (if p then 7 else 5) 1 0
    rw [ret_last_cell]
    cases p <;> simp [nbr_xp, pos_eq_iff]
  · rw [← rout_last p (step s b).1, ret_output p s b _ (by omega)]
    simp [hd, hn]
  · simp [loFirst, loNF, tile2]


private theorem guide_input (p : Parity) (q : State) (i : Fin 63) :
    guideTile p q i (gin i) = some (.guide p q (incoming i)) := by
  simp [guideTile, gin]


private theorem guide_output (p : Parity) (q : State) (i : Fin 63) :
    guideTile p q i (gout i) = some (.guide p q (outgoing i)) := by
  change (if gout i = gin i then some (Label.guide p q (incoming i))
    else if gout i = gout i then some (Label.guide p q (outgoing i)) else none) = _
  simp [(guide_in_ne_out i).symm]


private theorem guide_step (p : Parity) (q : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    FLink (gm p q i) (gm p q ⟨i.val + 1, hi⟩) := by
  refine fl (gout i) (.guide p q (outgoing i)) (guide_adj i hi)
    (guide_output p q i) ?_ (nt_guide _ _ _)
  change guideTile p q ⟨i.val + 1, hi⟩ (gout i).opposite = _
  rw [← guide_in_succ i hi, guide_input]
  exact congrArg some (guide_port_match p q i hi).symm


private theorem guide_span (p : Parity) (q : State) :
    Span (guidePiece p q) (gm p q 0) (gm p q 62) := by
  change Span ((List.finRange 63).map (gm p q)) _ _
  refine ⟨?_, ?_, ?_⟩
  · refine List.isChain_iff_getElem.mpr fun i hi => ?_
    have hi' : i + 1 < 63 := by simpa using hi
    simpa using guide_step p q ⟨i, by omega⟩ hi'
  · rw [List.head?_map]
    rfl
  · rw [List.getLast?_map]
    rfl


private theorem lo_guide (p : Parity) (s : State) (b : Bool) :
    FLink (loLast p s b) (gm p (step s b).2 0) := by
  refine fl xp (.guide p (step s b).2 .entrance) ?_ ?_ ?_ (nt_guide _ _ _)
  · change nbr (pos 7 1 0) xp = cp (thisPoint 0)
    rw [guide_first, nbr_xp]
    rfl
  · cases p <;> simp [loLast, loNF, tile2, xp, xm]
  · change guideTile p (step s b).2 0 xm = _
    rw [← gin_zero, guide_input]
    rfl


private theorem guide_fork (p : Parity) (s : State) (b : Bool) :
    FLink (gm p (step s b).2 62) (pos 31 1 0, forkTile p s b) := by
  refine fl xp (.guide p (step s b).2 .fork) ?_ ?_ ?_ (nt_guide _ _ _)
  · change nbr (cp (thisPoint 62)) xp = pos 31 1 0
    rw [guide_last]
    change nbr (pos 30 1 0) xp = _
    rw [nbr_xp]
    rfl
  · change guideTile p (step s b).2 62 xp = _
    rw [← gout_last, guide_output]
    rfl
  · change forkTile p s b xm = _
    exact fork_guide_bond p s b


/-- The exact requested typed, nonterminal-labelled forward chain. -/
theorem station_chain (p : Tile.Construction.Prefix.ProbeReader.Parity)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    List.IsChain Tile.Construction.Probe.StationChain.FLink
      (Tile.Construction.Prefix.ProbeStation.stationPiece p s b) := by
  have hReader : Span (readerPiece p s b)
      (readerPos b .lu, rawTile p s b .lu)
      (readerPos b .branchLow, rawTile p s b .branchLow) :=
    ⟨reader_chain p s b, rfl, rfl⟩
  have h := hReader.join (start_span p s b) (reader_start p s b)
  have h := h.join (run_span p s b) (corner_run p s b)
  have h := h.join (Span.one (storeBridge p s b)) (run_store_bridge p s b)
  have h := h.join (term_span p s b) (bridge_term p s b)
  have h := h.join (retA_span p s b) (term_ret p s b)
  have h := h.join (Span.one (returnBridge p s b)) (ret_into_bridge p s b)
  have h := h.join (retB_span p s b) (ret_out_of_bridge p s b)
  have h := h.join (lo_span p s b) (ret_lo p s b)
  have h := h.join (guide_span p (step s b).2) (lo_guide p s b)
  have h := h.join (Span.one (pos 31 1 0, forkTile p s b)) (guide_fork p s b)
  rw [station_eq]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h.chain


/-- A raw boundary lemma: the next station's translated LU, not another
LO-tail continuation. Source/installation transport is separate. -/
theorem station_next_reader (p : Parity) (s : State) (b b' : Bool) :
    FLink (pos 31 1 0, forkTile p s b)
      (pos 31 1 1, rawTile p (step s b).2 b' .lu) := by
  refine fl zp (.north (.lo p (step s b).2 3)) ?_
    (fork_launch_port p s b) ?_ (nt_north _)
  · rw [nbr_zp]
    rfl
  · change rawTile p (step s b).2 b' .lu zm = _
    simp [rawTile]




theorem station_head (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).head? = some (readerPos b .lu, rawTile p s b .lu) := by
  rw [station_eq]
  simp only [List.head?_append]
  rfl

theorem station_last (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).getLast? = some (pos 31 1 0, forkTile p s b) := by
  have he : stationPiece p s b =
      (readerPiece p s b ++ startL p s b ++ runL p s b ++ [storeBridge p s b] ++
        termL p s b ++ retA p s b ++ [returnBridge p s b] ++ retB p s b ++
        loL p s b ++ guidePiece p (step s b).2) ++ [(pos 31 1 0, forkTile p s b)] := by
    rw [station_eq]
    simp only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append]
  rw [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]

/-- The final actual station choice, preserving its entered state and input bit. -/
def lastPair : State → Bool → List Bool → State × Bool
  | s, b, [] => (s, b)
  | s, b, b' :: w => lastPair (step s b).2 b' w


/-- The final structural station follows the existing checked control translation. -/
theorem lastPair_result_numeric (q : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool)
    (w : List Bool) :
    (step (lastPair (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b w).1
      (lastPair (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b w).2).2 =
      Tile.Construction.Passes.Lift.ProbeState.sourceState
          (Tile.Construction.Probe.Word.prun q (b :: w)).2 := by
  induction w generalizing q b with
  | nil => exact (Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b).symm
  | cons b' w ih =>
    change (step (lastPair (step (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 b'
        w).1
      (lastPair (step (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 b' w).2).2 =
        Tile.Construction.Passes.Lift.ProbeState.sourceState
            (Tile.Construction.Probe.Word.prun (Tile.Construction.Prefix.Q6serGen.pdelta q b).2
            (b' :: w)).2
    rw [← Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b]
    exact ih (Tile.Construction.Prefix.Q6serGen.pdelta q b).2 b'

theorem lastPair_probeWord (ds : List Bool) (hds : ds ≠ []) :
    (step (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).1
      (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).2).2 =
      .done (Tile.Construction.Probe.Word.decr true ds).2 := by
  have h := lastPair_result_numeric Tile.Construction.Prefix.Q6serGen.pInitial true
      (Tile.Construction.Probe.Word.probeWord ds).tail
  change (step (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).1
      (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).2).2 =
      Tile.Construction.Passes.Lift.ProbeState.sourceState
          (Tile.Construction.Probe.Word.prun Tile.Construction.Prefix.Q6serGen.pInitial
          (Tile.Construction.Probe.Word.probeWord ds)).2 at h
  rw [Tile.Construction.Probe.Word.probe_pass_word ds hds] at h
  have hd (borrow : Bool) : Tile.Construction.Passes.Lift.ProbeState.sourceState
      (Tile.Construction.Prefix.Q6serGen.pDone borrow) = .done borrow := by
    cases borrow <;> rfl
  exact h.trans (hd _)

noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The source repair preserves every typed shared face other than its terminal reset port. -/
theorem repaired_nonterm_face (t : PhysicalTile 3 Label) (e : Direction 3) (l : Label)
    (hl : t e = some l) (hnt : NonTerm l) :
    Tile.Construction.FrameZero.Probe.repair (physicalSpell t) e = some (labelSpell l) := by
  have hs : physicalSpell t e = some (labelSpell l) := by
    simp only [physicalSpell, hl, Option.map_some]
  by_cases he : e = Tile.Checker.TreeStock.yp
  · subst e
    have hf : Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨-, p, hp⟩ :=
        Tile.Construction.FrameZero.ProbeSemantics.terminalFork_physicalSpell_iff t |>.mp h
      exact hnt p (Option.some.inj (hl.symm.trans hp))
    simpa only [Tile.Construction.FrameZero.Probe.repair, hf, Bool.false_eq_true, ↓reduceIte] using
        hs
  · unfold Tile.Construction.FrameZero.Probe.repair
    split_ifs
    · simpa only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork, if_neg he] using hs
    · exact hs

/-- Installed seam repair preserves the closed spelling of an internal typed face. -/
theorem stationTile_face (side : Fin 4) (t : PhysicalTile 3 Label) (e : Direction 3)
    (l : Label) (hl : t e = some l) (hnt : NonTerm l) :
    Tile.Construction.Prefix.ProbeTailDrivers.stationTileS side t
        (Tile.Construction.Family.OwnedFrame.turnJ (side + 2) e) =
      some (Tile.Construction.Frames.Frozen.label (side + 2) (labelSpell l)) := by
  exact Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face (side + 2)
    (Tile.Construction.FrameZero.Probe.repair (physicalSpell t)) e (labelSpell l)
    (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped l).2
        (repaired_nonterm_face t e l hl hnt)

/-- A typed forward station bond gives the actual positive bond after both repairs. -/
theorem installed_link (c : ReceiverContext code) (v : Position 3)
    {a b : PhysicalMove 3 Label} (h : FLink a b) :
    Link hcode hseed
      (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
          c.side a.2)
      (c.place (Position.translate v b.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
          c.side b.2) := by
  obtain ⟨out, hp, l, ha, hb, hnt⟩ := h
  have hback : Position.translate out.opposite.step b.1 = a.1 := by
    rw [← hp]
    exact nbr_nbr_opposite a.1 out
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn out.opposite, ?_, ?_⟩
  · rw [← place_step]
    have hv : Position.translate out.opposite.step (Position.translate v b.1) =
        Position.translate v a.1 := by
      rw [← hback]
      simp only [Position.translate]
      abel
    rw [hv]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn (labelSpell l), ?_, ?_, strength_pos _⟩
    · exact stationTile_face c.side b.2 out.opposite l hb hnt
    · rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp, Direction.opposite_opposite]
      exact stationTile_face c.side a.2 out l ha hnt

/-- Whole typed chains transport without requiring terminal forks to be fixed tiles. -/
theorem installed_chain (c : ReceiverContext code) (v : Position 3)
    (route : List (PhysicalMove 3 Label)) (hc : List.IsChain FLink route) :
    List.IsChain (Link hcode hseed) (route.map fun a =>
      (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
          c.side a.2)) :=
  (List.isChain_map _).mpr (hc.imp fun _ _ h => installed_link c v h)


def placedMove (c : ReceiverContext code) (v : Position 3)
    (a : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS c.side
      a.2)

def placedPlacement (c : ReceiverContext code) (v : Position 3)
    (a : (Tile.Construction.Tower.History.simulator code hcode hseed).Placement) :
        PhysicalMove 3 String :=
  (c.place (Position.translate v a.position), a.tile)

theorem probe_station_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (k : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).stationSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s b k).map
          (placedPlacement c v) =
    (stationPiece (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b).map
      (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
          c.side p).origin k))) := by
  simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
      Tile.Construction.Passes.Driver.Driver.placed, List.map_map]
  have ht : (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).template s b =
      (stationPiece (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b).map (fun a =>
        (a.1, Tile.Construction.Prefix.ProbeTailDrivers.stationTileS c.side a.2)) := by
    dsimp only [Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS]
  rw [ht, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate _ a.1)) =
      c.place (Position.translate (Position.translate v _) a.1)
    congr 1
    simp only [Position.translate]
    abel
  · rfl

theorem probe_pass_cons (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : State) (b : Bool) (w : List Bool) :
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s (b :: w) =
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).stationSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s b w.length ++
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) (step s b).2 w :=
  (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule_cons _ s b w

theorem probe_pass_nil (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : State) :
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s [] = [] :=
  Tile.Construction.Passes.Driver.Driver.passSchedule.eq_1 ..

theorem placed_station_head (c : ReceiverContext code) (v : Position 3)
    (p : Parity) (s : State) (b : Bool) :
    ((stationPiece p s b).map (placedMove c v)).head? =
      some (placedMove c v (readerPos b .lu, rawTile p s b .lu)) := by
  rw [List.head?_map, station_head]
  rfl

theorem placed_station_last (c : ReceiverContext code) (v : Position 3)
    (p : Parity) (s : State) (b : Bool) :
    ((stationPiece p s b).map (placedMove c v)).getLast? =
      some (placedMove c v (pos 31 1 0, forkTile p s b)) := by
  rw [List.getLast?_map, station_last]
  rfl

theorem probe_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s (b :: w)).map
          (placedPlacement c v)).head? =
    some
        (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
        c.side p).origin w.length))
      (readerPos b .lu, rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b .lu)) := by
  rw [probe_pass_cons, List.map_append, probe_station_eq, List.head?_append,
    placed_station_head]
  rfl

theorem probe_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s (b :: w)).map
          (placedPlacement c v)).getLast? =
    some (placedMove c v (pos 31 1 0,
      forkTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (lastPair s b w).1
          (lastPair s b w).2)) := by
  induction w generalizing s b with
  | nil =>
    rw [probe_pass_cons, List.map_append, probe_pass_nil, List.map_nil, List.append_nil,
      probe_station_eq, placed_station_last]
    have hz : Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        p).origin 0) = v := by
      change Position.translate v 0 = v
      funext a
      simp [Position.translate]
    simp only [List.length_nil]
    rw [hz]
    rfl
  | cons b' w ih =>
    rw [probe_pass_cons, List.map_append, List.getLast?_append, ih]
    rfl

theorem probe_column_seam (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b b' : Bool) (k : Nat) :
    Link hcode hseed
      (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
          c.side p).origin (k + 1)))
        (pos 31 1 0, forkTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b))
      (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
          c.side p).origin k))
        (readerPos b' .lu, rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (step s b).2
            b' .lu)) := by
  have h := installed_link (hcode := hcode) (hseed := hseed) c
    (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).origin
        (k + 1)))
    (station_next_reader (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b b')
  have he :
      placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
      c.side p).origin k))
      (readerPos b' .lu, rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (step s b).2
          b' .lu) =
      (c.place (Position.translate
        (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
            p).origin (k + 1))) (pos 31 1 1)),
        Tile.Construction.Prefix.ProbeTailDrivers.stationTileS c.side
          (rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (step s b).2 b' .lu)) := by
    apply Prod.ext
    · change c.place (Position.translate (Position.translate v _) (pos (-1) 1 1)) =
        c.place (Position.translate (Position.translate v _) (pos 31 1 1))
      congr 1
      rw [Tile.Construction.Passes.Driver.Driver.origin_succ]
      change Position.translate (Position.translate v _) (pos (-1) 1 1) =
        Position.translate (Position.translate v (Position.translate (pos (-32) 0 0) _))
            (pos 31 1 1)
      funext a
      fin_cases a <;> dsimp [Position.translate, pos] <;> omega
    · rfl
  rw [he]
  exact h

theorem probe_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (w : List Bool) :
    List.IsChain (Link hcode hseed)
      (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
        (Tile.Construction.Tower.History.simulator code hcode hseed) s w).map
            (placedPlacement c v)) := by
  induction w generalizing s with
  | nil => exact List.isChain_nil
  | cons b w ih =>
    rw [probe_pass_cons, List.map_append, probe_station_eq]
    have hc := installed_chain (hcode := hcode) (hseed := hseed) c
      (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
          p).origin w.length))
      _ (station_chain (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b)
    cases w with
    | nil =>
      rw [probe_pass_nil, List.map_nil, List.append_nil]
      exact hc
    | cons b' w =>
      exact chain_join _ _ hc (ih (step s b).2)
        (placed_station_last c _ _ s b) (probe_pass_head c v p (step s b).2 b' w)
        (probe_column_seam c v p s b b' w.length)

#print axioms station_chain
#print axioms station_next_reader
#print axioms repaired_nonterm_face
#print axioms stationTile_face
#print axioms installed_chain
#print axioms probe_pass_chain
#print axioms lastPair_probeWord

end
end Tile.Construction.Probe.ForwardChain
