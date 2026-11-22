/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.StripWriters
import Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

/-!
# OUT → LIFT₁: the next strip is written by the completed OUT pass

The BTERM gate of an actual completed OUT pass hands its output word
`exit.trace.writtenPrefix ++ [exit.trace.row.bp]` to LIFT₁ in `gate.frame.shift (0,17,0)`.

* `prefix_writer`: every earlier source cell of an actual registered outgoing occurrence (OUT
  stations included: pending refinement keeps the committed prefix) has an actual registered
  writer of the same run context and frame;
* `out_station_zero`, `out_station_prev`, `out_chain`: from the completed final OUT station, every
  earlier column has an actual completed registered station whose output prefix is a prefix of the
  final output (`PieceJoin.outNext`'s written relation, unchanged by pending refinement);
* read `c`: the CBP store slot `(2,17|19,0)` of station `c` with its written bit
  (`Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbp_store_mem`); exit / cap / stop: the
  BTERM body is the keyed return body `Tile.Construction.Passes.Out.BtermLiftJ.bodyM`
  (`Tile.Construction.Travel.StripWriters.bodyM_cells`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.BlockedOccupied
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingStationChain
open Tile.Construction.Passes.Out.OutgoingStripCover
open Tile.Construction.Passes.Tdn.StripWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem pending_context {parent child : Occurrence} (h : PendingRefinement parent child) :
    parent.source.context = child.source.context := by
  unfold PendingRefinement at h
  split at h
  · rename_i w d p c before w' d' p' c' after hp hc
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rw [hp, hc]
    rfl
  · exact h.elim

/-- **Prefix writers.** Every earlier source cell of an actual registered outgoing occurrence has an
actual registered writer of the same run context and frame, not later. -/
theorem prefix_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (k : Nat) (m : StringMove), (r.source.moves r.frame.turn)[k]? = some m →
        k ≤ r.index.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source.context = r.source.context ∧ w.frame = r.frame ∧
          w.position = r.frame.place m.1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered k m hm hk
    by_cases same : k = r.index.val
    · refine ⟨p, le_rfl, r, registered, rfl, rfl, ?_⟩
      unfold Occurrence.position Occurrence.localMove
      subst same
      rw [List.getElem?_eq_getElem r.index.isLt] at hm
      rw [Option.some.inj hm]
    have positive : 0 < r.index.val := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        have := outgoingJoin_first successor.graph
        omega
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨hf, hi, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · have hm' : (previous.source.moves previous.frame.turn)[k]? = some m := by
            rw [hs, hf]; exact hm
          obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent k m hm' (by omega)
          exact ⟨a, le_trans ha (le_of_lt earlier), w, hw, ws.trans (congrArg _ hs),
            wf.trans hf, by rw [wpos, hf]⟩
        · have htake := congrArg (fun l : List StringMove => l[k]?) (outgoing_pending refine)
          have hk' : k < previous.index.val + 1 := by omega
          simp only [List.getElem?_take, hk', if_true] at htake
          have hm' : (previous.source.moves previous.frame.turn)[k]? = some m := by
            rw [htake]; exact hm
          obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent k m hm' (by omega)
          exact ⟨a, le_trans ha (le_of_lt earlier), w, hw, ws.trans (pending_context refine),
            wf.trans hf, by rw [wpos, hf]⟩
        · omega
        · omega

/-- Descending an actual registered OUT station to its index-zero registration keeps the
column and the inherited output prefix. -/
theorem out_station_zero {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c),
        r.source = .outStation word side odd c trace →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (r0 : Occurrence) (c0 : Fin word.bits.length) (trace0 : OutColumn side odd word.bits c0),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing r0 ∧
          r0.source = .outStation word side odd c0 trace0 ∧ r0.index.val = 0 ∧
          r0.frame = r.frame ∧ c0.val = c.val ∧ trace0.writtenPrefix = trace.writtenPrefix := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered c trace piece
    by_cases zero : r.index.val = 0
    · exact ⟨p, le_rfl, r, c, trace, registered, piece, zero, rfl, rfl, rfl⟩
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (zero (outgoingJoin_first successor.graph)).elim
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨hf, hi, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · obtain ⟨a, ha, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent c trace (hs.trans piece)
          exact ⟨a, le_trans ha (le_of_lt earlier), r0, c0, trace0, h0, s0, i0, f0.trans hf, cv, wp⟩
        · unfold PendingRefinement at refine
          split at refine
          · rename_i w' d' p' c' before w'' d'' p'' c'' after hb ha'
            rw [piece] at ha'
            cases ha'
            obtain ⟨rfl, rfl, rfl, hcol, -, hwp, -⟩ := refine
            obtain ⟨a, ha, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
              ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
                previous hparent c' before hb
            exact ⟨a, le_trans ha (le_of_lt earlier), r0, c0, trace0, h0, s0, i0, f0.trans hf,
              cv.trans hcol, wp.trans hwp⟩
          · exact refine.elim
        · exact (zero first).elim
        · exact (zero first).elim

/-- An index-zero registration of a nonzero OUT column was joined from the completed previous
column, with the source's written relation. -/
theorem out_station_prev {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c)
    (piece : r.source = .outStation word side odd c trace) (zero : r.index.val = 0)
    (positive : 0 < c.val) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence) (c1 : Fin word.bits.length) (trace1 : OutColumn side odd word.bits c1),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      b.source = .outStation word side odd c1 trace1 ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length ∧ b.frame = r.frame ∧
      c.val = c1.val + 1 ∧ trace.writtenPrefix = trace1.writtenPrefix ++ [trace1.row.bp] := by
  obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
  cases href : (raw.parent p).atom.ref with
  | seed a =>
    have initial := hseedC a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
    rw [registered] at edge
    generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
    cases edge with
    | dispatchOutgoing previous _ successor =>
      have join := successor.graph
      unfold Dispatch.OutgoingJoin at join
      split at join
      · rename_i root live bay word' side' odd' column trace' hps hcs
        rw [piece] at hcs
        cases hcs
        omega
      · exact join.elim
    | outgoing previous _ successor =>
      rcases successor.graph with ⟨-, -, hi, -⟩ | ⟨-, hi, -, -⟩ |
          ⟨join, frame, last, -, -⟩ | ⟨target, last, first, -⟩
      · omega
      · omega
      · rw [piece] at join
        generalize hbs : previous.source = bs at join
        cases join with
        | outNext _ _ _ c1 _ before _ column _ written =>
          exact ⟨parent, earlier, previous, c1, before, hparent, hbs, last, frame, column, written⟩
      · have entry := Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed
          previous r successor
          target last first
        simp only [IsEntry, piece] at entry
        omega

/-- **OUT column chain.** From an actual completed registered OUT station, every earlier or
equal column has an actual completed registered station of the same frame whose committed output
prefix is a prefix of this station's committed output. -/
theorem out_chain {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N)
      (r : Occurrence) (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c),
      c.val = n → (T.1 p hp).source = .outgoing r →
      r.source = .outStation word side odd c trace →
      r.index.val + 1 = (r.source.moves r.frame.turn).length →
      ∀ c' : Nat, c' ≤ c.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (s : Occurrence) (d : Fin word.bits.length) (trace' : OutColumn side odd word.bits d),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing s ∧
          s.source = .outStation word side odd d trace' ∧
          s.index.val + 1 = (s.source.moves s.frame.turn).length ∧ s.frame = r.frame ∧
          d.val = c' ∧
          trace'.writtenPrefix ++ [trace'.row.bp] <+: trace.writtenPrefix ++ [trace.row.bp] := by
  intro n
  induction n with
  | zero =>
    intro p hp r c trace hc registered piece last c' hc'
    have : c' = c.val := by omega
    exact ⟨p, le_rfl, r, c, trace, registered, piece, last, rfl, this.symm, List.prefix_refl _⟩
  | succ n ih =>
    intro p hp r c trace hc registered piece last c' hc'
    by_cases same : c' = c.val
    · exact ⟨p, le_rfl, r, c, trace, registered, piece, last, rfl, same.symm, List.prefix_refl _⟩
    obtain ⟨a0, ha0, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
      out_station_zero T word side odd _ p hp rfl r registered c trace piece
    obtain ⟨a1, ha1, b, c1, trace1, h1, s1, l1, f1, col, written⟩ :=
      out_station_prev T word side odd a0 (lt_of_le_of_lt ha0 hp) r0 h0 c0 trace0 s0 i0
        (by omega)
    obtain ⟨a, ha, s', d, trace', hs, ss, ls, fs, dv, pre⟩ :=
      ih a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) b c1 trace1 (by omega) h1 s1 l1 c'
        (by omega)
    refine ⟨a, le_trans ha (le_trans (le_of_lt ha1) ha0), s', d, trace', hs, ss, ls,
      fs.trans (f1.trans f0), dv, ?_⟩
    refine pre.trans ?_
    rw [← written, wp]
    exact List.prefix_append _ _

/-- The keyed-return marker of segment `c`, in closed form. -/
theorem marker_P (c L : Nat) (hL : 0 < L) :
    Tile.Construction.Passes.Out.BtermLiftJ.P ((if decide (c + 1 = L - 1 + 1) then ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
        else (0, 19, 0)) + Tile.Construction.Passes.Out.BtermLiftJ.sh (c + 1)) =
      pos (32 * (c : Int) + 31) (if decide (c + 1 = L) then 18 else 19)
        (if decide (c + 1 = L) then 1 else 0) := by
  have hd : decide (c + 1 = L - 1 + 1) = decide (c + 1 = L) := by
    congr 1; apply propext; omega
  rw [hd]
  cases decide (c + 1 = L) <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        pos] <;> ring

theorem stop_P : pos 0 17 0 + pos (-1) 8 4 =
    Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 25, 4) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0) := by
  funext d
  fin_cases d <;> simp [pos, Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Construction.Passes.Out.BtermLiftJ.sh]

theorem bterm_target (gate : Occurrence) (word : WordVersion) (side : Fin 4) (odd : Bool)
    (exit : OutExit word side odd) (piece : gate.source = .bterm word side odd exit)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = exit.trace.writtenPrefix ++ [exit.trace.row.bp] ∧
      frame = gate.frame.shift (pos 0 17 0) := by
  rw [piece] at target
  simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at target
  obtain ⟨rfl, rfl⟩ := target
  exact ⟨by simp only [WordVersion.write, SourcePiece.output], rfl⟩

/-- **BTERM strip writers.** -/
theorem bterm_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : gate.source = .bterm word side odd exit)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := bterm_target gate word side odd exit piece context frame target
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have hctx : gate.source.context = ⟨word, .out side odd⟩ := by rw [piece]; rfl
  have hL : word.bits.length = exit.column.val + 1 := exit.final.symm
  have hplen := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpColumn_prefix_length
      exit.trace
  have hlen : context.word.bits.length = word.bits.length := by
    rw [hbits, List.length_append, List.length_singleton, hplen]; omega
  -- the extra piece and the completed final station
  obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
    piece_index_writer T _ p hp rfl gate registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1, ha1, b, h1, join1, f1, -⟩ :=
    join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ hnot) i0
      (fun h => by simp only [IsEntry, s0, piece] at h)
  rw [s0, piece] at join1
  have hb : b.source = .outExtra word side odd exit := by
    generalize hbs : b.source = bs at join1
    cases join1 with
    | outBody => rfl
  obtain ⟨a2, ha2, r1, h2, s1, f2, i1⟩ :=
    piece_index_writer T _ a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) rfl b h1
      (by rw [hb]; trivial) 0 (Nat.zero_le _)
  obtain ⟨a3, ha3, b2, h3, join2, f3, last2⟩ :=
    join_writer T a2 (lt_of_le_of_lt ha2 (lt_trans ha1 (lt_of_le_of_lt ha0 hp))) r1 h2
      (by rw [s1, hb]; trivial) i1 (fun h => by simp only [IsEntry, s1, hb] at h)
  rw [s1, hb] at join2
  have hb2 : b2.source = .outStation word side odd exit.column exit.trace := by
    generalize hbs : b2.source = bs at join2
    cases join2 with
    | outReset => rfl
  have ha3p : history.rank a3 ≤ history.rank p :=
    le_trans (le_of_lt ha3) (le_trans ha2 (le_trans (le_of_lt ha1) ha0))
  have f2' : b2.frame = gate.frame := f3.trans (f2.trans (f1.trans f0))
  let W : Position 3 → Prop := fun q =>
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
      w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
      w.position = gate.frame.place q
  have hroute : ∀ q, q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).map
      Prod.fst → W q := by
    intro q hq
    refine route_site_writer T p hp gate registered hnot last q ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    rw [piece]
    simp only [SourcePiece.moves, List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨hmarker, hstopCell⟩ := Tile.Construction.Travel.StripWriters.bodyM_cells
      (word.bits.length - 1)
  refine Tile.Construction.Travel.StripWriters.strip_writers_of_cells T p hp gate context
      (pos 0 17 0) W
    (fun q h => h) ?_ ?_ ?_ ?_
  · -- read: the store slot of the completed station of that column
    intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    obtain ⟨a, ha, st, d, trace', hs, ss, ls, fs, dv, pre⟩ :=
      out_chain T word side odd _ a3 (lt_of_le_of_lt ha3p hp) b2 exit.column exit.trace rfl h3
        hb2 last2 cv (by omega)
    have hbit := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpColumn_written_of_prefix
        trace'
      (exit.trace.writtenPrefix ++ [exit.trace.row.bp]) pre
    have hj : cv < (exit.trace.writtenPrefix ++ [exit.trace.row.bp]).length := by
      rw [← hbits]; rw [hlen]; exact hc
    have hbv : context.word.bits.get column = trace'.row.bp := by
      rw [Tile.Construction.Tower.PredCell.get_congr_list hbits column ⟨cv, hj⟩ hcv]
      rw [dv, List.getElem?_eq_getElem hj] at hbit
      exact Option.some.inj hbit
    obtain ⟨slot, hslot, hslot1⟩ :=
      Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbp_store_mem side odd trace'.row.b
          trace'.row.bp
    obtain ⟨k, hk, hkget⟩ := List.mem_iff_getElem.mp hslot
    have hmove : (st.source.moves st.frame.turn)[k]? = some
        (Position.translate (cbpStationOrigin side odd word.bits.length d.val) slot.1,
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side
                (odd, l))
              ((cbpData side odd).tile slot.2.1 trace'.row))) := by
      rw [ss]
      simp only [SourcePiece.moves, List.getElem?_map, List.getElem?_eq_getElem hk, hkget,
        Option.map_some]
    have hklen : k < (st.source.moves st.frame.turn).length := by
      rw [ss]; simpa [SourcePiece.moves] using hk
    obtain ⟨a', ha', w, hw, ws, wf, wpos⟩ :=
      prefix_writer T _ a (lt_of_le_of_lt (le_trans ha ha3p) hp) rfl st hs k _ hmove (by omega)
    refine ⟨a', le_trans ha' (le_trans ha ha3p), w, hw, ?_, wf.trans (fs.trans f2'), ?_⟩
    · rw [ws, ss, hctx]; rfl
    · have e : pos 2 (if trace'.row.bp then 17 else 19) 0 =
          pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY trace'.row.bp + 1) 0 := by
        rw [Tile.Construction.Passes.Lift.CopyStripWriters.store_height]
      rw [wpos, fs, f2']
      dsimp only
      rw [hslot1, e, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq, dv,
        Tile.Construction.Travel.StripWriters.read_cell_eq _ _ hc, hbv, hcv, hlen]
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    simp only [hcv, hlen]
    rw [Tile.Construction.Passes.Delay.StripWriters.exit_local0 cv _ hc, ← marker_P cv _ (by omega)]
    exact hroute _ (hmarker cv (by omega))
  · simp only [hlen]
    have hc : word.bits.length - 1 < word.bits.length := by omega
    rw [Tile.Construction.Passes.Delay.StripWriters.cap_local0 _ (by omega),
      Tile.Construction.Passes.Delay.StripWriters.exit_local0 _ _ hc, ← marker_P _ _ (by omega)]
    exact hroute _ (hmarker _ (le_refl _))
  · rw [stop_P]
    exact hroute _ hstopCell

#print axioms pending_context
#print axioms prefix_writer
#print axioms out_station_zero
#print axioms out_station_prev
#print axioms out_chain
#print axioms marker_P
#print axioms stop_P
#print axioms bterm_target
#print axioms bterm_strip_writers

end Tile.Construction.Passes.Out.StripWriters
