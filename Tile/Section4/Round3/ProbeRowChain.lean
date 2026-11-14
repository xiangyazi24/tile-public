/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowChainData
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Init.Prelude
import all Init.Data.Fin.Basic
import all Init.Data.List.OfFn
import all Init.Core

@[expose] public section


/-!
# Two probe rows: the next row's cut at the end of the reset

`ProbeRowReset.probe_row_reset_forced` runs a `continue` PROBE6 row and its
reset as one forced prefix ending at the next row's LU.  This module shows
that the endpoint is the `PassCut` of the next row: the PROBE6 driver at the
flipped parity, one generation (`+17`) up (`nextDriver`), reading the word the
row wrote from `pInitial`.  `Driver.pass_forced`, with the probe obligations
transported by `Driver.Obligations.offset`, then runs the next row.

The fields of the next row's cut:

* read guards: the current station with the same suffix length writes the
  bit the next station reads (`stations_align`, `probe_writes`);
* exit guards: the cap `(31, 18, 1)` and the reset cells `(31, 19, 0)` of
  `ResetWrites`;
* parent `(-1, 18, 0)` of the first station: a cell of the head path;
* vacancy of the next row's footprint and of its final exit `(31, 19, 0)`:
  the caller's obligation at the row's start state, transported through the
  row and the reset by the kernel separations of `ProbeRowChainData`;
* the launch: the reset exit, `resetExit_eq_probe_first`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowReset
open Tile.Section4.Round3.ProbeGuideProducer (pgeoOf_lt)

/-- **The next probe row**: the PROBE6 driver at the flipped parity, one
generation up (its last station at `(0, 17, 0)`). -/
def nextDriver (p : Parity) : Driver 3 Label := (probeDriver p.flip).offset (pos 0 17 0)

/-- Offsetting the station templates leaves the horizontal station origins unchanged. -/
theorem next_origin (p : Parity) (j : ℕ) :
    (nextDriver p).origin j = (probeDriver p.flip).origin j :=
  Driver.offset_origin _ _

/-! ## Geometry bookkeeping -/

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- The local move positions are exactly the indexed probe geometry; this connects station writes to finite separation certificates. -/
theorem geom_eq (p : Parity) (s : PState) (b : Bool) :
    (localMoves p s b).map Prod.fst = pgeom (pgeoOf p s b) := by
  have hlen := plen_ok p s b
  rw [localMoves_fst]
  unfold ptemplate
  rw [List.map_fst_zip (le_of_eq hlen)]

/-- The parity index of a parity. -/
def parIdx : Parity → ℕ
  | .even => 0
  | .odd => 1

/-- The geometry index records the parity (`/ 4`) and the read bit (`% 2`). -/
theorem pgeoOf_parts (p : Parity) (s : PState) (b : Bool) :
    pgeoOf p s b / 4 = parIdx p ∧ pgeoOf p s b % 2 = (if b then 1 else 0) := by
  cases p <;> cases s <;> cases b <;> decide

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- The bit written by a station is read off its geometry. -/
theorem gOut_pgeoOf (p : Parity) (s : PState) (b : Bool) :
    gOut (pgeoOf p s b) = (pdelta s b).1 := by
  rw [pgeoOf_shape]
  generalize (pdelta s b).1 = w
  cases p <;> cases b <;> cases w <;> rfl

/-- The origins of the PROBE6 drivers do not depend on the parity. -/
theorem origin_parity (p p' : Parity) (j : ℕ) :
    (probeDriver p).origin j = (probeDriver p').origin j := by
  funext i
  rw [Driver.origin_apply, Driver.origin_apply]
  rfl

/-- A probe pass writes exactly one symbol per input symbol, so corresponding stations have the same suffix lengths. -/
theorem prun_length (s : PState) (w : List Bool) : (prun s w).1.length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => simp [prun, ih]

set_option backward.isDefEq.respectTransparency false in
/-- **Bit alignment.**  The station of the next row with suffix length `j`
reads the bit written by the station of the current row with suffix length
`j`. -/
theorem stations_align (p p' : Parity) (v : Position 3) :
    ∀ (u : List Bool) (s s' : PState) (b : Bool),
    ∀ t0 ∈ (probeDriver p).stations s (b :: u),
    ∀ t ∈ ((probeDriver p').offset v).stations s' ((prun s (b :: u)).1),
      t0.2.2.length = t.2.2.length → t.2.1 = (pdelta t0.1 t0.2.1).1 := by
  intro u
  induction u with
  | nil =>
      intro s s' b t0 ht0 t ht _
      simp only [Driver.stations_cons, Driver.stations_nil, List.mem_singleton] at ht0
      subst ht0
      have ht' : t ∈ ((probeDriver p').offset v).stations s' [(pdelta s b).1] := ht
      simp only [Driver.stations_cons, Driver.stations_nil, List.mem_singleton] at ht'
      subst ht'
      rfl
  | cons b' u ih =>
      intro s s' b t0 ht0 t ht hl
      have ht' : t ∈ ((probeDriver p').offset v).stations s'
          ((pdelta s b).1 :: (prun (pdelta s b).2 (b' :: u)).1) := ht
      rw [Driver.stations_cons, List.mem_cons] at ht0 ht'
      have hlen := prun_length (pdelta s b).2 (b' :: u)
      rcases ht0 with rfl | ht0 <;> rcases ht' with rfl | ht'
      · rfl
      · have := ((probeDriver p').offset v).stations_length_lt _ _ t ht'
        rw [hlen] at this
        have hl' : (b' :: u).length = t.2.2.length := hl
        omega
      · have := (probeDriver p).stations_length_lt _ _ t0 ht0
        have hl' : t0.2.2.length = (prun (pdelta s b).2 (b' :: u)).1.length := hl
        rw [hlen] at hl'
        omega
      · exact ih (pdelta s b).2 _ b' t0 ht0 t ht' hl

set_option backward.isDefEq.respectTransparency false in
/-- Every placement of a row is a cell of its station's geometry at the
station's column. -/
theorem row_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ t ∈ (probeDriver p).stations s0 w, ∃ c ∈ pgCells (pgeoOf p t.1 t.2.1),
      pl.position = cp (-(t.2.2.length : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t, ht, posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

/-- Translation by one generation agrees with the integer-cell operation used by the separation certificates. -/
theorem translate_up (q : Position 3) :
    Position.translate (pos 0 17 0) q = cellPos (upCell (posCell q)) := by
  funext i
  fin_cases i <;> simp [cellPos, upCell, posCell, pos, Position.translate_apply] <;> ring

/-- Every cell placed by a station of the next row is a cell of its geometry,
one generation up, at the station's column. -/
theorem next_placed (p : Parity) (t : PState × Bool × List Bool)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ (nextDriver p).placed t.1 t.2.1 t.2.2.length) :
    ∃ c ∈ upCells (pgeoOf p.flip t.1 t.2.1), m.1 = cp (-(t.2.2.length : ℤ)) c := by
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  refine ⟨upCell (posCell q.1), ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf p.flip t.1 t.2.1) := by
      rw [← geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨posCell q.1, List.mem_map.mpr ⟨q.1, hmem, rfl⟩, rfl⟩
  · show Position.translate ((nextDriver p).origin t.2.2.length)
      (Position.translate (pos 0 17 0) q.1) = _
    rw [next_origin, translate_up, probe_origin_cp]

/-! ## Row and reset as one forced prefix, from any start -/

/-- `probe_row_reset_forced` for a general `continue` row `b :: u` read from
`s` (same obligations as `probe_pass_resetCut`). -/
theorem probe_pass_reset_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (u : List Bool) (s : PState) (b : Bool) (st : S.State)
    (hdone : (prun s (b :: u)).2 = pDone false)
    (hcut : (probeDriver p).PassCut S st s b u)
    (hguard : ¬ Configuration.Vacant st.1
      (Position.translate ((probeDriver p).origin u.length) (pos (-1) 8 4)))
    (hvac : ∀ pl ∈ resetSchedule S p u.length, Configuration.Vacant st.1 pl.position)
    (hexit : Configuration.Vacant st.1 (resetExit p u.length).1) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S s (b :: u) ++ resetSchedule S p u.length ∧
      (∃ fr : EnabledFrontier S (F.state (Fin.last L)), fr.moves = {resetExit p u.length}) ∧
      ResetWrites (F.state (Fin.last L)).1 p u.length := by
  obtain ⟨L₁, F₁, h₁0, hpl₁, hrc⟩ :=
    probe_pass_resetCut S hstock hphysics hτ p u s b st hdone hcut hguard hvac hexit
  obtain ⟨L₂, F₂, h₂0, hpl₂, hfr, hw⟩ :=
    probe_reset_forced S hstock hphysics hτ p _ _ hrc
  have hj : F₁.state (Fin.last L₁) = F₂.state 0 := h₂0.symm
  refine ⟨_, F₁.append F₂ hj, ?_, ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero, h₁0]
  · rw [placements_append, hpl₁, hpl₂]
  · rw [ForcedPrefix.append_state_last]; exact hfr
  · rw [ForcedPrefix.append_state_last]; exact hw

/-! ## The next row's cut -/

set_option backward.isDefEq.respectTransparency false in
/-- **A `continue` row and its reset end in the next row's cut.**  Under the
hypotheses of `probe_pass_resetCut` for the row `b :: u` read from `s`, the
row and its reset form one forced prefix (placements: the row's pass schedule,
then the reset schedule) whose endpoint satisfies the `PassCut` of the next
row (`nextDriver p`, read from `pInitial` on the word `(prun s (b :: u)).1`
the row writes).

Caller's obligations beyond those of `probe_pass_resetCut`, at the row's start
state `st`:
* `hnext`: every cell placed by the next row is vacant;
* `hfinal`: the next row's final exit cell `(31, 19, 0)` is vacant. -/
theorem probe_pass_chain (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (u : List Bool) (s : PState) (b : Bool) (st : S.State)
    (hdone : (prun s (b :: u)).2 = pDone false)
    (hcut : (probeDriver p).PassCut S st s b u)
    (hguard : ¬ Configuration.Vacant st.1
      (Position.translate ((probeDriver p).origin u.length) (pos (-1) 8 4)))
    (hvac : ∀ pl ∈ resetSchedule S p u.length, Configuration.Vacant st.1 pl.position)
    (hexit : Configuration.Vacant st.1 (resetExit p u.length).1)
    (hnext : ∀ t ∈ (nextDriver p).stations pInitial (prun s (b :: u)).1,
      ∀ m ∈ (nextDriver p).placed t.1 t.2.1 t.2.2.length, Configuration.Vacant st.1 m.1)
    (hfinal : Configuration.Vacant st.1 (pos 31 19 0)) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S s (b :: u) ++ resetSchedule S p u.length ∧
      (nextDriver p).PassCut S (F.state (Fin.last L)) pInitial (pdelta s b).1
        (prun (pdelta s b).2 u).1 := by
  obtain ⟨L, F, h0, hpl, ⟨fr, hfr⟩, hW⟩ :=
    probe_pass_reset_forced S hstock hphysics hτ p u s b st hdone hcut hguard hvac hexit
  refine ⟨L, F, h0, hpl, ?_⟩
  have hocc : ∀ pl ∈ (probeDriver p).passSchedule S s (b :: u) ++ resetSchedule S p u.length,
      ¬ Configuration.Vacant (F.state (Fin.last L)).1 pl.position :=
    fun pl h => F.endpoint_occupied_of_mem _ hpl pl h
  have hkeep : ∀ q, Configuration.Vacant st.1 q →
      (∀ pl ∈ (probeDriver p).passSchedule S s (b :: u), q ≠ pl.position) →
      (∀ pl ∈ resetSchedule S p u.length, q ≠ pl.position) →
      Configuration.Vacant (F.state (Fin.last L)).1 q := by
    intro q hv h1 h2
    refine vacant_through F h0 _ hpl hv ?_
    intro pl h
    rcases List.mem_append.mp h with h | h
    · exact h1 pl h
    · exact h2 pl h
  have hlen : (prun (pdelta s b).2 u).1.length = u.length := prun_length _ _
  have hword : (prun s (b :: u)).1 = (pdelta s b).1 :: (prun (pdelta s b).2 u).1 := rfl
  -- next-row stations have suffix length at most `u.length`
  have hjle : ∀ t ∈ (nextDriver p).stations pInitial (prun s (b :: u)).1,
      t.2.2.length ≤ u.length := by
    intro t ht
    have := (nextDriver p).stations_length_lt _ _ t ht
    rw [hword, List.length_cons, hlen] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- carried: read guards and exit guards
    intro t ht q hq
    have ht' : t ∈ (nextDriver p).stations pInitial (prun s (b :: u)).1 := by
      rw [hword]; exact ht
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    rw [next_origin]
    rcases Finset.mem_insert.mp hq0 with rfl | hq0
    · -- the read guard, written by the current station of the same suffix length
      have hj : t.2.2.length < (b :: u).length := by
        have := hjle t ht'
        simp only [List.length_cons]
        omega
      obtain ⟨t0, ht0, hl0⟩ := exists_station_len (probeDriver p) (b :: u) s _ hj
      have hbit := stations_align p p.flip (pos 0 17 0) u s pInitial b t0 ht0 t ht' hl0
      obtain ⟨q', hq', hq'e⟩ := List.mem_map.mp (probe_writes p t0.1 t0.2.1).1
      have hmem : Move.toPlacement S (translateMove ((probeDriver p).origin t0.2.2.length) q')
          ∈ (probeDriver p).passSchedule S s (b :: u) :=
        ((probeDriver p).mem_passSchedule S s _ _).mpr ⟨t0, ht0, q', hq', rfl⟩
      have h := hocc _ (List.mem_append_left _ hmem)
      have e : (Move.toPlacement S (translateMove ((probeDriver p).origin t0.2.2.length) q')).position
          = Position.translate ((probeDriver p.flip).origin t.2.2.length)
              (Position.translate (pos 0 17 0) (readGuard t.2.1)) := by
        show Position.translate ((probeDriver p).origin t0.2.2.length) q'.1 = _
        rw [hq'e, hl0, origin_parity p p.flip, hbit]
        congr 1
        cases (pdelta t0.1 t0.2.1).1 <;> funext i <;> fin_cases i <;>
          simp [nextReadGuard, readGuard, pos, Position.translate_apply]
      rw [← e]
      exact h
    · rw [Finset.mem_singleton] at hq0
      subst hq0
      cases hE : t.2.2.isEmpty
      · -- a nonfinal station: the reset cell one generation up
        have h1 : 1 ≤ t.2.2.length := by
          rcases h : t.2.2 with _ | ⟨_, _⟩
          · rw [h] at hE; simp at hE
          · simp
        have h2 := hjle t ht'
        have hr := hW.resetCells _ h1 h2
        rw [translate_comm] at hr
        simpa [exitGuard] using hr
      · -- the final station: the cap
        have h0' : t.2.2.length = 0 := by
          rcases h : t.2.2 with _ | ⟨_, _⟩
          · rfl
          · rw [h] at hE; simp at hE
        rw [h0', Driver.origin_zero, translate_zero]
        simpa [exitGuard] using hW.cap
  · -- parent: the head path's `(-1, 18, 0)`
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    have hq0' : q0 = pos (-1) 1 0 := Finset.mem_singleton.mp hq0
    subst hq0'
    obtain ⟨e, he, hec⟩ := List.mem_map.mp (head_parent_mem p)
    have hmem : Move.toPlacement S (dec (atE (col (-(u.length : ℤ))) e)) ∈
        resetSchedule S p u.length :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩)
    have h := hocc _ (List.mem_append_right _ hmem)
    have epos : (Move.toPlacement S (dec (atE (col (-(u.length : ℤ))) e))).position =
        cp (-(u.length : ℤ)) (Entry.cell e) := rfl
    rw [epos, hec] at h
    rw [next_origin, hlen, translate_up, probe_origin_cp]
    exact h
  · -- vacancy of the next row's footprint
    intro t ht m hm
    have ht' : t ∈ (nextDriver p).stations pInitial (prun s (b :: u)).1 := by
      rw [hword]; exact ht
    have hv := hnext t ht' m hm
    obtain ⟨c, hc, hm1⟩ := next_placed p t m hm
    have hj := hjle t ht'
    rw [hm1] at hv ⊢
    apply hkeep _ hv
    · intro pl hpl heq
      obtain ⟨t0, ht0, c0, hc0, hpos⟩ := row_placement S p s (b :: u) pl hpl
      rw [hpos] at heq
      have hsep := sep_row_next ⟨pgeoOf p t0.1 t0.2.1, pgeoOf_lt p t0.1 t0.2.1⟩
        ⟨pgeoOf p.flip t.1 t.2.1, pgeoOf_lt p.flip t.1 t.2.1⟩
      refine sepX_sound hsep hc0 hc ?_ heq.symm
      show chainOK (pgeoOf p t0.1 t0.2.1) (pgeoOf p.flip t.1 t.2.1) _ = true
      by_cases hl : t0.2.2.length = t.2.2.length
      · have hbit := stations_align p p.flip (pos 0 17 0) u s pInitial b t0 ht0 t ht' hl
        obtain ⟨hp1, _⟩ := pgeoOf_parts p t0.1 t0.2.1
        obtain ⟨hp2, hb2⟩ := pgeoOf_parts p.flip t.1 t.2.1
        unfold chainOK
        rw [hl, sub_self, hp1, hp2, hb2, gOut_pgeoOf, hbit]
        cases p <;> cases (pdelta t0.1 t0.2.1).1 <;> decide
      · unfold chainOK
        have : (-(t.2.2.length : ℤ) - -(t0.2.2.length : ℤ)) ≠ 0 := by omega
        rw [Bool.or_eq_true]
        exact Or.inl (bne_iff_ne.mpr this)
    · intro pl hpl heq
      rcases List.mem_append.mp hpl with h | h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨e, he, hpos⟩ := tail_placement S p pl h
          rw [hpos] at heq
          exact sepX_sound (sep_tail_next p ⟨_, pgeoOf_lt p.flip t.1 t.2.1⟩)
            (mem_cells_map he) hc (by simp) heq.symm
        · obtain ⟨k, e, hke, hpos⟩ := col_placement S p u.length pl h
          rw [hpos] at heq
          rcases hke with ⟨hk, he⟩ | ⟨_, he⟩
          · exact sepX_sound (sep_colFirst_next p ⟨_, pgeoOf_lt p.flip t.1 t.2.1⟩)
              (mem_cells_map he) hc (by simp only [decide_eq_true_eq]; omega) heq.symm
          · exact sepX_sound (sep_colMid_next p ⟨_, pgeoOf_lt p.flip t.1 t.2.1⟩)
              (mem_cells_map he) hc rfl heq.symm
      · obtain ⟨e, he, hpos⟩ := head_placement S p u.length pl h
        rw [hpos] at heq
        exact sepX_sound (sep_head_next p ⟨_, pgeoOf_lt p.flip t.1 t.2.1⟩)
          (mem_cells_map he) hc (by simp only [decide_eq_true_eq]; omega) heq.symm
  · -- the final exit of the next row
    have efin : ((nextDriver p).finalExit pInitial (pdelta s b).1 (prun (pdelta s b).2 u).1).1
        = cp 0 finalCell := by
      show Position.translate (pos 0 17 0) (pos 31 2 0) = _
      rw [cp_zero]
      funext i
      fin_cases i <;> simp [cellPos, finalCell, pos, Position.translate_apply]
    rw [efin]
    have hf : Configuration.Vacant st.1 (cp 0 finalCell) := by
      rw [cp_zero]; exact hfinal
    apply hkeep _ hf
    · exact probe_miss S p s (b :: u) [finalCell] (fun _ => true) sep_row_final finalCell
        (List.mem_singleton_self _) 0 (fun _ _ => rfl)
    · intro pl hpl heq
      rcases List.mem_append.mp hpl with h | h
      · rcases List.mem_append.mp h with h | h
        · exact tail_miss S p [finalCell] (fun _ => true) (sep_tail_final p) finalCell
            (List.mem_singleton_self _) 0 rfl pl h heq
        · obtain ⟨k, e, hke, hpos⟩ := col_placement S p u.length pl h
          rw [hpos] at heq
          rcases hke with ⟨_, he⟩ | ⟨hk, he⟩
          · exact sepX_sound (sep_colFirst_final p) (mem_cells_map he)
              (List.mem_singleton_self _) rfl heq.symm
          · refine sepX_sound (sep_colMid_final p) (mem_cells_map he)
              (List.mem_singleton_self _) ?_ heq.symm
            have : (0 : ℤ) - ((k : ℤ) - u.length) ≠ 0 := by omega
            exact bne_iff_ne.mpr this
      · obtain ⟨e, he, hpos⟩ := head_placement S p u.length pl h
        rw [hpos] at heq
        exact sepX_sound (sep_head_final p) (mem_cells_map he)
          (List.mem_singleton_self _) rfl heq.symm
  · -- the launch: the reset exit
    refine ⟨fr, ?_⟩
    rw [hfr, resetExit_eq_probe_first p u.length (pdelta s b).1]
    show _ = {translateMove (((probeDriver p.flip).offset (pos 0 17 0)).origin _)
      (translateMove (pos 0 17 0) ((probeDriver p.flip).first pInitial (pdelta s b).1))}
    rw [Driver.offset_origin, hlen, translateMove_comm]

/-! ## Probe rows -/

/-- **Two probe rows.**  Under the hypotheses of `probe_row_resetCut` for a
probe row `k < val ds` (key `continue`), row `k` and its reset are one forced
prefix whose endpoint is the `PassCut` of row `k + 1` (`nextDriver p`, from
`pInitial` on `probeWord (rowWord ds (k + 1))`).  `Driver.pass_forced`, with
the probe obligations transported by `Driver.Obligations.offset`, runs row
`k + 1` at parity `p.flip` and offset `(0, 17, 0)`.

Caller's obligations beyond those of `probe_row_resetCut`, at the start state
`st` of row `k`:
* `hnext`: every cell placed by row `k + 1` is vacant;
* `hfinal`: the final exit cell `(31, 19, 0)` of row `k + 1` is vacant. -/
theorem probe_row_chain (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds)
    (st : S.State)
    (hcut : (probeDriver p).PassCut S st pInitial true (probeWord (rowWord ds k)).tail)
    (hguard : ¬ Configuration.Vacant st.1 (Position.translate
      ((probeDriver p).origin (probeWord (rowWord ds k)).tail.length) (pos (-1) 8 4)))
    (hvac : ∀ pl ∈ resetSchedule S p (probeWord (rowWord ds k)).tail.length,
      Configuration.Vacant st.1 pl.position)
    (hexit : Configuration.Vacant st.1 (resetExit p (probeWord (rowWord ds k)).tail.length).1)
    (hnext : ∀ t ∈ (nextDriver p).stations pInitial (probeWord (rowWord ds (k + 1))),
      ∀ m ∈ (nextDriver p).placed t.1 t.2.1 t.2.2.length, Configuration.Vacant st.1 m.1)
    (hfinal : Configuration.Vacant st.1 (pos 31 19 0)) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S pInitial (probeWord (rowWord ds k)) ++
          resetSchedule S p (probeWord (rowWord ds k)).tail.length ∧
      (nextDriver p).PassCut S (F.state (Fin.last L)) pInitial true
        (probeWord (rowWord ds (k + 1))).tail := by
  have hword : probeWord (rowWord ds k) = true :: (probeWord (rowWord ds k)).tail := rfl
  have hword' : probeWord (rowWord ds (k + 1)) =
      true :: (probeWord (rowWord ds (k + 1))).tail := rfl
  have hdone := probe_row_done ds hds k hk
  have hw := (probe_rows ds hds k (le_of_lt hk)).1
  rw [hword] at hdone hw
  rw [← hw] at hnext
  have h := probe_pass_chain S hstock hphysics hτ p _ pInitial true st hdone hcut hguard hvac
    hexit hnext hfinal
  have hcons : (pdelta pInitial true).1 :: (prun (pdelta pInitial true).2
      (probeWord (rowWord ds k)).tail).1 = true :: (probeWord (rowWord ds (k + 1))).tail := by
    rw [← hword']; exact hw
  obtain ⟨h1, h2⟩ := List.cons.inj hcons
  rw [h1, h2, ← hword] at h
  exact h

end Tile.Section4.Round3.ProbeRowChain

#print axioms Tile.Section4.Round3.ProbeRowChain.probe_pass_reset_forced
#print axioms Tile.Section4.Round3.ProbeRowChain.probe_pass_chain
#print axioms Tile.Section4.Round3.ProbeRowChain.probe_row_chain
