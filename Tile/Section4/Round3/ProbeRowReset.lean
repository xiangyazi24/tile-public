/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbeReset
public import Tile.Section4.Round3.ProbeGuideProducer

@[expose] public section


/-!
# A `continue` probe row ends in the entry cut of the reset

`PassDriverProbeReset.probe_reset_forced` starts from `ResetCut`.  This module
shows that the forced prefix of a PROBE6 row whose run ends in the `continue`
state `pDone false` ends in a state satisfying `ResetCut`, with `n + 1` the
row length, given only two facts about the row's START state:

* (a) the head guard `(-1, 8, 4)` of the first station is occupied;
* (b) every cell of the reset (`resetSchedule`) and the reset exit are vacant.

Everything else is produced by the row itself:

* the fork `(31, 1, 0)` of the last station: every PROBE6 template contains
  it (`stationOK_parts`), so it is placed (`passSchedule_hits`);
* the guide `(31, 8, 6)` of every station: `ProbeGuideProducer`;
* the entry move `(31, 2, 0)` with the continue tail's head: the endpoint
  frontier of `probe_pass_forced`, since the run ends in `pDone false`;
* (a) persists along the forced prefix;
* (b) persists because no PROBE6 station cell meets a reset cell: a
  kernel-checked `sepX` separation of the eight PROBE6 geometries against
  the tail (at column `0`, stations at `-j ≤ 0`), the column pieces (at no
  offset at all) and the head path with its exit (at column `-n`, stations
  at `-j ≥ -n`).  The generator checks the same facts (`reset_replica`).

`probe_row_resetCut` specialises to row `k < val ds` of the probe word
(key `continue`), under the hypotheses of `probe_rows_forced`, and
`probe_row_reset_forced` chains it with `probe_reset_forced`: the row and the
reset together are one forced prefix ending at the next row's LU.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeGuideProducer (occupied_last_of_mem passSchedule_hits guideCell
  probe_guide_mem pgeoOf_lt)

/-! ## PROBE6 station cells as lattice triples -/

/-- The coordinate triple of a position. -/
def posCell (q : Position 3) : Cell := (q 0, q 1, q 2)

theorem cellPos_posCell (q : Position 3) : cellPos (posCell q) = q := by
  funext i
  fin_cases i <;> rfl

/-- The cells of the PROBE6 station geometry `g`. -/
def pgCells (g : ℕ) : List Cell := (pgeom g).map posCell

theorem probe_sep_tail (p : Parity) (g : Fin 8) :
    sepX (fun d => decide (0 ≤ d)) (pgCells g) ((resetTail p).map Entry.cell) = true := by
  cases p <;> fin_cases g <;> decide +kernel

theorem probe_sep_col (p : Parity) (s : Bool) (g : Fin 8) :
    sepX (fun _ => true) (pgCells g) ((colT p s).map Entry.cell) = true := by
  cases p <;> cases s <;> fin_cases g <;> decide +kernel

theorem probe_sep_head (p : Parity) (g : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) (pgCells g) (headCells p) = true := by
  cases p <;> fin_cases g <;> decide +kernel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- Every placement of a PROBE6 row is a cell of one of the eight geometries
at the column `-j` of its station `j < length`. -/
theorem probe_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ j : ℕ, j < w.length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g, pl.position = cp (-(j : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t.2.2.length, (probeDriver p).stations_length_lt _ _ t ht,
    ⟨pgeoOf p t.1 t.2.1, pgeoOf_lt p t.1 t.2.1⟩, posCell q.1, ?_, ?_⟩
  · have hlen := plen_ok p t.1 t.2.1
    have hgeom : (localMoves p t.1 t.2.1).map Prod.fst = pgeom (pgeoOf p t.1 t.2.1) := by
      rw [localMoves_fst]
      unfold ptemplate
      rw [List.map_fst_zip (le_of_eq hlen)]
    have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← hgeom]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

/-- A cell kept apart from all eight geometries is not a placement of a row. -/
theorem probe_miss (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (L2 : List Cell) (bad : ℤ → Bool) (hsep : ∀ g : Fin 8, sepX bad (pgCells g) L2 = true)
    (c : Cell) (hc : c ∈ L2) (b : ℤ) (hb : ∀ j : ℕ, j < w.length → bad (b - -(j : ℤ)) = true) :
    ∀ pl ∈ (probeDriver p).passSchedule S s0 w, cp b c ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨j, hj, g, c', hc', hpos⟩ := probe_placement S p s0 w pl hpl
  rw [hpos] at heq
  exact sepX_sound (hsep g) hc' hc (hb j hj) heq.symm

/-! ## The cut at the end of a `continue` row -/

set_option backward.isDefEq.respectTransparency false in
/-- **A `continue` PROBE6 row ends in the reset cut.**  In the Q6SER / PROBE6
system at parity `p`, for a row `b :: u` read from `s` whose run ends in the
`continue` state `pDone false`, from the row's `PassCut` at `st` the row is a
forced prefix (placements exactly the pass schedule) whose endpoint satisfies
`ResetCut S _ p u.length`.

Caller's obligations, all at the row's start state `st`:
* `hguard`: the head guard `(-1, 8, 4)` of the first station is occupied;
* `hvac`: every placement cell of the reset of this row is vacant;
* `hexit`: the reset exit (the next row's LU cell) is vacant.

The fork, the guides and the entry move are produced by the row; vacancy is
transported by the kernel separation of the PROBE6 geometries from the reset. -/
theorem probe_pass_resetCut (S : System 3 Label) (hstock : S.tileSet = tileSet)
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
        (probeDriver p).passSchedule S s (b :: u) ∧
      ResetCut S (F.state (Fin.last L)) p u.length := by
  have hlive : (pHead p (prun s (b :: u)).2).isSome = true := by
    rw [hdone]; exact pHead_done p false
  obtain ⟨L, F, h0, hsched, fr, hfr⟩ :=
    probe_pass_forced S hstock hphysics hτ p u s b st hlive hcut
  refine ⟨L, F, h0, hsched, ?_⟩
  have hits : ∀ c : Position 3, (∀ s' b', c ∈ ((probeDriver p).template s' b').map Prod.fst) →
      ∀ m, m ≤ u.length → ¬ Configuration.Vacant (F.state (Fin.last L)).1
        (Position.translate ((probeDriver p).origin m) c) := by
    intro c hc m hm
    obtain ⟨pl, hpl, hpos⟩ := passSchedule_hits (probeDriver p) S c hc (b :: u) s m
      (by simp; omega)
    rw [← hpos]
    exact F.endpoint_occupied_of_mem _ hsched pl hpl
  have miss : ∀ q, Configuration.Vacant st.1 q →
      (∀ pl ∈ (probeDriver p).passSchedule S s (b :: u), q ≠ pl.position) →
      Configuration.Vacant (F.state (Fin.last L)).1 q := by
    intro q hv hm
    subst h0
    exact F.endpoint_vacant_of_not_mem _ hsched q hv hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the fork of the last station
    have h := hits (pos 31 1 0) (fun s' b' => by
      show pos 31 1 0 ∈ (localMoves p s' b').map Prod.fst
      rw [localMoves_fst]
      exact (stationOK_parts p s' b').2.1) 0 (Nat.zero_le _)
    rwa [Driver.origin_zero, translate_zero] at h
  · intro m hm
    exact hits guideCell (probe_guide_mem p) m hm
  · subst h0
    exact F.endpoint_occupied_of_initial _ hguard
  · intro pl hpl
    apply miss _ (hvac pl hpl)
    rcases List.mem_append.mp hpl with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨e, he, hpos⟩ := tail_placement S p pl h
        rw [hpos]
        exact probe_miss S p s _ _ _ (probe_sep_tail p) _ (mem_cells_map he) 0
          (fun j _ => by simp)
      · obtain ⟨k, e, hke, hpos⟩ := col_placement S p u.length pl h
        have hs : ∃ s', e ∈ colT p s' := by
          rcases hke with ⟨_, h⟩ | ⟨_, h⟩
          · exact ⟨true, h⟩
          · exact ⟨false, h⟩
        obtain ⟨s', hes⟩ := hs
        rw [hpos]
        exact probe_miss S p s _ _ _ (probe_sep_col p s') _ (mem_cells_map hes) _
          (fun _ _ => rfl)
    · obtain ⟨e, he, hpos⟩ := head_placement S p u.length pl h
      rw [hpos]
      exact probe_miss S p s _ _ _ (probe_sep_head p) _
        (List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩) _
        (fun j hj => by simp at hj; simp only [decide_eq_true_eq]; omega)
  · apply miss _ hexit
    show ∀ pl ∈ (probeDriver p).passSchedule S s (b :: u),
      cp (-(u.length : ℤ)) (nextLu p).cell ≠ pl.position
    exact probe_miss S p s _ _ _ (probe_sep_head p) _
      (List.mem_map.mpr ⟨nextLu p, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩) _
      (fun j hj => by simp at hj; simp only [decide_eq_true_eq]; omega)
  · refine ⟨fr, ?_⟩
    rw [hfr, hdone]

/-- The run of a probe row `k < val ds` ends in the `continue` state. -/
theorem probe_row_done (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds) :
    (prun pInitial (probeWord (rowWord ds k))).2 = pDone false := by
  have hne : rowWord ds k ≠ [] := by
    intro h
    have := rowWord_length ds k
    rw [h] at this
    exact hds (List.length_eq_zero_iff.mp this.symm)
  have hkey := (probe_rows ds hds k (le_of_lt hk)).2
  rw [if_pos hk, probe_pass_word _ hne] at hkey
  rw [probe_pass_word _ hne]
  cases hc : (decr true (rowWord ds k)).2
  · rfl
  · rw [hc] at hkey
    exact absurd hkey (by simp [pDone, pkey])

/-- **Probe row `k < val ds` ends in the reset cut.**  Under the hypotheses of
`probe_rows_forced` for a row with key `continue`, with the caller's
obligations `hguard`, `hvac`, `hexit` at the row's start state (head guard
occupied; reset cells and reset exit vacant), the row's forced prefix ends in
`ResetCut` for `n + 1` = the length of the row's probe word. -/
theorem probe_row_resetCut (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds)
    (st : S.State)
    (hcut : (probeDriver p).PassCut S st pInitial true (probeWord (rowWord ds k)).tail)
    (hguard : ¬ Configuration.Vacant st.1 (Position.translate
      ((probeDriver p).origin (probeWord (rowWord ds k)).tail.length) (pos (-1) 8 4)))
    (hvac : ∀ pl ∈ resetSchedule S p (probeWord (rowWord ds k)).tail.length,
      Configuration.Vacant st.1 pl.position)
    (hexit : Configuration.Vacant st.1 (resetExit p (probeWord (rowWord ds k)).tail.length).1) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S pInitial (probeWord (rowWord ds k)) ∧
      ResetCut S (F.state (Fin.last L)) p (probeWord (rowWord ds k)).tail.length := by
  have hword : probeWord (rowWord ds k) = true :: (probeWord (rowWord ds k)).tail := rfl
  have hdone := probe_row_done ds hds k hk
  rw [hword] at hdone
  have h := probe_pass_resetCut S hstock hphysics hτ p _ pInitial true st hdone hcut hguard
    hvac hexit
  rw [← hword] at h
  exact h

/-- **A `continue` probe row followed by its reset is one forced prefix.**
Under the hypotheses of `probe_row_resetCut`, the row and the reset together
are one forced prefix whose placements are the row's pass schedule followed by
the reset schedule, and whose endpoint has exactly one attachable move, the
next row's LU `resetExit` (`resetExit_eq_probe_first`), and carries
`ResetWrites`. -/
theorem probe_row_reset_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds)
    (st : S.State)
    (hcut : (probeDriver p).PassCut S st pInitial true (probeWord (rowWord ds k)).tail)
    (hguard : ¬ Configuration.Vacant st.1 (Position.translate
      ((probeDriver p).origin (probeWord (rowWord ds k)).tail.length) (pos (-1) 8 4)))
    (hvac : ∀ pl ∈ resetSchedule S p (probeWord (rowWord ds k)).tail.length,
      Configuration.Vacant st.1 pl.position)
    (hexit : Configuration.Vacant st.1 (resetExit p (probeWord (rowWord ds k)).tail.length).1) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S pInitial (probeWord (rowWord ds k)) ++
          resetSchedule S p (probeWord (rowWord ds k)).tail.length ∧
      (∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {resetExit p (probeWord (rowWord ds k)).tail.length}) ∧
      ResetWrites (F.state (Fin.last L)).1 p (probeWord (rowWord ds k)).tail.length := by
  obtain ⟨L₁, F₁, h₁0, hpl₁, hrc⟩ :=
    probe_row_resetCut S hstock hphysics hτ p ds hds k hk st hcut hguard hvac hexit
  obtain ⟨L₂, F₂, h₂0, hpl₂, hfr, hw⟩ :=
    probe_reset_forced S hstock hphysics hτ p _ _ hrc
  have hj : F₁.state (Fin.last L₁) = F₂.state 0 := h₂0.symm
  refine ⟨_, F₁.append F₂ hj, ?_, ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero, h₁0]
  · rw [placements_append, hpl₁, hpl₂]
  · rw [ForcedPrefix.append_state_last]; exact hfr
  · rw [ForcedPrefix.append_state_last]; exact hw

end Tile.Section4.Round3.ProbeRowReset

#print axioms Tile.Section4.Round3.ProbeRowReset.probe_pass_resetCut
#print axioms Tile.Section4.Round3.ProbeRowReset.probe_row_resetCut
#print axioms Tile.Section4.Round3.ProbeRowReset.probe_row_reset_forced
