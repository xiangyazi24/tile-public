/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowHistorySeparation
public import Tile.Section4.Round3.ProbeLedgerChainSeparation
public import Tile.Section4.Round3.ProbeRowProducers
public import Tile.ATAM.ForcedPrefixTranslatedRecurrence

@[expose] public section


/-!
# Every PROBE row is entered at its actual cut

The initial obligation is positional and finite: input read guards and the
first reset head guard are occupied; all probe vacancies through `val ds` and
all reset vacancies strictly before `val ds` are reserved.  It does not assume
any future cut, frontier, or per-row coverage certificate.  Constructing an
assembly satisfying this initial obligation remains the caller's task.

For ledger bookkeeping a round combines its actual probe schedule and actual
reset schedule.  This grouping does not replace either machine stage: the
generation theorem executes exactly their concatenation.  Concrete geometric
separation preserves the future reserve, and concrete must-write producers
supply the successor occupied needs and reset head guard.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowsAllCuts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.Q6serGen Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord Tile.Section4.Round3.ProbeRowFrame
open Tile.Section4.Round3.ProbeRowLedger Tile.Section4.Round3.ProbeRowTransport
open Tile.Section4.Round3.PassDriverChainProbeCut
open Tile.Section4.Round3.ProbeRowHistorySeparation
open Tile.Section4.Round3.ProbeLedgerChainSeparation
open Tile.Section4.Round3.ProbeRowProducers

/-- One generation is the real probe schedule followed by its translated reset. -/
def roundSchedule (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    List S.Placement :=
  (rowDriver n m ds k).passSchedule S pInitial (probeWord (rowWord ds k)) ++
    resetScheduleAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length

/-- The exact finite effect of the two consecutive stages of one generation. -/
def roundEffect (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) : Effect 3 :=
  scheduleEffect S (roundSchedule S n m ds k)

/-- Grouping the two schedules takes the union of their write sets. -/
theorem roundEffect_mayWrite (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    (roundEffect S n m ds k).mayWrite = (probeEffect S n m ds k).mayWrite ∪
      (resetEffectAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length).mayWrite := by
  simp only [roundEffect, roundSchedule, scheduleEffect, probeEffect, Driver.passCells,
    resetEffectAt, probeWord_eq_cons_tail, List.map_append, List.toFinset_append]

/-- Both component schedules write every cell in their effect. -/
theorem roundEffect_mustWrite (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    (roundEffect S n m ds k).mustWrite = (probeEffect S n m ds k).mustWrite ∪
      (resetEffectAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length).mustWrite :=
  roundEffect_mayWrite S n m ds k

/-- The whole earlier round misses both kinds of later required vacancy.
The four disjointness facts are derived from the concrete geometry lemmas. -/
theorem earlier_write_disjoint_later_vacant (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (hds : ds ≠ []) (i j : ℕ) (hij : i < j) :
    Disjoint (roundEffect S n m ds i).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j) ∪
        (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant) := by
  rw [roundEffect_mayWrite, Finset.disjoint_union_left,
    Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨probe_later_probe_disjoint S n m ds hds i j hij,
      probe_later_reset_disjoint S n m ds i j hij⟩,
    ⟨reset_later_probe_disjoint S n m ds i j hij,
      reset_later_reset_disjoint S n m ds i j hij⟩⟩

/-- The finite initial reserve excludes the terminal reset, which is never run. -/
def initialVacantReserve (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    Finset (Position 3) :=
  (Finset.range (val ds + 1)).biUnion
      (fun j => (rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) ∪
    (Finset.range (val ds)).biUnion (fun j =>
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant)

/-- The carried head contact needed when the reset of row `k` is entered. -/
def resetHeadGuard (n m : ℕ) (ds : List Bool) (k : ℕ) : Position 3 :=
  Position.translate (rowOffset n m ds k)
    (Position.translate ((probeDriver (rowParity k)).origin (probeTail ds k).length)
      (pos (-1) 8 4))

/-- Caller obligation at chain entry: a holding ledger with explicit initial
contacts and a finite future vacancy reserve.  No future machine behavior is
part of this predicate. -/
def initial_probe_ledger_holds (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (st : S.State) (L : Ledger 3) : Prop :=
  L.Holds st.1 ∧ initialReadCells n m ds ⊆ L.occupied ∧
    resetHeadGuard n m ds 0 ∈ L.occupied ∧
    initialVacantReserve S n m ds ⊆ L.vacant

/-- The still-unused part of the reserve, at the entry to row `k`. -/
def FutureVacancies (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (L : Ledger 3) (k : ℕ) : Prop :=
  ∀ j, k ≤ j → j ≤ val ds →
    (rowDriver n m ds j).cutVacant pInitial true (probeTail ds j) ⊆ L.vacant ∧
      (j < val ds →
        (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant ⊆ L.vacant)

/-- The chain misses the entire future reserve, using the width coupling for
the first row and height separation for subsequent rows. -/
theorem chain_preserves_future (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (L : Ledger 3)
    (hreserve : initialVacantReserve S n m ds ⊆ L.vacant) :
    FutureVacancies S n m ds (L.advance (chainEffect n m)) 0 := by
  intro j _ hj
  constructor
  · intro q hq
    apply Finset.mem_sdiff.mpr
    refine ⟨hreserve (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr (by omega), hq⟩)), ?_⟩
    intro hw
    by_cases hj0 : j = 0
    · subst j
      exact chain_write_miss_probe0 n m ds hlen q hw hq
    · exact chain_write_miss_probe_later n m ds hlen j (by omega) q hw hq
  · intro hjlt q hq
    apply Finset.mem_sdiff.mpr
    refine ⟨hreserve (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr hjlt, hq⟩)), ?_⟩
    intro hw
    by_cases hj0 : j = 0
    · subst j
      exact chain_write_miss_reset0 S n m ds hlen q hw hq
    · exact chain_write_miss_reset_later S n m ds hlen j (by omega) q hw hq

/-- Removing the writes of the current round retains every later vacancy. -/
theorem round_preserves_future (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hds : ds ≠ []) (L : Ledger 3) (k : ℕ)
    (hfuture : FutureVacancies S n m ds L k) :
    FutureVacancies S n m ds (L.advance (roundEffect S n m ds k)) (k + 1) := by
  intro j hkj hj
  have hf := hfuture j (by omega) hj
  have hd := Finset.disjoint_left.mp
    (earlier_write_disjoint_later_vacant S n m ds hds k j (by omega))
  constructor
  · intro q hq
    exact Finset.mem_sdiff.mpr ⟨hf.1 hq, fun hw => hd hw (Finset.mem_union_left _ hq)⟩
  · intro hjlt q hq
    exact Finset.mem_sdiff.mpr ⟨hf.2 hjlt hq, fun hw => hd hw (Finset.mem_union_right _ hq)⟩

/-- The exact chronological schedule from chain entry to row `k`. -/
def entrySchedule (S : System 3 Label) (n m : ℕ) (ds : List Bool) : ℕ → List S.Placement
  | 0 => (walkMoves n m).map (Move.toPlacement S)
  | k + 1 => entrySchedule S n m ds k ++ roundSchedule S n m ds k

/-- A reached entry retains the actual forced prefix, its complete schedule,
and a ledger containing precisely the information needed for the next step. -/
structure RowEntry (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (st : S.State) (k : ℕ) where
  length : ℕ
  run : ForcedPrefix S length
  starts : run.state 0 = st
  schedule : run.placements = entrySchedule S n m ds k
  ledger : Ledger 3
  holds : ledger.Holds (run.state (Fin.last length)).1
  future : FutureVacancies S n m ds ledger k
  guard : resetHeadGuard n m ds k ∈ ledger.occupied
  covers : ledger.Covers ((rowDriver n m ds k).cut S pInitial true (probeTail ds k)).need
  cut : (rowDriver n m ds k).PassCut S (run.state (Fin.last length))
    pInitial true (probeTail ds k)

/-- Chain execution supplies the first genuine row cut; initial read guards
are combined with chain-produced parent and exit guards to derive coverage. -/
theorem first_row_entry (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (st : S.State) (hcut : ChainCut S st n m) (L : Ledger 3)
    (hL : initial_probe_ledger_holds S n m ds st L) :
    Nonempty (RowEntry S n m ds st 0) := by
  have hf := chain_preserves_future S n m ds hlen L hL.2.2.2
  have hc : (L.advance (chainEffect n m)).Covers
      ((rowDriver n m ds 0).cut S pInitial true (probeTail ds 0)).need := by
    constructor
    · intro q hq
      rcases first_occupied_initial_or_written n m ds hlen q hq with hi | hw
      · exact Finset.mem_union_left _ (hL.2.1 hi)
      · exact Finset.mem_union_right _ hw
    · exact (hf 0 (by omega) (by omega)).1
  have hc0 : (L.advance (chainEffect n m)).Covers
      ((probe0Driver n m (probeTail ds 0)).cut S pInitial true (probeTail ds 0)).need := by
    have h := hc
    simp only [rowDriver, rowParity] at h
    rw [rowOffset_zero] at h
    simpa only [probe0Driver] using h
  obtain ⟨N, F, h0, hpl, hfirst⟩ := chain_endpoint_probeCut S hstock hphysics hτ
    n m (probeTail ds 0) st hcut L hL.1 hc0
  refine ⟨⟨N, F, h0, hpl, L.advance (chainEffect n m),
    chainEffect_holds_advance F h0 hpl L hL.1, hf,
    Finset.mem_union_left _ hL.2.2.1, hc, ?_⟩⟩
  simp only [rowDriver, rowParity]
  rw [rowOffset_zero]
  simpa only [probe0Driver] using hfirst

/-- One actual probe/reset generation preserves the future reserve and
supplies the next entry's contacts.  Its prefix is appended at the shared
endpoint, so the schedule remains rooted at the original chain entry. -/
theorem next_row_entry (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (n m : ℕ) (ds : List Bool) (hds : ds ≠ [])
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (st : S.State) (k : ℕ) (hk : k < val ds)
    (R : RowEntry S n m ds st k) : Nonempty (RowEntry S n m ds st (k + 1)) := by
  have hreset := (R.future k (by omega) (by omega)).2 hk
  have hnext := (R.future (k + 1) (by omega) (by omega)).1
  have hvac : ∀ pl ∈ resetSchedule S (rowParity k) (probeTail ds k).length,
      Configuration.Vacant (R.run.state (Fin.last R.length)).1
        (Position.translate (rowOffset n m ds k) pl.position) := by
    intro pl hpl
    apply R.holds.2 _ (hreset (Finset.mem_union_left _ ?_))
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨shiftPlacement S (rowOffset n m ds k) pl, List.mem_map.mpr ⟨pl, hpl, rfl⟩, rfl⟩)
  have hexit : Configuration.Vacant (R.run.state (Fin.last R.length)).1
      (Position.translate (rowOffset n m ds k)
        (resetExit (rowParity k) (probeTail ds k).length).1) :=
    R.holds.2 _ (hreset (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hn : ∀ t ∈ (rowDriver n m ds (k + 1)).stations pInitial (probeWord (rowWord ds (k + 1))),
      ∀ move ∈ (rowDriver n m ds (k + 1)).placed t.1 t.2.1 t.2.2.length,
        Configuration.Vacant (R.run.state (Fin.last R.length)).1 move.1 := by
    intro t ht move hm
    apply R.holds.2 _ (hnext (Finset.mem_union_left _ ?_))
    apply mem_listUnion.mpr
    exact ⟨t, by simpa only [probeWord_eq_cons_tail] using ht,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨move, hm, rfl⟩)⟩
  have hpos : Position.translate (rowOffset n m ds k) (pos 31 19 0) =
      ((rowDriver n m ds (k + 1)).finalExit pInitial true (probeTail ds (k + 1))).1 := by
    rw [ProbeRowHistorySeparation.row_final_position, rowOffset_succ, cp_zero]
    funext i
    fin_cases i <;> simp [Position.translate_apply, cellPos, pos] <;> ring
  have hfinal : Configuration.Vacant (R.run.state (Fin.last R.length)).1
      (Position.translate (rowOffset n m ds k) (pos 31 19 0)) := by
    rw [hpos]
    exact R.holds.2 _ (hnext (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  obtain ⟨N, F, h0, hpl, hcut⟩ := probe_row_chain_offset S hstock hphysics hτ
    n m ds hds k hk (R.run.state (Fin.last R.length)) R.cut
    (R.holds.1 _ R.guard) hvac hexit hn hfinal
  have hs : F.placements = roundSchedule S n m ds k := hpl
  let L' := R.ledger.advance (roundEffect S n m ds k)
  have hh : L'.Holds (F.state (Fin.last N)).1 := by
    apply scheduleEffect_holds_advance F (roundSchedule S n m ds k) hs R.ledger
    rw [h0]
    exact R.holds
  have hf : FutureVacancies S n m ds L' (k + 1) :=
    round_preserves_future S n m ds hds R.ledger k R.future
  have hg : resetHeadGuard n m ds (k + 1) ∈ L'.occupied := by
    apply Finset.mem_union_right
    rw [roundEffect_mustWrite]
    exact Finset.mem_union_right _ (next_reset_headGuard_mem S n m ds k)
  have hc : L'.Covers
      ((rowDriver n m ds (k + 1)).cut S pInitial true (probeTail ds (k + 1))).need := by
    constructor
    · intro q hq
      apply Finset.mem_union_right
      rw [roundEffect_mustWrite]
      have hp := later_occupied_has_producer S n m ds hds hlen k hk hq
      simpa only [tail_length_of_coupling m ds hlen k] using hp
    · exact (hf (k + 1) (by omega) (by omega)).1
  refine ⟨⟨R.length + N, ForcedPrefix.append R.run F h0.symm, ?_, ?_, L', ?_, hf, hg, hc, ?_⟩⟩
  · rw [ForcedPrefix.append_state_zero]
    exact R.starts
  · rw [ForcedPrefix.placements_append, R.schedule, hs]
    rfl
  · rw [ForcedPrefix.append_state_last]
    exact hh
  · rw [ForcedPrefix.append_state_last]
    exact hcut

/-- From a coupled chain entry and the explicit initial ledger obligation,
every row through the terminal counter value is reached at its actual
`rowDriver` cut by a forced prefix with the exact chain/round schedule.
All history separation and successor contacts are derived, not assumed. -/
theorem probe_rows_all_cuts (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (n m : ℕ) (ds : List Bool) (hds : ds ≠ [])
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (st : S.State) (hcut : ChainCut S st n m) (L : Ledger 3)
    (hL : initial_probe_ledger_holds S n m ds st L) :
    ∀ k, k ≤ val ds → ∃ (N : ℕ) (F : ForcedPrefix S N),
      F.state 0 = st ∧ F.placements = entrySchedule S n m ds k ∧
        (rowDriver n m ds k).PassCut S (F.state (Fin.last N))
          pInitial true (probeTail ds k) := by
  have hrows : ∀ k, k ≤ val ds → Nonempty (RowEntry S n m ds st k) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact first_row_entry S hstock hphysics hτ n m ds hlen st hcut L hL
    | succ k ih =>
        intro hk
        obtain ⟨R⟩ := ih (by omega)
        exact next_row_entry S hstock hphysics hτ n m ds hds hlen st k (by omega) R
  intro k hk
  obtain ⟨R⟩ := hrows k hk
  exact ⟨R.length, R.run, R.starts, R.schedule, R.cut⟩

end Tile.Section4.Round3.ProbeRowsAllCuts

#print axioms Tile.Section4.Round3.ProbeRowsAllCuts.earlier_write_disjoint_later_vacant
#print axioms Tile.Section4.Round3.ProbeRowsAllCuts.first_row_entry
#print axioms Tile.Section4.Round3.ProbeRowsAllCuts.next_row_entry
#print axioms Tile.Section4.Round3.ProbeRowsAllCuts.probe_rows_all_cuts
