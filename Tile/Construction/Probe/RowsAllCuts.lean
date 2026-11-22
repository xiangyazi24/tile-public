/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowHistorySeparation
public import Tile.Construction.Probe.LedgerChainSeparation
public import Tile.Construction.Probe.RowProducers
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

namespace Tile.Construction.Probe.RowsAllCuts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared
open Tile.Construction.Prefix.Q6serGen Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset
open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame
open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.RowTransport
open Tile.Construction.Chain.ProbeCut
open Tile.Construction.Probe.RowHistorySeparation
open Tile.Construction.Probe.LedgerChainSeparation
open Tile.Construction.Probe.RowProducers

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
  simp only [roundEffect, roundSchedule, scheduleEffect, probeEffect,
      Tile.Construction.Passes.Driver.Driver.passCells,
    resetEffectAt, probeWord_eq_cons_tail, List.map_append, List.toFinset_append]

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

/-- The still-unused part of the reserve, at the entry to row `k`. -/
def FutureVacancies (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (L : Ledger 3) (k : ℕ) : Prop :=
  ∀ j, k ≤ j → j ≤ val ds →
    (rowDriver n m ds j).cutVacant pInitial true (probeTail ds j) ⊆ L.vacant ∧
      (j < val ds →
        (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant ⊆
            L.vacant)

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

end Tile.Construction.Probe.RowsAllCuts

#print axioms Tile.Construction.Probe.RowsAllCuts.earlier_write_disjoint_later_vacant
