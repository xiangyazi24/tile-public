/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Reset.Nodup
public import Tile.Construction.Probe.RowsAllCuts
public import Tile.Construction.Probe.LedgerChainSeparation
public import Tile.Construction.Prefix.ProbeTailSchedVacNeed

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.WholeSchedule

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Passes.Driver
open Tile.Construction.Chain.Chain
open Tile.Construction.Chain.ProbeCut (chainEffect)
open Tile.Construction.Prefix.Q6serGen (pInitial)
open Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowFrame
open Tile.Construction.Probe.RowLedger
open Tile.Construction.Probe.RowsAllCuts
open Tile.Construction.Probe.RowsRegionalComplete
open Tile.Construction.Probe.LedgerChainSeparation
open Tile.Construction.Probe.RowHistorySeparation
open Tile.Construction.Reset.Nodup

/-- Prove membership with the schedule abstract, before specialization. -/
private theorem schedule_mem_mayWrite
    (S : System 3 Label) (schedule : List S.Placement)
    (pl : S.Placement) (hp : pl ∈ schedule) :
    pl.position ∈ (scheduleEffect S schedule).mayWrite := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pl, hp, rfl⟩)

/-- Transport only the word argument through the fixed membership predicate. -/
private theorem probe_mem_cons (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))) :
    pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (true :: probeTail ds i) := by
  exact Eq.mp
    (congrArg
      (fun word : List Bool =>
        pl ∈ (rowDriver C M ds i).passSchedule S pInitial word)
      (probeWord_eq_cons_tail ds i))
    hp

/-- The exact chain effect contains every chain placement. -/
theorem chain_mem_effect (S : System 3 Label) (C M : ℕ)
    (pl : S.Placement)
    (hp : pl ∈ (walkMoves C M).map (Move.toPlacement S)) :
    pl.position ∈ (chainEffect C M).mayWrite := by
  obtain ⟨mv, hm, rfl⟩ := List.mem_map.mp hp
  change mv.1 ∈ ((walkMoves C M).map Prod.fst).toFinset
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hm)

/-- An exact round's write effect contains all its actual placements. -/
theorem round_mem_effect (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ roundSchedule S C M ds i) :
    pl.position ∈ (roundEffect S C M ds i).mayWrite := by
  exact schedule_mem_mayWrite S (roundSchedule S C M ds i) pl hp

/-- Every PROBE pass is part of its initial vacant need. -/
theorem probe_mem_cut (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))) :
    pl.position ∈ (rowDriver C M ds i).cutVacant pInitial true
      (probeTail ds i) := by
  exact Tile.Construction.Prefix.ProbeTailSchedVacNeed.passSchedule_mem_cutVacant
    (d := 3) (L := Label)
    (rowDriver C M ds i) S pInitial true (probeTail ds i) pl
    (probe_mem_cons S C M ds i pl hp)

/-- Every reset placement is in the same row's declared vacant need. -/
theorem reset_mem_need (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length) :
    pl.position ∈ (resetNeedAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length).vacant := by
  exact Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.mem_map_of_mem hp))

/-- Chain cells cannot occur in any later row's PROBE schedule. The
    first row uses the actual native word-length coupling; higher rows
    use the committed vertical separation. -/
theorem chain_probe_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (walkMoves C M).map (Move.toPlacement S))
    (hy : y ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))) :
    x.position ≠ y.position := by
  have hw := chain_mem_effect S C M x hx
  have hv := probe_mem_cut S C M ds i y hy
  intro he
  rw [← he] at hv
  by_cases hi : i = 0
  · subst i
    exact chain_write_miss_probe0 C M ds hlen _ hw hv
  · exact chain_write_miss_probe_later C M ds hlen i
      (by omega) _ hw hv

/-- Chain cells cannot occur in any reset schedule, including row zero. -/
theorem chain_reset_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (walkMoves C M).map (Move.toPlacement S))
    (hy : y ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length) :
    x.position ≠ y.position := by
  have hw := chain_mem_effect S C M x hx
  have hv := reset_mem_need S C M ds i y hy
  intro he
  rw [← he] at hv
  by_cases hi : i = 0
  · subst i
    exact chain_write_miss_reset0 S C M ds hlen _ hw hv
  · exact chain_write_miss_reset_later S C M ds hlen i
      (by omega) _ hw hv

/-- The chain never intersects one whole PROBE+reset round. -/
theorem chain_round_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (walkMoves C M).map (Move.toPlacement S))
    (hy : y ∈ roundSchedule S C M ds i) :
    x.position ≠ y.position := by
  rcases List.mem_append.mp hy with hy | hy
  · exact chain_probe_ne S C M ds hlen i x y hx hy
  · exact chain_reset_ne S C M ds hlen i x y hx hy

/-- Earlier round writes miss every later round write, since the latter is
    contained in the later probe/reset cut's vacant need. -/
theorem earlier_round_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (hds : ds ≠ [])
    (i j : ℕ) (hij : i < j)
    (x y : S.Placement)
    (hx : x ∈ roundSchedule S C M ds i)
    (hy : y ∈ roundSchedule S C M ds j) :
    x.position ≠ y.position := by
  have hw := round_mem_effect S C M ds i x hx
  have hv : y.position ∈
      (rowDriver C M ds j).cutVacant pInitial true (probeTail ds j) ∪
      (resetNeedAt S (rowOffset C M ds j)
        (rowParity j) (probeTail ds j).length).vacant := by
    rcases List.mem_append.mp hy with hprobe | hreset
    · exact Finset.mem_union_left _ (probe_mem_cut S C M ds j y hprobe)
    · exact Finset.mem_union_right _ (reset_mem_need S C M ds j y hreset)
  have hd := earlier_write_disjoint_later_vacant S C M ds hds i j hij
  intro he
  apply (Finset.disjoint_left.mp hd) hw
  rwa [he]

/-- Earlier round writes miss the final PROBE pass by the same certified
    geometry, including the immediately preceding reset. -/
theorem earlier_round_probe_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (hds : ds ≠ [])
    (i j : ℕ) (hij : i < j) (x y : S.Placement)
    (hx : x ∈ roundSchedule S C M ds i)
    (hy : y ∈ (rowDriver C M ds j).passSchedule S pInitial
      (probeWord (rowWord ds j))) :
    x.position ≠ y.position := by
  have hw := round_mem_effect S C M ds i x hx
  have hv := probe_mem_cut S C M ds j y hy
  have hd := earlier_write_disjoint_later_vacant S C M ds hds i j hij
  intro he
  apply (Finset.disjoint_left.mp hd) hw
  rw [he]
  exact Finset.mem_union_left _ hv

/-- In a single round, the PROBE schedule misses its reset vacancies. -/
theorem probe_same_reset_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i)))
    (hy : y ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length) :
    x.position ≠ y.position := by
  have hmust : x.position ∈ (probeEffect S C M ds i).mustWrite :=
    Eq.mpr
      (congrArg
        (fun cells : Finset (Position 3) => x.position ∈ cells)
        (Tile.Construction.Probe.RowProducers.probeEffect_mustWrite_eq S C M ds i))
      (Tile.Construction.Probe.RowProducers.placement_mem_passCells
        (rowDriver C M ds i) S pInitial true (probeTail ds i) x
        (probe_mem_cons S C M ds i x hx))
  have hw : x.position ∈ (probeEffect S C M ds i).mayWrite :=
    (probeEffect S C M ds i).must_subset hmust
  have hv := reset_mem_need S C M ds i y hy
  have hd := probe_same_reset_disjoint S C M ds i
  intro he
  apply (Finset.disjoint_left.mp hd) hw
  rwa [he]

/-- A complete row, PROBE pass + actual translated reset, is position-Nodup
    for every payload word; only source table and coordinate certificates. -/
theorem round_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool) (i : ℕ) :
    ((roundSchedule S C M ds i).map (fun p => p.position)).Nodup := by
  have hprobe : (((rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))).map (fun p => p.position)).Nodup :=
    probe_positions_nodup_offset S (rowParity i) (rowOffset C M ds i) _ _
  have hreset := resetScheduleAt_positions_nodup S hphysics
    (rowOffset C M ds i) (rowParity i) (probeTail ds i).length
  exact positions_nodup_append S _ _ hprobe hreset
    (fun x hx y hy => probe_same_reset_ne S C M ds i x y hx hy)

/-- The initial chain has distinct positions, by the exact committed
    chain_fresh result (the unplaced exit is excluded). -/
theorem chain_positions_nodup (S : System 3 Label) (C M : ℕ) :
    ((((walkMoves C M).map (Move.toPlacement S)).map
      (fun p => p.position))).Nodup := by
  have hfull := (chain_fresh C M).1
  rw [route_full, List.map_append] at hfull
  have hchain := (List.nodup_append.mp hfull).1
  simpa only [List.map_map, Function.comp_def,
    Move.toPlacement_position] using hchain

/-- Every entry prefix member belongs to the chain or one earlier
    continuing round. This is independent of any run witness. -/
theorem entrySchedule_cases (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    ∀ k (pl : S.Placement), pl ∈ entrySchedule S C M ds k →
      pl ∈ (walkMoves C M).map (Move.toPlacement S) ∨
        ∃ i, i < k ∧ pl ∈ roundSchedule S C M ds i := by
  intro k
  induction k with
  | zero =>
      intro pl hp
      exact Or.inl hp
  | succ k ih =>
      intro pl hp
      change pl ∈ entrySchedule S C M ds k ++
        roundSchedule S C M ds k at hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases ih pl hp with hc | ⟨j,hj,hr⟩
        · exact Or.inl hc
        · exact Or.inr ⟨j, by omega, hr⟩
      · exact Or.inr ⟨k, by omega, hp⟩

/-- No duplicate position anywhere in an entry prefix. Every pair
    of chronological stages is handled by a source separation result. -/
theorem entrySchedule_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool) (hds : ds ≠ [])
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∀ k, k ≤ val ds →
      ((entrySchedule S C M ds k).map (fun pl => pl.position)).Nodup := by
  intro k
  induction k with
  | zero =>
      intro _
      exact chain_positions_nodup S C M
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hround := round_positions_nodup S hphysics C M ds k
      change ((entrySchedule S C M ds k ++
        roundSchedule S C M ds k).map (fun pl => pl.position)).Nodup
      exact positions_nodup_append S _ _ hprev hround (by
        intro x hx y hy
        rcases entrySchedule_cases S C M ds k x hx with hc | ⟨i,hi,hr⟩
        · exact chain_round_ne S C M ds hlen k x y hc hy
        · exact earlier_round_ne S C M ds hds i k hi x y hr hy)

/-- Whole P5 chronology: chain + every continuing PROBE/reset round
    + the final PROBE pass, with NO repeated physical position. -/
theorem completeSchedule_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool)
    (hds : ds ≠ [])
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ((completeSchedule S C M ds).map
      (fun pl => pl.position)).Nodup := by
  have hprefix := entrySchedule_positions_nodup S hphysics C M ds
    hds hlen (val ds) le_rfl
  have hfinal : (((rowDriver C M ds (val ds)).passSchedule S pInitial
      (probeWord (rowWord ds (val ds)))).map
        (fun pl => pl.position)).Nodup :=
    probe_positions_nodup_offset S (rowParity (val ds))
      (rowOffset C M ds (val ds)) _ _
  exact positions_nodup_append S _ _ hprefix hfinal (by
    intro x hx y hy
    rcases entrySchedule_cases S C M ds (val ds) x hx with hc | ⟨i,hi,hr⟩
    · exact chain_probe_ne S C M ds hlen (val ds) x y hc hy
    · exact earlier_round_probe_ne S C M ds hds i (val ds) hi x y hr hy)

end Tile.Construction.Passes.Lift.WholeSchedule

#print axioms Tile.Construction.Passes.Lift.WholeSchedule.round_mem_effect
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.probe_mem_cut
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.chain_probe_ne
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.chain_reset_ne
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.earlier_round_ne
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.earlier_round_probe_ne
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.probe_same_reset_ne
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.round_positions_nodup
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.entrySchedule_positions_nodup
#print axioms Tile.Construction.Passes.Lift.WholeSchedule.completeSchedule_positions_nodup
