/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowFrame
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.ATAM.ResidueLedger

@[expose] public section


/-!
# Positional effects and reset requirements for the PROBE row ledger

Effects contain the exact scheduled placements, excluding the exposed handoff.
The reset requirement uses the fork, guides, and head guard from `ResetCut`,
together with its scheduled vacancies and exit vacancy. The singleton frontier
is separate: a positional ledger does not certify enabled moves.

These adapters do not assert cross-generation separation or initial support.
Those facts must establish coverage before `CutNeed.holds_of_ledger` can be
used at a later entry.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowLedger

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord Tile.Section4.Round3.ProbeRowFrame

/-! ## Exact effects and endpoint transport -/

/-- The exact positional effect of a schedule: every listed cell is written,
and no other cell is assigned to this stage. -/
def scheduleEffect {d : ℕ} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (schedule : List S.Placement) : Effect d where
  mayWrite := (schedule.map (·.position)).toFinset
  mustWrite := (schedule.map (·.position)).toFinset
  must_subset := le_refl _

/-- Advance any initial ledger through a forced prefix with the stated exact
schedule. Initial occupied cells persist; scheduled cells become occupied;
reserved cells outside the schedule stay vacant. -/
theorem scheduleEffect_holds_advance {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {N : ℕ} (F : ForcedPrefix S N)
    (schedule : List S.Placement)
    (hpl : List.ofFn (fun i : Fin N =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) = schedule)
    (L : Ledger d) (hL : L.Holds (F.state 0).1) :
    (L.advance (scheduleEffect S schedule)).Holds (F.state (Fin.last N)).1 := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rcases Finset.mem_union.mp hq with hq | hq
    · exact F.endpoint_occupied_of_initial q (hL.1 q hq)
    · obtain ⟨pl, hplmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      exact F.endpoint_occupied_of_mem schedule hpl pl hplmem
  · obtain ⟨hqL, hqE⟩ := Finset.mem_sdiff.mp hq
    apply F.endpoint_vacant_of_not_mem schedule hpl q (hL.2 q hqL)
    intro pl hmem heq
    apply hqE
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pl, hmem, heq.symm⟩)

/-- The exact effect of row `k`, in the physical frame fixed by the chain
endpoint. The final handoff belongs to the following stage. -/
def probeEffect (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) : Effect 3 where
  mayWrite := (rowDriver n m ds k).passCells S pInitial true (probeTail ds k)
  mustWrite := (rowDriver n m ds k).passCells S pInitial true (probeTail ds k)
  must_subset := le_refl _

/-- The reset schedule translated to the physical origin of its current row. -/
def resetScheduleAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) :
    List S.Placement :=
  (resetSchedule S p r).map (fun pl => ⟨Position.translate v pl.position, pl.tile⟩)

/-- The translated reset writes exactly its tail, column pass and head path;
the next row's LU handoff is excluded. -/
def resetEffectAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) : Effect 3 :=
  scheduleEffect S (resetScheduleAt S v p r)

/-! ## Reset entry needs -/

/-- The finite positional part of the translated reset cut. Guides range over
all `r+1` stations, including both the head and final station. -/
def resetNeedAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) : CutNeed 3 where
  occupied := {Position.translate v (pos 31 1 0)} ∪
    (Finset.range (r + 1)).image (fun j => Position.translate v
      (Position.translate ((probeDriver p).origin j) (pos 31 8 6))) ∪
    {Position.translate v (Position.translate ((probeDriver p).origin r) (pos (-1) 8 4))}
  vacant := ((resetScheduleAt S v p r).map (·.position)).toFinset ∪
    {Position.translate v (resetExit p r).1}

/-- Materializing the reset need is equivalent to its five positional
requirements. This is independent of the frontier and uses the actual
`ResetCut` coordinates, translated by `v`. -/
theorem resetNeed_holds_iff (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (st : S.State) :
    (resetNeedAt S v p r).Holds st.1 ↔
      (¬ Configuration.Vacant st.1 (Position.translate v (pos 31 1 0))) ∧
      (∀ j : ℕ, j ≤ r → ¬ Configuration.Vacant st.1
        (Position.translate v (Position.translate ((probeDriver p).origin j) (pos 31 8 6)))) ∧
      (¬ Configuration.Vacant st.1
        (Position.translate v (Position.translate ((probeDriver p).origin r) (pos (-1) 8 4)))) ∧
      (∀ pl ∈ resetSchedule S p r,
        Configuration.Vacant st.1 (Position.translate v pl.position)) ∧
      Configuration.Vacant st.1 (Position.translate v (resetExit p r).1) := by
  constructor
  · rintro ⟨hocc, hvac⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hocc _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
    · intro j hj
      exact hocc _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)))
    · exact hocc _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · intro pl hpl
      apply hvac _ (Finset.mem_union_left _ (List.mem_toFinset.mpr ?_))
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨pl, hpl, rfl⟩, rfl⟩
    · exact hvac _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · rintro ⟨hfork, hguides, hhead, hroute, hexit⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rcases Finset.mem_union.mp hq with hq | hq
      · rcases Finset.mem_union.mp hq with hq | hq
        · rw [Finset.mem_singleton.mp hq]; exact hfork
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
          exact hguides j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · rw [Finset.mem_singleton.mp hq]; exact hhead
    · rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨pl', hpl', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
        obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hpl'
        exact hroute pl hpl
      · rw [Finset.mem_singleton.mp hq]; exact hexit

/-- At zero translation, adding the actual reset frontier to the positional
need recovers exactly the original `ResetCut`, without new assumptions. -/
theorem resetNeed_zero_iff (S : System 3 Label) (p : Parity) (r : ℕ) (st : S.State) :
    ((resetNeedAt S 0 p r).Holds st.1 ∧
      (∃ F : EnabledFrontier S st,
        F.moves = {(pos 31 2 0, PassDriverProbe.headTile p (pDone false))})) ↔
      ResetCut S st p r := by
  rw [resetNeed_holds_iff]
  simp only [Position.translate, zero_add]
  constructor
  · rintro ⟨⟨hf, hg, hh, hv, he⟩, hfr⟩
    exact ⟨hf, hg, hh, hv, he, hfr⟩
  · intro h
    exact ⟨⟨h.fork, h.guides, h.headGuard, h.vacant, h.exitVacant⟩, h.frontier⟩

end Tile.Section4.Round3.ProbeRowLedger

#print axioms Tile.Section4.Round3.ProbeRowLedger.scheduleEffect_holds_advance
#print axioms Tile.Section4.Round3.ProbeRowLedger.resetNeed_holds_iff
#print axioms Tile.Section4.Round3.ProbeRowLedger.resetNeed_zero_iff
