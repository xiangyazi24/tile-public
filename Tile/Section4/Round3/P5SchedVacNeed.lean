/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5ScheduleBounds
public import Tile.Section4.Round3.P5DiagnosticInitialMaterial

@[expose] public section


/-!
# Every schedule cell is an initial vacancy (P5 crop family, `schedFree`)

For every `C`, `M`, `ds` and every system `S` over the pinned labels, each
cell written by the complete PROBE6 schedule lies in
`initialVacNeed S C M ds = chainVacantPos C M ∪ initialVacantReserve S C M ds`:

* the chain placements are the route part of `chainVacantPos`;
* the probe pass of row `k ≤ val ds` lies in that row's `cutVacant`;
* the reset of row `k < val ds` lies in that row's `resetNeedAt` vacancy.

Consequently `ChainEntryMaterial.vacant` alone discharges the `schedFree`
clause of `CropBoundaryDiscipline`, with no finite certificate. No
hypothesis on `C`, `M`, `ds` is needed.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5SchedVacNeed

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame
open Tile.Section4.Round3.ProbeRowLedger
open Tile.Section4.Round3.ProbeRowsAllCuts
open Tile.Section4.Round3.ProbeRowsRegionalComplete
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.P5DiagnosticInitialMaterial

private theorem cellPos_keyPos_sv (q : Position 3) : cellPos (keyPos q) = q := by
  funext i
  fin_cases i <;> rfl

/-- Every placement of a pass lies in the `cutVacant` of its entry cut. -/
theorem passSchedule_mem_cutVacant {d : ℕ} {L : Type*} [DecidableEq L]
    (D : Driver d L) (S : System d L) (s : D.State) (b : Bool) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    pl.position ∈ D.cutVacant s b w := by
  obtain ⟨t, ht, m, hm, rfl⟩ := (D.mem_passSchedule S s (b :: w) pl).mp hpl
  refine Finset.mem_union_left _ (mem_listUnion.mpr ⟨t, ht, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hm))

/-- The probe pass of row `k` lies in the initial reserve when `k ≤ val ds`. -/
theorem probe_mem_reserve (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (k : ℕ) (hk : k ≤ val ds) (pl : S.Placement)
    (hpl : pl ∈ (rowDriver C M ds k).passSchedule S pInitial
      (probeWord (rowWord ds k))) :
    pl.position ∈ initialVacantReserve S C M ds := by
  rw [probeWord_eq_cons_tail] at hpl
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  · exact passSchedule_mem_cutVacant _ S _ _ _ pl hpl

/-- The reset of row `k` lies in the initial reserve when `k < val ds`. -/
theorem reset_mem_reserve (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (k : ℕ) (hk : k < val ds) (pl : S.Placement)
    (hpl : pl ∈ resetScheduleAt S (rowOffset C M ds k) (rowParity k)
      (probeTail ds k).length) :
    pl.position ∈ initialVacantReserve S C M ds := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩)
  · exact Finset.mem_range.mpr hk
  · exact Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hpl))

/-- Every placement of the chronological prefix up to row `k ≤ val ds`
writes an initial vacancy. -/
theorem entrySchedule_mem_initialVacNeed (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    ∀ k, k ≤ val ds → ∀ pl ∈ entrySchedule S C M ds k,
      pl.position ∈ initialVacNeed S C M ds
  | 0, _, pl, hpl => by
      simp only [entrySchedule, List.mem_map] at hpl
      obtain ⟨m, hm, rfl⟩ := hpl
      refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
      exact List.mem_map.mpr ⟨m, List.mem_append_left _ hm, rfl⟩
  | k + 1, hk, pl, hpl => by
      simp only [entrySchedule, roundSchedule, List.mem_append] at hpl
      rcases hpl with hpl | hpl | hpl
      · exact entrySchedule_mem_initialVacNeed S C M ds k (by omega) pl hpl
      · exact Finset.mem_union_right _
          (probe_mem_reserve S C M ds k (by omega) pl hpl)
      · exact Finset.mem_union_right _
          (reset_mem_reserve S C M ds k (by omega) pl hpl)

/-- Every placement of the complete schedule writes an initial vacancy. -/
theorem completeSchedule_mem_initialVacNeed (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (pl : S.Placement) (hpl : pl ∈ completeSchedule S C M ds) :
    pl.position ∈ initialVacNeed S C M ds := by
  simp only [completeSchedule, List.mem_append] at hpl
  rcases hpl with hpl | hpl
  · exact entrySchedule_mem_initialVacNeed S C M ds (val ds) le_rfl pl hpl
  · exact Finset.mem_union_right _
      (probe_mem_reserve S C M ds (val ds) le_rfl pl hpl)

/-- **Family lemma.** For all `C`, `M`, `ds` and every system `S`, every
schedule cell lies in `initialVacNeed S C M ds`. -/
theorem schedCell_mem_initialVacNeed (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (q : Position 3) (hq : SchedCell C M ds (keyPos q)) :
    q ∈ initialVacNeed S C M ds := by
  have hmap := congrArg (List.map Prod.fst) (completeSchedule_eq_idx S C M ds)
  simp only [List.map_map, Function.comp_def] at hmap
  have hq' : keyPos q ∈
      (completeSchedule S C M ds).map (fun pl => keyPos pl.position) := by
    rw [hmap]
    exact hq
  obtain ⟨pl, hpl, hkey⟩ := List.mem_map.mp hq'
  have hpos : pl.position = q := by
    rw [← cellPos_keyPos_sv pl.position, ← cellPos_keyPos_sv q, hkey]
  rw [← hpos]
  exact completeSchedule_mem_initialVacNeed S C M ds pl hpl

end Tile.Section4.Round3.P5SchedVacNeed

#print axioms Tile.Section4.Round3.P5SchedVacNeed.schedCell_mem_initialVacNeed