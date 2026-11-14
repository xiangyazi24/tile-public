/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupRouteTables
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas

@[expose] public section


/-!
# FUP one-pass footprint facts (BOARD P11)

Finite facts on the zero-origin tables that glue the four phases of one FUP
pass (stations, prefix, segments, head) into one forced run: the phases'
cells are pairwise disjoint at every pitch at which two of them can meet,
and the blockers each later phase needs are cells of an earlier phase's
template.  All frames are station frames (`PassDriverFupRouteTables`):
stations at `x`-origins `-32 m`, the prefix at `0`, the segment with `a`
stations to its east at `-32 a`, the head at `-32 n`.

`x`-extents: station `[-1, 31]`, segment `[-1, 32]`, prefix (with its exit)
`[31, 32]`, head `[-3, 1]`; so a segment meets a station only at pitch
offsets `-1, 0, 1`, and the prefix and head meet a station or segment only
at offset `0` (`fup_pass_forced_full` does the arithmetic).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupPassTables

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteTables

/-! ## Extents and blockers

Proved on the `FUP.1` tables and transported along the row shift of pass `j`
(`PassDriverFupTables.stationTable_shift`, `PassDriverFupRouteTables.*_shift`). -/

private theorem prefix_x_one : ∀ (p : Bool),
    ∀ e ∈ prefixTable 0 p ++ [prefixExit 0 p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  decide +kernel

theorem prefix_x : ∀ (j : Fin 9) (p : Bool),
    ∀ e ∈ prefixTable j p ++ [prefixExit j p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro j p e he
  rcases List.mem_append.mp he with h | h
  · rw [prefixTable_shift j p] at h
    obtain ⟨e₀, he₀, rfl⟩ := mem_shiftEntries h
    exact prefix_x_one p e₀ (List.mem_append_left _ he₀)
  · rw [List.mem_singleton] at h
    subst h
    exact prefix_x_one p (prefixExit 0 p) (List.mem_append_right _ (List.mem_singleton_self _))

private theorem head_x_one : ∀ (p : Bool),
    ∀ e ∈ headTable 0 p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  decide +kernel

theorem head_x : ∀ (j : Fin 9) (p : Bool),
    ∀ e ∈ headTable j p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  intro j p
  rw [headTable_shift j p]
  exact forall_shiftEntries (P := fun c => -3 ≤ c.1 ∧ c.1 ≤ 1) (head_x_one p)

private theorem station_guide_one : ∀ (p b : Bool),
    ∃ e ∈ stationTable 0 p b, e.cell = ((31 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  decide +kernel

/-- Every station template carries the guide cell `(31,8,6)`: the blocker of
the prefix and, one pitch east, of every nonfinal segment. -/
theorem station_guide : ∀ (j : Fin 9) (p b : Bool),
    ∃ e ∈ stationTable j p b, e.cell = ((31 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  intro j p b
  rw [stationTable_shift j p b]
  exact exists_shiftEntries (P := fun c => c = ((31 : ℤ), (8 : ℤ), (6 : ℤ))) (station_guide_one p b)

private theorem prefix_fork_one : ∀ (p : Bool),
    ∃ e ∈ prefixTable 0 p, e.cell = ((31 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  decide +kernel

/-- The prefix ends at the fork `(31,8,5)`, the parent of the east segment. -/
theorem prefix_fork : ∀ (j : Fin 9) (p : Bool),
    ∃ e ∈ prefixTable j p, e.cell = ((31 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro j p
  rw [prefixTable_shift j p]
  exact exists_shiftEntries (P := fun c => c = ((31 : ℤ), (8 : ℤ), (5 : ℤ))) (prefix_fork_one p)

private theorem head_first_mem_one : ∀ (p : Bool),
    ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p) ∈ headTable 0 p := by
  decide +kernel

/-- The head's first tile. -/
theorem head_first_mem : ∀ (j : Fin 9) (p : Bool),
    ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) ∈ headTable j p := by
  intro j p
  rw [headTable_shift j p, headRow_shift j p]
  exact mem_shiftEntries_of_mem (876 * j.val) (head_first_mem_one p)

/-! ## Disjointness of the phases

Pairwise cell comparisons are done on natural-number keys (`nkey`), with a
Boolean check `disjB` evaluated by the kernel; equal cells have equal keys,
so a check that finds no common key proves the cells distinct.  (A direct
`decide` on the propositional pairwise statements was tried first and
exhausted memory.) -/

/-- A natural-number key of a cell. -/
def nkey (c : Cell) : ℕ :=
  ((c.1 + 64).toNat * 256 + (c.2.1 + 64).toNat) * 256 + (c.2.2 + 64).toNat

/-- A cell translated by `dx` in `x`. -/
def shiftCell (dx : ℤ) (c : Cell) : Cell := (c.1 + dx, c.2.1, c.2.2)

/-- The keys of the cells of `l`, translated by `dx`. -/
def keys (dx : ℤ) (l : List Entry) : List ℕ := l.map fun e => nkey (shiftCell dx e.cell)

/-- No cell of `l` is a cell of `l'` translated by `dx`. -/
def disjB (l : List Entry) (dx : ℤ) (l' : List Entry) : Bool :=
  let ks := keys dx l'
  l.all fun e => !(ks.contains (nkey e.cell))

theorem disjB_sound {l l' : List Entry} {dx : ℤ} (h : disjB l dx l' = true) :
    ∀ e ∈ l, ∀ e' ∈ l', e.cell ≠ shiftCell dx e'.cell := by
  intro e he e' he' heq
  have h1 := List.all_eq_true.mp h e he
  have hmem : nkey e.cell ∈ keys dx l' := by
    rw [heq]
    exact List.mem_map_of_mem he'
  have h2 : (keys dx l').contains (nkey e.cell) = true := List.contains_iff_mem.mpr hmem
  have h1' : (!(keys dx l').contains (nkey e.cell)) = true := h1
  rw [h2] at h1'
  exact absurd h1' (by decide)

theorem shiftCell_zero (c : Cell) : shiftCell 0 c = c := by
  simp [shiftCell]

/-- The keys of a list of entries depend only on its cells. -/
theorem keys_eq_of_cells {dx : ℤ} {l₁ l₂ : List Entry} (h : l₁.map Entry.cell = l₂.map Entry.cell) :
    keys dx l₁ = keys dx l₂ := by
  have e : ∀ l : List Entry, keys dx l = (l.map Entry.cell).map (fun c => nkey (shiftCell dx c)) :=
    fun l => by unfold keys; rw [List.map_map]; rfl
  rw [e, e, h]

/-- `disjB` depends only on the cells of its two lists. -/
theorem disjB_eq_of_cells {dx : ℤ} {l₁ l₂ l₁' l₂' : List Entry}
    (h : l₁.map Entry.cell = l₂.map Entry.cell) (h' : l₁'.map Entry.cell = l₂'.map Entry.cell) :
    disjB l₁ dx l₁' = disjB l₂ dx l₂' := by
  have e : ∀ l l' : List Entry,
      disjB l dx l' = (l.map Entry.cell).all (fun c => !((keys dx l').contains (nkey c))) :=
    fun l l' => by
      show l.all (fun e => !((keys dx l').contains (nkey e.cell))) = _
      rw [List.all_map]; rfl
  rw [e, e, h, keys_eq_of_cells h']

theorem stationTable_cells (j : Fin 9) (p b : Bool) :
    (stationTable j p b).map Entry.cell = (stationTable 0 p b).map Entry.cell := by
  rw [stationTable_shift j p b, cells_shiftEntries]

theorem prefixTable_cells (j : Fin 9) (p : Bool) :
    (prefixTable j p).map Entry.cell = (prefixTable 0 p).map Entry.cell := by
  rw [prefixTable_shift j p, cells_shiftEntries]

theorem prefixExit_cells (j : Fin 9) (p : Bool) :
    (prefixTable j p ++ [prefixExit j p]).map Entry.cell =
      (prefixTable 0 p ++ [prefixExit 0 p]).map Entry.cell := by
  rw [List.map_append, List.map_append, prefixTable_cells j p, List.map_singleton,
    List.map_singleton, prefixExit_cell j p]

theorem segTable_cells (j : Fin 9) (p east : Bool) :
    (segTable j p east).map Entry.cell = (segTable 0 p east).map Entry.cell := by
  rw [segTable_shift j p east, cells_shiftEntries]

theorem headTable_cells (j : Fin 9) (p : Bool) :
    (headTable j p).map Entry.cell = (headTable 0 p).map Entry.cell := by
  rw [headTable_shift j p, cells_shiftEntries]

private theorem station_prefix_check_one : ∀ (p b : Bool),
    disjB (stationTable 0 p b) 0 (prefixTable 0 p ++ [prefixExit 0 p]) = true := by
  decide +kernel

theorem station_prefix_check : ∀ (j : Fin 9) (p b : Bool),
    disjB (stationTable j p b) 0 (prefixTable j p ++ [prefixExit j p]) = true := by
  intro j p b
  rw [disjB_eq_of_cells (stationTable_cells j p b) (prefixExit_cells j p)]
  exact station_prefix_check_one p b

private theorem seg_prefix_check_one : ∀ (p east : Bool),
    disjB (segTable 0 p east) 0 (prefixTable 0 p) = true := by
  decide +kernel

theorem seg_prefix_check : ∀ (j : Fin 9) (p east : Bool),
    disjB (segTable j p east) 0 (prefixTable j p) = true := by
  intro j p east
  rw [disjB_eq_of_cells (segTable_cells j p east) (prefixTable_cells j p)]
  exact seg_prefix_check_one p east

private theorem head_station_check_one : ∀ (p b : Bool),
    disjB (headTable 0 p) 0 (stationTable 0 p b) = true := by
  decide +kernel

theorem head_station_check : ∀ (j : Fin 9) (p b : Bool),
    disjB (headTable j p) 0 (stationTable j p b) = true := by
  intro j p b
  rw [disjB_eq_of_cells (headTable_cells j p) (stationTable_cells j p b)]
  exact head_station_check_one p b

private theorem head_seg_check_one : ∀ (p east : Bool),
    disjB (headTable 0 p) 0 (segTable 0 p east) = true := by
  decide +kernel

theorem head_seg_check : ∀ (j : Fin 9) (p east : Bool),
    disjB (headTable j p) 0 (segTable j p east) = true := by
  intro j p east
  rw [disjB_eq_of_cells (headTable_cells j p) (segTable_cells j p east)]
  exact head_seg_check_one p east

theorem station_prefix_disjoint (j : Fin 9) (p b : Bool) :
    ∀ e ∈ stationTable j p b, ∀ e' ∈ prefixTable j p ++ [prefixExit j p], e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (station_prefix_check j p b) e he e' he'
  rwa [shiftCell_zero] at this

theorem seg_prefix_disjoint (j : Fin 9) (p east : Bool) :
    ∀ e ∈ segTable j p east, ∀ e' ∈ prefixTable j p, e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (seg_prefix_check j p east) e he e' he'
  rwa [shiftCell_zero] at this

theorem head_station_disjoint (j : Fin 9) (p b : Bool) :
    ∀ e ∈ headTable j p, ∀ e' ∈ stationTable j p b, e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (head_station_check j p b) e he e' he'
  rwa [shiftCell_zero] at this

theorem head_seg_disjoint (j : Fin 9) (p east : Bool) :
    ∀ e ∈ headTable j p, ∀ e' ∈ segTable j p east, e.cell ≠ e'.cell := by
  intro e he e' he'
  have := disjB_sound (head_seg_check j p east) e he e' he'
  rwa [shiftCell_zero] at this

end Tile.Section4.Round3.PassDriverFupPassTables
