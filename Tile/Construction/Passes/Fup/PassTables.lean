/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.RouteTables
import all Tile.Construction.Passes.Fup.PieceGenerated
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
template.  All frames are station frames (`Tile.Construction.Passes.Fup.RouteTables`):
stations at `x`-origins `-32 m`, the prefix at `0`, the segment with `a`
stations to its east at `-32 a`, the head at `-32 n`.

`x`-extents: station `[-1, 31]`, segment `[-1, 32]`, prefix (with its exit)
`[31, 32]`, head `[-3, 1]`; so a segment meets a station only at pitch
offsets `-1, 0, 1`, and the prefix and head meet a station or segment only
at offset `0` (`fup_pass_forced_full` does the arithmetic).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PassTables

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables

/-! ## Extents and blockers

Proved on the `FUP.1` tables and transported along the row shift of pass `j`
(`Tile.Construction.Passes.Fup.Tables.stationTable_shift`,
`Tile.Construction.Passes.Fup.RouteTables.*_shift`). -/

private theorem prefix_x_one : ∀ (p : Bool),
    ∀ e ∈ prefixTable 0 p ++ [prefixExit 0 p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro p e he
  rcases List.mem_append.mp he with he | he
  · have h := slab_of_cells (prefixTable_cells0 p) Tile.Construction.Passes.Fup.Cells.TR_slab e he
    simp only [Tile.Geometry.Segments.InReg] at h
    omega
  · rw [List.mem_singleton.mp he]
    show (31 : ℤ) ≤ 31 ∧ (31 : ℤ) ≤ 32
    exact ⟨by omega, by omega⟩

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
  intro p e he
  have h := slab_of_cells (headTable_cells0 p) Tile.Construction.Passes.Fup.Cells.HR_slab e he
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

theorem head_x : ∀ (j : Fin 9) (p : Bool),
    ∀ e ∈ headTable j p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  intro j p
  rw [headTable_shift j p]
  exact forall_shiftEntries (P := fun c => -3 ≤ c.1 ∧ c.1 ≤ 1) (head_x_one p)

private theorem station_guide_one : ∀ (p b : Bool),
    ∃ e ∈ stationTable 0 p b, e.cell = ((31 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  intro p b
  exact exists_of_cells (stationTable_cells0 p b) (Tile.Construction.Passes.Fup.Cells.station_guide
      _ b b)

/-- Every station template carries the guide cell `(31,8,6)`: the blocker of
the prefix and, one pitch east, of every nonfinal segment. -/
theorem station_guide : ∀ (j : Fin 9) (p b : Bool),
    ∃ e ∈ stationTable j p b, e.cell = ((31 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  intro j p b
  rw [stationTable_shift j p b]
  exact exists_shiftEntries (P := fun c => c = ((31 : ℤ), (8 : ℤ), (6 : ℤ))) (station_guide_one p b)

/-! ## Disjointness of the phases

Pairwise cell comparisons are done on natural-number keys (`nkey`), with a
Boolean check `disjB` evaluated by the kernel; equal cells have equal keys,
so a check that finds no common key proves the cells distinct.  (A direct
`decide` on the propositional pairwise statements was tried first and
exhausted memory.) -/

theorem stationTable_cells (j : Fin 9) (p b : Bool) :
    (stationTable j p b).map Entry.cell = (stationTable 0 p b).map Entry.cell := by
  rw [stationTable_shift j p b, cells_shiftEntries]

theorem prefixTable_cells (j : Fin 9) (p : Bool) :
    (prefixTable j p).map Entry.cell = (prefixTable 0 p).map Entry.cell := by
  rw [prefixTable_shift j p, cells_shiftEntries]

theorem segTable_cells (j : Fin 9) (p east : Bool) :
    (segTable j p east).map Entry.cell = (segTable 0 p east).map Entry.cell := by
  rw [segTable_shift j p east, cells_shiftEntries]

theorem headTable_cells (j : Fin 9) (p : Bool) :
    (headTable j p).map Entry.cell = (headTable 0 p).map Entry.cell := by
  rw [headTable_shift j p, cells_shiftEntries]

end Tile.Construction.Passes.Fup.PassTables
