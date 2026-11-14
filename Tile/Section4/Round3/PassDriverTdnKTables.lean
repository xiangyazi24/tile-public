/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTDNStock
public import Tile.Section4.Round3.PassDriverTDNKGenerated
public import Tile.Section4.Round3.PassDriverTdnTables
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Data.Nat.Lemmas

@[expose] public section


/-!
# `TDN.1 .. TDN.12` tables: one cell template per parity, rows per pass

`PassDriverTDNKGenerated` (`gen_round5_tdn_k_lean.py`) gives, for every pass
`TDN.(j+1)` (`j : Fin 12`) and parity `p`, the stock rows of each piece over a
cell template that depends on the parity only (the generator checks that every
pass has the same cells as `TDN.12`).  This module assembles the numeric
tables of `PassDriverTdnTables` from them, now indexed by `j`:

* `stationTable j p b`, `prefixTable j p`, `segTable j p east`,
  `headTable j p`: cells zipped with rows (`mkE`);
* `nextLUEntry j p`: the next pass's move on the gate's `+z` face, row
  `nextRow j p` (`TDN.(j+2)`'s launch at the other parity for `j < 11`, the
  `LAND` Q6SER first LU for `j = 11`).

Every geometric fact is proved once on the cell template (`decide` over the
parities) and transported to all `j` (`mem_mkE`, `map_cell_mkE`, with the
kernel-checked length equalities); only the facts that mention rows are
decided over `j`.  The statements are those of `PassDriverTdnTables` with an
extra first argument `j`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTdnKTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTDNKGenerated
open Tile.Section4.Round3.PassDriverTdnTables (readGuardCell exitGuardCell readGuard exitGuard
  nkey shiftCell keys disjB disjB_sound shiftCell_zero)

/-! ## Zipping cells with rows -/

/-- Cells zipped with rows. -/
def mkE (cs : List Cell) (rs : List ℕ) : List Entry :=
  List.zipWith (fun c r => (c.1, c.2.1, c.2.2, r)) cs rs

theorem mem_mkE {cs : List Cell} {rs : List ℕ} {e : Entry} (h : e ∈ mkE cs rs) :
    e.cell ∈ cs := by
  induction cs generalizing rs with
  | nil => simp [mkE] at h
  | cons c cs ih =>
      cases rs with
      | nil => simp [mkE] at h
      | cons r rs =>
          simp only [mkE, List.zipWith_cons_cons, List.mem_cons] at h
          rcases h with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)

theorem map_cell_mkE : ∀ (cs : List Cell) (rs : List ℕ), rs.length = cs.length →
    (mkE cs rs).map Entry.cell = cs
  | [], _, _ => by simp [mkE]
  | _ :: _, [], h => by simp at h
  | c :: cs, r :: rs, h => by
      simp only [mkE, List.zipWith_cons_cons, List.map_cons]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      exact congrArg₂ List.cons rfl (map_cell_mkE cs rs h)

theorem exists_mkE {cs : List Cell} {rs : List ℕ} (h : rs.length = cs.length) {c : Cell}
    (hc : c ∈ cs) : ∃ e ∈ mkE cs rs, e.cell = c := by
  rw [← map_cell_mkE cs rs h] at hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact ⟨e, he, rfl⟩

/-! ## Cells and rows -/

def stationCells (p b : Bool) : List Cell :=
  match p, b with
  | false, false => cellsEStationB0
  | false, true => cellsEStationB1
  | true, false => cellsOStationB0
  | true, true => cellsOStationB1

def prefixCells (p : Bool) : List Cell := if p then cellsOPrefix else cellsEPrefix

def segCells (p east : Bool) : List Cell :=
  match p, east with
  | false, false => cellsESegWest
  | false, true => cellsESegEast
  | true, false => cellsOSegWest
  | true, true => cellsOSegEast

def headCells (p : Bool) : List Cell := if p then cellsOHead else cellsEHead

def stationRows (j : Fin 12) (p b : Bool) : List ℕ :=
  (match p, b with
    | false, false => rowsEStationB0
    | false, true => rowsEStationB1
    | true, false => rowsOStationB0
    | true, true => rowsOStationB1).getD j.val []

def prefixRows (j : Fin 12) (p : Bool) : List ℕ :=
  (if p then rowsOPrefix else rowsEPrefix).getD j.val []

def segRows (j : Fin 12) (p east : Bool) : List ℕ :=
  (match p, east with
    | false, false => rowsESegWest
    | false, true => rowsESegEast
    | true, false => rowsOSegWest
    | true, true => rowsOSegEast).getD j.val []

def headRows (j : Fin 12) (p : Bool) : List ℕ :=
  (if p then rowsOHead else rowsEHead).getD j.val []

def nextRow (j : Fin 12) (p : Bool) : ℕ := (if p then nextO else nextE).getD j.val 0

theorem stationRows_length : ∀ (j : Fin 12) (p b : Bool),
    (stationRows j p b).length = (stationCells p b).length := by
  decide +kernel

theorem prefixRows_length : ∀ (j : Fin 12) (p : Bool),
    (prefixRows j p).length = (prefixCells p).length := by
  decide +kernel

theorem segRows_length : ∀ (j : Fin 12) (p east : Bool),
    (segRows j p east).length = (segCells p east).length := by
  decide +kernel

theorem headRows_length : ∀ (j : Fin 12) (p : Bool),
    (headRows j p).length = (headCells p).length := by
  decide +kernel

/-! ## The tables -/

def stationTable (j : Fin 12) (p b : Bool) : List Entry := mkE (stationCells p b) (stationRows j p b)
def prefixTable (j : Fin 12) (p : Bool) : List Entry := mkE (prefixCells p) (prefixRows j p)
def segTable (j : Fin 12) (p east : Bool) : List Entry := mkE (segCells p east) (segRows j p east)
def headTable (j : Fin 12) (p : Bool) : List Entry := mkE (headCells p) (headRows j p)

/-- Stock row of the launch tile `(-1,1,1)`. -/
def launchRow (j : Fin 12) (p : Bool) : ℕ := (stationRows j p false).headD 0

/-- Stock row of the decision fork `(31,1,0)`. -/
def forkRow (j : Fin 12) (p : Bool) : ℕ :=
  (((stationTable j p false).find? fun e => decide (e.cell = ((31 : ℤ), (1 : ℤ), (0 : ℤ)))).map
    (·.row)).getD 0

/-- Stock row of the first tile of the pass's own return route. -/
def resetRow (j : Fin 12) (p : Bool) : ℕ := (prefixRows j p).headD 0

def segRow (j : Fin 12) (p east : Bool) : ℕ := (segRows j p east).headD 0
def headRow (j : Fin 12) (p : Bool) : ℕ := (headRows j p).headD 0

/-- The exit move of a station (checked, not placed). -/
def exitTable (j : Fin 12) (p final : Bool) : Entry :=
  if final then (31, 2, 0, resetRow j p) else (31, 1, 1, launchRow j p)

/-- The exit of the prefix: the east segment's first tile. -/
def prefixExit (j : Fin 12) (p : Bool) : Entry := (31, 8, 4, segRow j p true)

/-- The exit of a segment. -/
def segExit (j : Fin 12) (p final : Bool) : Entry :=
  if final then (-1, 8, 6, headRow j p) else (-1, 8, 4, segRow j p false)

/-- The next pass's move on the gate's `+z` face, in the head's own frame. -/
def nextLURaw (j : Fin 12) (p : Bool) : Entry := (0, 18, -6, nextRow j p)

/-- The next pass's move, westmost station frame (not placed by the pass). -/
def nextLUEntry (j : Fin 12) (p : Bool) : Entry := (-1, 18, -6, nextRow j p)

def gateTable (j : Fin 12) (p : Bool) : List Entry := headTable j p ++ [nextLUEntry j p]

/-! ## Facts on rows (decided over `j`) -/

theorem stationTable_head : ∀ (j : Fin 12) (p b : Bool),
    (stationTable j p b).head? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ), launchRow j p) := by
  decide +kernel

theorem stationTable_fork_mem : ∀ (j : Fin 12) (p b : Bool),
    ((31 : ℤ), (1 : ℤ), (0 : ℤ), forkRow j p) ∈ stationTable j p b := by
  decide +kernel

theorem prefixTable_head : ∀ (j : Fin 12) (p : Bool),
    (prefixTable j p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) := by
  decide +kernel

theorem segTable_head : ∀ (j : Fin 12) (p east : Bool),
    (segTable j p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p east) := by
  decide +kernel

theorem headTable_head : ∀ (j : Fin 12) (p : Bool),
    (headTable j p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) := by
  decide +kernel

theorem head_first_mem (j : Fin 12) (p : Bool) :
    ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) ∈ gateTable j p :=
  List.mem_append_left _ (List.mem_of_mem_head? (Option.mem_def.mpr (headTable_head j p)))

theorem nextLUEntry_cell (j : Fin 12) (p : Bool) :
    (nextLUEntry j p).cell = ((-1 : ℤ), (18 : ℤ), (-6 : ℤ)) := rfl

/-- The chain seam: the next move of `TDN.(j+1)` is `TDN.(j+2)`'s launch tile
at the other parity. -/
theorem nextRow_launch : ∀ (j : Fin 11) (p : Bool),
    nextRow j.castSucc p = launchRow j.succ (!p) := by
  decide +kernel

/-! ## Facts on cells (decided over the parities, transported to every `j`) -/

theorem stationCells_extent : ∀ (p b : Bool),
    ∀ c ∈ stationCells p b, -1 ≤ c.1 ∧ c.1 ≤ 31 := by
  decide +kernel

theorem stationCells_lo_face : ∀ (p b : Bool),
    ∀ c ∈ stationCells p b, c.1 = -1 →
      (c.2.2 ≤ 2 ∧ c ≠ ((-1 : ℤ), (1 : ℤ), (0 : ℤ))) ∨ 13 ≤ c.2.1 := by
  decide +kernel

theorem stationCells_hi_face : ∀ (p b : Bool),
    ∀ c ∈ stationCells p b, c.1 = 31 →
      c = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ c.2.2 ∧ c.2.1 ≤ 9) := by
  decide +kernel

theorem stationCells_dst : ∀ (p b : Bool),
    ((2 : ℤ), (if b then 17 else 19 : ℤ), (-7 : ℤ)) ∈ stationCells p b := by
  decide +kernel

theorem stationCells_guide : ∀ (p b : Bool), ((31 : ℤ), (8 : ℤ), (6 : ℤ)) ∈ stationCells p b := by
  decide +kernel

theorem stationCells_nodup : ∀ (p b final : Bool),
    (stationCells p b ++ [if final then ((31 : ℤ), (2 : ℤ), (0 : ℤ)) else
      ((31 : ℤ), (1 : ℤ), (1 : ℤ))]).Nodup := by
  decide +kernel

theorem prefixCells_nodup : ∀ (p : Bool),
    (prefixCells p ++ [((31 : ℤ), (8 : ℤ), (4 : ℤ))]).Nodup := by
  decide +kernel

theorem segCells_nodup : ∀ (p east final : Bool),
    (segCells p east ++ [if final then ((-1 : ℤ), (8 : ℤ), (6 : ℤ)) else
      ((-1 : ℤ), (8 : ℤ), (4 : ℤ))]).Nodup := by
  decide +kernel

theorem headCells_nodup : ∀ (p : Bool),
    (headCells p ++ [((-1 : ℤ), (18 : ℤ), (-6 : ℤ))]).Nodup := by
  decide +kernel

theorem segCells_fork : ∀ (p east : Bool), ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) ∈ segCells p east := by
  decide +kernel

theorem headCells_last : ∀ (p : Bool),
    (headCells p).getLast? = some ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) := by
  decide +kernel

theorem headCells_gate : ∀ (p : Bool), ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) ∈ headCells p := by
  decide +kernel

theorem headCells_marker : ∀ (p : Bool), ((-1 : ℤ), (25 : ℤ), (-3 : ℤ)) ∈ headCells p := by
  decide +kernel

theorem segCells_x : ∀ (p east : Bool), ∀ c ∈ segCells p east, -1 ≤ c.1 ∧ c.1 ≤ 32 := by
  decide +kernel

theorem segCells_apart : ∀ (p east east' : Bool),
    ∀ c ∈ segCells p east, c.1 ≤ 0 → ∀ c' ∈ segCells p east', 31 ≤ c'.1 →
      ¬ (c.1 + 32 = c'.1 ∧ c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2) := by
  decide +kernel

theorem prefixCells_x : ∀ (p : Bool), ∀ c ∈ prefixCells p, 31 ≤ c.1 ∧ c.1 ≤ 32 := by
  decide +kernel

theorem headCells_x : ∀ (p : Bool), ∀ c ∈ headCells p, -3 ≤ c.1 ∧ c.1 ≤ 1 := by
  decide +kernel

theorem prefixCells_fork : ∀ (p : Bool), ((31 : ℤ), (8 : ℤ), (5 : ℤ)) ∈ prefixCells p := by
  decide +kernel

theorem segEastCells_retFirst : ∀ (p : Bool), ((31 : ℤ), (18 : ℤ), (-6 : ℤ)) ∈ segCells p true := by
  decide +kernel

theorem segWestCells_retMid : ∀ (p : Bool), ((31 : ℤ), (19 : ℤ), (-7 : ℤ)) ∈ segCells p false := by
  decide +kernel

/-! ## The table facts of `PassDriverTdnTables`, for every pass -/

theorem stationTable_cells_nodup (j : Fin 12) (p b final : Bool) :
    ((stationTable j p b ++ [exitTable j p final]).map Entry.cell).Nodup := by
  rw [List.map_append, stationTable, map_cell_mkE _ _ (stationRows_length j p b)]
  cases final
  exacts [stationCells_nodup p b false, stationCells_nodup p b true]

theorem stationTable_extent (j : Fin 12) (p b : Bool) :
    ∀ e ∈ stationTable j p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 :=
  fun _ he => stationCells_extent p b _ (mem_mkE he)

theorem stationTable_lo_face (j : Fin 12) (p b : Bool) :
    ∀ e ∈ stationTable j p b, e.cell.1 = -1 →
      (e.cell.2.2 ≤ 2 ∧ e.cell ≠ ((-1 : ℤ), (1 : ℤ), (0 : ℤ))) ∨ 13 ≤ e.cell.2.1 :=
  fun _ he => stationCells_lo_face p b _ (mem_mkE he)

theorem stationTable_hi_face (j : Fin 12) (p b : Bool) :
    ∀ e ∈ stationTable j p b, e.cell.1 = 31 →
      e.cell = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ e.cell.2.2 ∧ e.cell.2.1 ≤ 9) :=
  fun _ he => stationCells_hi_face p b _ (mem_mkE he)

theorem stationTable_dst (j : Fin 12) (p b : Bool) :
    ∃ e ∈ stationTable j p b, e.cell = ((2 : ℤ), (if b then 17 else 19 : ℤ), (-7 : ℤ)) :=
  exists_mkE (stationRows_length j p b) (stationCells_dst p b)

theorem station_guide (j : Fin 12) (p b : Bool) :
    ∃ e ∈ stationTable j p b, e.cell = ((31 : ℤ), (8 : ℤ), (6 : ℤ)) :=
  exists_mkE (stationRows_length j p b) (stationCells_guide p b)

theorem segTable_fork_mem (j : Fin 12) (p east : Bool) :
    ∃ e ∈ segTable j p east, e.cell = ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) :=
  exists_mkE (segRows_length j p east) (segCells_fork p east)

theorem head_gate_mem (j : Fin 12) (p : Bool) :
    ∃ e ∈ headTable j p, e.cell = ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) :=
  exists_mkE (headRows_length j p) (headCells_gate p)

theorem head_marker (j : Fin 12) (p : Bool) :
    ∃ e ∈ headTable j p, e.cell = ((-1 : ℤ), (25 : ℤ), (-3 : ℤ)) :=
  exists_mkE (headRows_length j p) (headCells_marker p)

theorem prefix_fork (j : Fin 12) (p : Bool) :
    ∃ e ∈ prefixTable j p, e.cell = ((31 : ℤ), (8 : ℤ), (5 : ℤ)) :=
  exists_mkE (prefixRows_length j p) (prefixCells_fork p)

theorem segEast_retFirst (j : Fin 12) (p : Bool) :
    ∃ e ∈ segTable j p true, e.cell = ((31 : ℤ), (18 : ℤ), (-6 : ℤ)) :=
  exists_mkE (segRows_length j p true) (segEastCells_retFirst p)

theorem segWest_retMid (j : Fin 12) (p : Bool) :
    ∃ e ∈ segTable j p false, e.cell = ((31 : ℤ), (19 : ℤ), (-7 : ℤ)) :=
  exists_mkE (segRows_length j p false) (segWestCells_retMid p)

theorem headTable_last (j : Fin 12) (p : Bool) :
    ((headTable j p).getLast?.map Entry.cell) = some ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) := by
  rw [← List.getLast?_map, headTable, map_cell_mkE _ _ (headRows_length j p)]
  exact headCells_last p

theorem prefix_cells_nodup (j : Fin 12) (p : Bool) :
    ((prefixTable j p ++ [prefixExit j p]).map Entry.cell).Nodup := by
  rw [List.map_append, prefixTable, map_cell_mkE _ _ (prefixRows_length j p)]
  exact prefixCells_nodup p

theorem seg_cells_nodup (j : Fin 12) (p east final : Bool) :
    ((segTable j p east ++ [segExit j p final]).map Entry.cell).Nodup := by
  rw [List.map_append, segTable, map_cell_mkE _ _ (segRows_length j p east)]
  cases final
  exacts [segCells_nodup p east false, segCells_nodup p east true]

theorem gate_cells_nodup (j : Fin 12) (p : Bool) :
    ((headTable j p ++ [nextLUEntry j p]).map Entry.cell).Nodup := by
  rw [List.map_append, headTable, map_cell_mkE _ _ (headRows_length j p)]
  exact headCells_nodup p

theorem segTable_x (j : Fin 12) (p east : Bool) :
    ∀ e ∈ segTable j p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 :=
  fun _ he => segCells_x p east _ (mem_mkE he)

theorem segTable_apart (j : Fin 12) (p east east' : Bool) :
    ∀ e ∈ segTable j p east, e.cell.1 ≤ 0 → ∀ e' ∈ segTable j p east', 31 ≤ e'.cell.1 →
      ¬ (e.cell.1 + 32 = e'.cell.1 ∧ e.cell.2.1 = e'.cell.2.1 ∧ e.cell.2.2 = e'.cell.2.2) :=
  fun _ he h1 _ he' h2 => segCells_apart p east east' _ (mem_mkE he) h1 _ (mem_mkE he') h2

theorem prefix_x (j : Fin 12) (p : Bool) :
    ∀ e ∈ prefixTable j p ++ [prefixExit j p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact prefixCells_x p _ (mem_mkE he)
  · rw [List.mem_singleton] at he; subst he; exact (show (31 : ℤ) ≤ 31 ∧ (31 : ℤ) ≤ 32 from ⟨le_refl _, by decide⟩)

theorem gate_x (j : Fin 12) (p : Bool) :
    ∀ e ∈ gateTable j p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact headCells_x p _ (mem_mkE he)
  · rw [List.mem_singleton] at he; subst he; exact (show (-3 : ℤ) ≤ -1 ∧ (-1 : ℤ) ≤ 1 by norm_num)

/-! ## Separation checks, on cells -/

/-- `disjB` sees only the cells. -/
def disjC (l : List Cell) (dx : ℤ) (l' : List Cell) : Bool :=
  let ks := l'.map fun c => nkey (shiftCell dx c)
  l.all fun c => !(ks.contains (nkey c))

theorem disjB_eq (l : List Entry) (dx : ℤ) (l' : List Entry) :
    disjB l dx l' = disjC (l.map Entry.cell) dx (l'.map Entry.cell) := by
  simp only [disjB, disjC, keys, List.all_map, List.map_map]
  rfl

theorem station_prefix_cells : ∀ (p b : Bool),
    disjC (stationCells p b) 0 (prefixCells p ++ [((31 : ℤ), (8 : ℤ), (4 : ℤ))]) = true := by
  decide +kernel

theorem seg_prefix_cells : ∀ (p east : Bool), disjC (segCells p east) 0 (prefixCells p) = true := by
  decide +kernel

theorem gate_station_cells : ∀ (p b : Bool),
    disjC (headCells p ++ [((-1 : ℤ), (18 : ℤ), (-6 : ℤ))]) 0 (stationCells p b) = true := by
  decide +kernel

theorem gate_seg_cells : ∀ (p east : Bool),
    disjC (headCells p ++ [((-1 : ℤ), (18 : ℤ), (-6 : ℤ))]) 0 (segCells p east) = true := by
  decide +kernel

theorem seg_station_cells : ∀ (p east b : Bool),
    disjC (segCells p east) (-32) (stationCells p b) = true ∧
      disjC (segCells p east) 0 (stationCells p b) = true ∧
      disjC (segCells p east) 32 (stationCells p b) = true := by
  decide +kernel

theorem station_prefix_check (j : Fin 12) (p b : Bool) :
    disjB (stationTable j p b) 0 (prefixTable j p ++ [prefixExit j p]) = true := by
  rw [disjB_eq, List.map_append, stationTable, prefixTable,
    map_cell_mkE _ _ (stationRows_length j p b), map_cell_mkE _ _ (prefixRows_length j p)]
  exact station_prefix_cells p b

theorem seg_prefix_check (j : Fin 12) (p east : Bool) :
    disjB (segTable j p east) 0 (prefixTable j p) = true := by
  rw [disjB_eq, segTable, prefixTable,
    map_cell_mkE _ _ (segRows_length j p east), map_cell_mkE _ _ (prefixRows_length j p)]
  exact seg_prefix_cells p east

theorem gate_station_check (j : Fin 12) (p b : Bool) :
    disjB (gateTable j p) 0 (stationTable j p b) = true := by
  rw [disjB_eq, gateTable, List.map_append, headTable, stationTable,
    map_cell_mkE _ _ (headRows_length j p), map_cell_mkE _ _ (stationRows_length j p b)]
  exact gate_station_cells p b

theorem gate_seg_check (j : Fin 12) (p east : Bool) :
    disjB (gateTable j p) 0 (segTable j p east) = true := by
  rw [disjB_eq, gateTable, List.map_append, headTable, segTable,
    map_cell_mkE _ _ (headRows_length j p), map_cell_mkE _ _ (segRows_length j p east)]
  exact gate_seg_cells p east

theorem seg_station_check (j : Fin 12) (p east b : Bool) :
    disjB (segTable j p east) (-32) (stationTable j p b) = true ∧
      disjB (segTable j p east) 0 (stationTable j p b) = true ∧
      disjB (segTable j p east) 32 (stationTable j p b) = true := by
  simp only [disjB_eq, segTable, stationTable,
    map_cell_mkE _ _ (segRows_length j p east), map_cell_mkE _ _ (stationRows_length j p b)]
  exact seg_station_cells p east b

/-! ## Route-check data -/

def stL (j : Fin 12) (p b final : Bool) : List Entry := stationTable j p b ++ [exitTable j p final]
def preL (j : Fin 12) (p : Bool) : List Entry := prefixTable j p ++ [prefixExit j p]
def segL (j : Fin 12) (p east final : Bool) : List Entry := segTable j p east ++ [segExit j p final]
def gateL (j : Fin 12) (p : Bool) : List Entry := headTable j p ++ [nextLUEntry j p]

end Tile.Section4.Round3.PassDriverTdnKTables
