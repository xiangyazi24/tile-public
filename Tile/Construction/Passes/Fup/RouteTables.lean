/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.Tables
public import Tile.Construction.Passes.Fup.Cells
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Init.Prelude

@[expose] public section


/-!
# FUP return-route tables for every state and parity (BOARD P11)

The keyed return of a FUP pass (`lift.keyed_route`) has DELAY's four-phase
shape: the prefix `first` (`continue_tail` + fork), one segment per station
(`lower_reset_path` + `west_chain` + `middle_fork`; the east one with
`first = True`, the others `first = False`), and the head `head_path`.  This
module places the generated pieces (`Tile.Construction.Passes.Fup.PieceGenerated`) in the
station frame of the pass's LAST station (the one at the lattice origin),
exactly as the the source analysis geometry (verified against the `fup_replay.py` trace)
reads them:

* prefix: from the reset head `(31,2,0)` to the fork `(31,8,5)`; parent
  `(31,1,0)` (the station fork), blocker `(31,8,6)`, exit `(31,8,4)`;
* segment: from `(31,8,4)` to its middle fork `(-1,8,5)`; parent `(31,8,5)`;
  nonfinal: blocker `(-1,8,6)`, exit `(-1,8,4)` (the next segment's first
  tile, one pitch west); final: blocker `(-1,8,4)`, exit `(-1,8,6)` (the head);
* head: from `(-1,8,6)` up to `(-1,18,7)`, the tile that exposes the next
  pass's launch label on `zp`, parent `(-1,8,5)`.

The prefix and segments are the generated pieces translated `+31` in `x`
(their own frames are anchored at `x = 0`), the head `-1` in `x`.

**The head's last tile.**  `lift.keyed_route` sets the `zp` face of the
head's last tile to the next pass's launch label (`fup_launch(j+1, nxt)`,
or FAN's launch after `FUP.9`).  The generator `gen_round5_fup_lean.py`
(`relabel_route`) does the same since 2026-09-28 (before, it left that face
as `head_path`'s own label, and the stock had 7,884 tiles over 7,902
labels; now 7,886 labels, matching the source analysis).  `headBody` is the head
without its last tile and `headLast` the last tile, used by
`PassDriverFupPass.fup_pass_forced_full`; the whole head with the handoff
to the next pass's launch is `Tile.Construction.Passes.Fup.Seam.fup_pass_handoff`, and
after `FUP.9` to FAN's launch tile (added to the stock by the generator,
`fanLaunchE`/`fanLaunchO`) `PassDriverFupFan.fup_fan_handoff`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables

/-- Translate a numeric entry by `dx` in `x`. -/
def shiftX (dx : ℤ) (e : Entry) : Entry := (e.1 + dx, e.2.1, e.2.2.1, e.2.2.2)

/-- The generated `segEast` piece, own frame. -/
def segEastRaw (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1ESegEast
  | 0, true => j1OSegEast
  | 1, false => j2ESegEast
  | 1, true => j2OSegEast
  | 2, false => j3ESegEast
  | 2, true => j3OSegEast
  | 3, false => j4ESegEast
  | 3, true => j4OSegEast
  | 4, false => j5ESegEast
  | 4, true => j5OSegEast
  | 5, false => j6ESegEast
  | 5, true => j6OSegEast
  | 6, false => j7ESegEast
  | 6, true => j7OSegEast
  | 7, false => j8ESegEast
  | 7, true => j8OSegEast
  | 8, false => j9ESegEast
  | 8, true => j9OSegEast
  | _, _ => []

/-- The generated `segWest` piece, own frame. -/
def segWestRaw (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1ESegWest
  | 0, true => j1OSegWest
  | 1, false => j2ESegWest
  | 1, true => j2OSegWest
  | 2, false => j3ESegWest
  | 2, true => j3OSegWest
  | 3, false => j4ESegWest
  | 3, true => j4OSegWest
  | 4, false => j5ESegWest
  | 4, true => j5OSegWest
  | 5, false => j6ESegWest
  | 5, true => j6OSegWest
  | 6, false => j7ESegWest
  | 6, true => j7OSegWest
  | 7, false => j8ESegWest
  | 7, true => j8OSegWest
  | 8, false => j9ESegWest
  | 8, true => j9OSegWest
  | _, _ => []

/-- The generated `head` piece, own frame. -/
def headRaw (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1EHead
  | 0, true => j1OHead
  | 1, false => j2EHead
  | 1, true => j2OHead
  | 2, false => j3EHead
  | 2, true => j3OHead
  | 3, false => j4EHead
  | 3, true => j4OHead
  | 4, false => j5EHead
  | 4, true => j5OHead
  | 5, false => j6EHead
  | 5, true => j6OHead
  | 6, false => j7EHead
  | 6, true => j7OHead
  | 7, false => j8EHead
  | 7, true => j8OHead
  | 8, false => j9EHead
  | 8, true => j9OHead
  | _, _ => []

/-- The return prefix in the last station's frame. -/
def prefixTable (j : Fin 9) (p : Bool) : List Entry := (firstTable j p).map (shiftX 31)

/-- The segment in its own station frame: `east = true` for the east segment. -/
def segTable (j : Fin 9) (p east : Bool) : List Entry :=
  (if east then segEastRaw j p else segWestRaw j p).map (shiftX 31)

/-- The head in the westmost station's frame. -/
def headTable (j : Fin 9) (p : Bool) : List Entry := (headRaw j p).map (shiftX (-1))

/-- The head without its last tile. -/
def headBody (j : Fin 9) (p : Bool) : List Entry := (headTable j p).dropLast

/-- The last head tile. -/
def headLast (j : Fin 9) (p : Bool) : Entry := (headTable j p).getLastD (0, 0, 0, 0)

/-- Stock row of a segment's first tile. -/
def segRow (j : Fin 9) (p east : Bool) : ℕ := ((segTable j p east).headD (0, 0, 0, 0)).row

/-- Stock row of the head's first tile. -/
def headRow (j : Fin 9) (p : Bool) : ℕ := ((headTable j p).headD (0, 0, 0, 0)).row

/-- The exit of the prefix: the east segment's first tile. -/
def prefixExit (j : Fin 9) (p : Bool) : Entry := (31, 8, 4, segRow j p true)

/-- The exit of a segment: nonfinal, the next (west) segment's first tile
one pitch west; final, the head's first tile. -/
def segExit (j : Fin 9) (p final : Bool) : Entry :=
  if final then (-1, 8, 6, headRow j p) else (-1, 8, 4, segRow j p false)

/-! ## Pass `j` is pass 1 with its stock rows shifted (`Tile.Construction.Passes.Fup.Tables`) -/

theorem segEastRaw_shift (j : Fin 9) (p : Bool) :
    segEastRaw j p = shiftEntries (876 * j.val) (segEastRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem segWestRaw_shift (j : Fin 9) (p : Bool) :
    segWestRaw j p = shiftEntries (876 * j.val) (segWestRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem headRaw_shift (j : Fin 9) (p : Bool) :
    headRaw j p = shiftEntries (876 * j.val) (headRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem shiftEntries_map_shiftX (n : ℕ) (dx : ℤ) (l : List Entry) :
    (shiftEntries n l).map (shiftX dx) = shiftEntries n (l.map (shiftX dx)) := by
  rw [shiftEntries_eq_map, shiftEntries_eq_map, List.map_map, List.map_map]
  rfl

theorem prefixTable_shift (j : Fin 9) (p : Bool) :
    prefixTable j p = shiftEntries (876 * j.val) (prefixTable 0 p) := by
  unfold prefixTable
  rw [firstTable_shift j p, shiftEntries_map_shiftX]

theorem segTable_shift (j : Fin 9) (p east : Bool) :
    segTable j p east = shiftEntries (876 * j.val) (segTable 0 p east) := by
  cases east
  · show (segWestRaw j p).map (shiftX 31) = shiftEntries _ ((segWestRaw 0 p).map (shiftX 31))
    rw [segWestRaw_shift j p, shiftEntries_map_shiftX]
  · show (segEastRaw j p).map (shiftX 31) = shiftEntries _ ((segEastRaw 0 p).map (shiftX 31))
    rw [segEastRaw_shift j p, shiftEntries_map_shiftX]

theorem headTable_shift (j : Fin 9) (p : Bool) :
    headTable j p = shiftEntries (876 * j.val) (headTable 0 p) := by
  unfold headTable
  rw [headRaw_shift j p, shiftEntries_map_shiftX]

theorem headD_row_shift (n : ℕ) : ∀ l : List Entry, l ≠ [] →
    ((shiftEntries n l).headD (0, 0, 0, 0)).row = (l.headD (0, 0, 0, 0)).row + n
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem ne_nil_of_isEmpty {l : List Entry} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

/-- Only the spine of the piece is read (no row). -/
private theorem segTable_ne_nil (p east : Bool) : segTable 0 p east ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> cases east <;> decide +kernel

private theorem headTable_zero_ne_nil (p : Bool) : headTable 0 p ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> decide +kernel

theorem segRow_shift (j : Fin 9) (p east : Bool) :
    segRow j p east = segRow 0 p east + 876 * j.val := by
  unfold segRow
  rw [segTable_shift j p east]
  exact headD_row_shift _ _ (segTable_ne_nil p east)

theorem headRow_shift (j : Fin 9) (p : Bool) :
    headRow j p = headRow 0 p + 876 * j.val := by
  unfold headRow
  rw [headTable_shift j p]
  exact headD_row_shift _ _ (headTable_zero_ne_nil p)

theorem prefixExit_cell (j : Fin 9) (p : Bool) : (prefixExit j p).cell = (prefixExit 0 p).cell :=
    (rfl)

/-- `l.dropLast ++ [l.getLastD d] = l` for a nonempty list, whatever the default. -/
theorem dropLast_append_getLastD {α : Type} :
    ∀ (l : List α) (d : α), l ≠ [] → l.dropLast ++ [l.getLastD d] = l
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: l, d, _ => by
    have ih := dropLast_append_getLastD (b :: l) d (List.cons_ne_nil _ _)
    show a :: ((b :: l).dropLast ++ [(b :: l).getLastD d]) = a :: b :: l
    rw [ih]

/-! ## Shape facts, proved on the `FUP.1` pieces and transported -/

/-- A list's head is its head cell with its own row. -/
theorem head?_of_cell {l : List Entry} {c : ℤ × ℤ × ℤ} (h : l.head?.map Entry.cell = some c) :
    l.head? = some (c.1, c.2.1, c.2.2, (l.headD (0, 0, 0, 0)).row) := by
  cases l with
  | nil => cases h
  | cons e l =>
    have h' : e.cell = c := Option.some.inj h
    subst h'
    rfl

private theorem prefixTable_head_one : ∀ p : Bool,
    (prefixTable 0 p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow 0 p) := by
  intro p
  unfold prefixTable
  rw [List.head?_map, firstTable_head 0 p]
  rfl

theorem prefixTable_head : ∀ (j : Fin 9) (p : Bool),
    (prefixTable j p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) := by
  intro j p
  rw [prefixTable_shift j p, head?_shiftEntries, prefixTable_head_one p, resetRow_shift j p]
  rfl

/-! ## The pass-0 cells are the cells of the route pieces

The pass-0 tables are the typed route pieces placed by `entOf dx` and moved back by `shiftX`
(`firstT`, `segT`, `headT`): their cells are the pieces' cells
(`Tile.Construction.Passes.Lift.Lift1RouteJ.cellR`), with no entry computed.  Cell facts of the
pass-0 tables are then facts of the pieces (`Tile.Construction.Passes.Fup.Cells`). -/

/-- Placing a typed move by `entOf dx` and shifting back by `-dx` keeps its cell. -/
theorem cell_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (m) :
    Entry.cell (shiftX sx (Tile.Construction.Passes.Fup.TypedTables.entOf dx g m)) =
      Tile.Construction.Passes.Lift.Lift1J.P3 m.1 := by
  simp only [Tile.Construction.Passes.Fup.TypedTables.entOf, shiftX, Entry.cell,
    Tile.Construction.Passes.Lift.Lift1J.P3]
  congr 1
  omega

/-- The cells of a list of placed and shifted-back typed moves. -/
theorem cells_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (L : List _) :
    ((L.map (Tile.Construction.Passes.Fup.TypedTables.entOf dx g)).map (shiftX sx)).map
      Entry.cell = L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  exact List.map_congr_left fun m _ => cell_entOf dx sx hs g m

/-- **The pass-0 prefix cells are the reset tail's cells.** -/
theorem prefixTable_cells0 (p : Bool) :
    (prefixTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf (-31) 31 (by decide) _ _
  · exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 segment cells are the segment piece's cells.** -/
theorem segTable_cells0 (p east : Bool) :
    (segTable 0 p east).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR east ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p <;> cases east
  all_goals exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 head cells are the head piece's cells.** -/
theorem headTable_cells0 (p : Bool) :
    (headTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf 1 (-1) (by decide) _ _
  · exact cells_entOf 1 (-1) (by decide) _ _

/-- A pass-0 cell bound read off a piece slab. -/
theorem slab_of_cells {T : List Entry} {L : List Tile.Construction.Passes.Lift.Lift1J.Pt}
    {x0 x1 y0 y1 z0 z1 : ℤ}
    (hT : T.map Entry.cell = L) (hL : ∀ q ∈ L, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 q) :
    ∀ e ∈ T, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 e.cell := by
  intro e he
  exact hL _ (hT ▸ List.mem_map.mpr ⟨e, he, rfl⟩)

/-- A cell of the piece is the cell of a pass-0 entry. -/
theorem exists_of_cells {T : List Entry} {L : List Tile.Construction.Passes.Lift.Lift1J.Pt}
    (hT : T.map Entry.cell = L)
    {c : Tile.Construction.Passes.Lift.Lift1J.Pt} (hc : c ∈ L) : ∃ e ∈ T, e.cell = c := by
  rw [← hT] at hc
  exact List.mem_map.mp hc

/-- The last pass-0 cell is the piece's last cell. -/
theorem getLast?_cell_of_cells {T : List Entry} {L : List Tile.Construction.Passes.Lift.Lift1J.Pt}
    (hT : T.map Entry.cell = L) : T.getLast?.map Entry.cell = L.getLast? := by
  rw [← hT, List.getLast?_map]

private theorem prefixTable_last_one : ∀ p : Bool,
    ((prefixTable 0 p).getLast?.map Entry.cell) = some ((31 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro p
  rw [getLast?_cell_of_cells (prefixTable_cells0 p)]
  exact Tile.Construction.Passes.Fup.Cells.TR_last

theorem prefixTable_last : ∀ (j : Fin 9) (p : Bool),
    ((prefixTable j p).getLast?.map Entry.cell) = some ((31 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro j p
  rw [prefixTable_shift j p, getLast?_cell_shiftEntries]
  exact prefixTable_last_one p

private theorem segTable_head_cell_one : ∀ (p east : Bool),
    (segTable 0 p east).head?.map Entry.cell = some ((31 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  decide +kernel

private theorem segTable_head_one (p east : Bool) :
    (segTable 0 p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p east) :=
  head?_of_cell (segTable_head_cell_one p east)

theorem segTable_head : ∀ (j : Fin 9) (p east : Bool),
    (segTable j p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p east) := by
  intro j p east
  rw [segTable_shift j p east, head?_shiftEntries, segTable_head_one p east, segRow_shift j p east]
  rfl

private theorem segTable_fork_one : ∀ (p east : Bool),
    ((segTable 0 p east).getLast?.map Entry.cell) = some ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro p east
  rw [getLast?_cell_of_cells (segTable_cells0 p east)]
  exact Tile.Construction.Passes.Fup.Cells.seg_last east

theorem segTable_fork : ∀ (j : Fin 9) (p east : Bool),
    ((segTable j p east).getLast?.map Entry.cell) = some ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro j p east
  rw [segTable_shift j p east, getLast?_cell_shiftEntries]
  exact segTable_fork_one p east

private theorem headTable_head_cell_one : ∀ p : Bool,
    (headTable 0 p).head?.map Entry.cell = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  decide +kernel

private theorem headTable_head_one (p : Bool) :
    (headTable 0 p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p) :=
  head?_of_cell (headTable_head_cell_one p)

theorem headTable_head : ∀ (j : Fin 9) (p : Bool),
    (headTable j p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) := by
  intro j p
  rw [headTable_shift j p, head?_shiftEntries, headTable_head_one p, headRow_shift j p]
  rfl

theorem headTable_ne_nil (j : Fin 9) (p : Bool) : headTable j p ≠ [] := by
  intro h
  have hh := headTable_head j p
  rw [h] at hh
  cases hh

private theorem headLast_cell_one : ∀ p : Bool,
    ((headTable 0 p).getLast?.map Entry.cell) = some ((-1 : ℤ), (18 : ℤ), (7 : ℤ)) := by
  intro p
  rw [getLast?_cell_of_cells (headTable_cells0 p)]
  exact Tile.Construction.Passes.Fup.Cells.HR_last

theorem headLast_cell : ∀ (j : Fin 9) (p : Bool),
    (headLast j p).cell = ((-1 : ℤ), (18 : ℤ), (7 : ℤ)) := by
  intro j p
  have h := headLast_cell_one p
  rw [← getLast?_cell_shiftEntries (876 * j.val), ← headTable_shift j p,
    List.getLast?_eq_some_getLast (headTable_ne_nil j p)] at h
  unfold headLast
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (headTable_ne_nil j p)]
  exact Option.some.inj h

theorem headBody_append : ∀ (j : Fin 9) (p : Bool),
    headBody j p ++ [headLast j p] = headTable j p := by
  intro j p
  exact dropLast_append_getLastD _ _ (headTable_ne_nil j p)

private theorem segTable_x_one : ∀ (p east : Bool),
    ∀ e ∈ segTable 0 p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro p east e he
  have h := slab_of_cells (segTable_cells0 p east) (Tile.Construction.Passes.Fup.Cells.seg_slab
      east) e he
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

/-- Segment cells: `-1 ≤ x ≤ 32`. -/
theorem segTable_x : ∀ (j : Fin 9) (p east : Bool),
    ∀ e ∈ segTable j p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro j p east
  rw [segTable_shift j p east]
  exact forall_shiftEntries (P := fun c => -1 ≤ c.1 ∧ c.1 ≤ 32) (segTable_x_one p east)

end Tile.Construction.Passes.Fup.RouteTables
