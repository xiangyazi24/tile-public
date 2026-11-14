/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupTables
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Prelude

@[expose] public section


/-!
# FUP return-route tables for every state and parity (BOARD P11)

The keyed return of a FUP pass (`lift.keyed_route`) has DELAY's four-phase
shape: the prefix `first` (`continue_tail` + fork), one segment per station
(`lower_reset_path` + `west_chain` + `middle_fork`; the east one with
`first = True`, the others `first = False`), and the head `head_path`.  This
module places the generated pieces (`PassDriverFUPPieceGenerated`) in the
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
to the next pass's launch is `PassDriverFupSeam.fup_pass_handoff`, and
after `FUP.9` to FAN's launch tile (added to the stock by the generator,
`fanLaunchE`/`fanLaunchO`) `PassDriverFupFan.fup_fan_handoff`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupRouteTables

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables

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

/-! ## Pass `j` is pass 1 with its stock rows shifted (`PassDriverFupTables`) -/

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

theorem segRow_shift (j : Fin 9) (p east : Bool) :
    segRow j p east = segRow 0 p east + 876 * j.val := by
  obtain ⟨j, hj⟩ := j
  cases p <;> cases east <;>
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem headRow_shift (j : Fin 9) (p : Bool) :
    headRow j p = headRow 0 p + 876 * j.val := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem prefixExit_cell (j : Fin 9) (p : Bool) : (prefixExit j p).cell = (prefixExit 0 p).cell := (rfl)

theorem segExit_cell (j : Fin 9) (p final : Bool) :
    (segExit j p final).cell = (segExit 0 p final).cell := by
  cases final <;> rfl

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

private theorem prefixTable_head_one : ∀ p : Bool,
    (prefixTable 0 p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow 0 p) := by
  decide +kernel

theorem prefixTable_head : ∀ (j : Fin 9) (p : Bool),
    (prefixTable j p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) := by
  intro j p
  rw [prefixTable_shift j p, head?_shiftEntries, prefixTable_head_one p, resetRow_shift j p]
  rfl

private theorem prefixTable_last_one : ∀ p : Bool,
    ((prefixTable 0 p).getLast?.map Entry.cell) = some ((31 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  decide +kernel

theorem prefixTable_last : ∀ (j : Fin 9) (p : Bool),
    ((prefixTable j p).getLast?.map Entry.cell) = some ((31 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro j p
  rw [prefixTable_shift j p, getLast?_cell_shiftEntries]
  exact prefixTable_last_one p

private theorem segTable_head_one : ∀ (p east : Bool),
    (segTable 0 p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p east) := by
  decide +kernel

theorem segTable_head : ∀ (j : Fin 9) (p east : Bool),
    (segTable j p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p east) := by
  intro j p east
  rw [segTable_shift j p east, head?_shiftEntries, segTable_head_one p east, segRow_shift j p east]
  rfl

private theorem segTable_fork_one : ∀ (p east : Bool),
    ((segTable 0 p east).getLast?.map Entry.cell) = some ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  decide +kernel

theorem segTable_fork : ∀ (j : Fin 9) (p east : Bool),
    ((segTable j p east).getLast?.map Entry.cell) = some ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro j p east
  rw [segTable_shift j p east, getLast?_cell_shiftEntries]
  exact segTable_fork_one p east

private theorem segTable_fork_mem_one : ∀ (p east : Bool),
    ∃ e ∈ segTable 0 p east, e.cell = ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  decide +kernel

/-- Every segment carries its middle fork `(-1,8,5)`. -/
theorem segTable_fork_mem : ∀ (j : Fin 9) (p east : Bool),
    ∃ e ∈ segTable j p east, e.cell = ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  intro j p east
  rw [segTable_shift j p east]
  exact exists_shiftEntries (P := fun c => c = ((-1 : ℤ), (8 : ℤ), (5 : ℤ)))
    (segTable_fork_mem_one p east)

private theorem headTable_head_one : ∀ p : Bool,
    (headTable 0 p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p) := by
  decide +kernel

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
  decide +kernel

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

private theorem prefix_cells_nodup_one : ∀ p : Bool,
    ((prefixTable 0 p ++ [prefixExit 0 p]).map Entry.cell).Nodup := by
  decide +kernel

theorem prefix_cells_nodup : ∀ (j : Fin 9) (p : Bool),
    ((prefixTable j p ++ [prefixExit j p]).map Entry.cell).Nodup := by
  intro j p
  have h := prefix_cells_nodup_one p
  rw [List.map_append, List.map_singleton] at h ⊢
  rw [prefixTable_shift j p, cells_shiftEntries, prefixExit_cell j p]
  exact h

private theorem seg_cells_nodup_one : ∀ (p east final : Bool),
    ((segTable 0 p east ++ [segExit 0 p final]).map Entry.cell).Nodup := by
  decide +kernel

theorem seg_cells_nodup : ∀ (j : Fin 9) (p east final : Bool),
    ((segTable j p east ++ [segExit j p final]).map Entry.cell).Nodup := by
  intro j p east final
  have h := seg_cells_nodup_one p east final
  rw [List.map_append, List.map_singleton] at h ⊢
  rw [segTable_shift j p east, cells_shiftEntries, segExit_cell j p final]
  exact h

private theorem head_cells_nodup_one : ∀ p : Bool,
    ((headTable 0 p).map Entry.cell).Nodup := by
  decide +kernel

theorem head_cells_nodup : ∀ (j : Fin 9) (p : Bool),
    ((headTable j p).map Entry.cell).Nodup := by
  intro j p
  rw [headTable_shift j p, cells_shiftEntries]
  exact head_cells_nodup_one p

private theorem segTable_x_one : ∀ (p east : Bool),
    ∀ e ∈ segTable 0 p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  decide +kernel

/-- Segment cells: `-1 ≤ x ≤ 32`. -/
theorem segTable_x : ∀ (j : Fin 9) (p east : Bool),
    ∀ e ∈ segTable j p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro j p east
  rw [segTable_shift j p east]
  exact forall_shiftEntries (P := fun c => -1 ≤ c.1 ∧ c.1 ≤ 32) (segTable_x_one p east)

private theorem segTable_apart_one : ∀ (p east east' : Bool),
    ∀ e ∈ segTable 0 p east, e.cell.1 ≤ 0 → ∀ e' ∈ segTable 0 p east', 31 ≤ e'.cell.1 →
      ¬ (e.cell.1 + 32 = e'.cell.1 ∧ e.cell.2.1 = e'.cell.2.1 ∧ e.cell.2.2 = e'.cell.2.2) := by
  decide +kernel

/-- Two segments one pitch (`+32`) apart share no cell. -/
theorem segTable_apart : ∀ (j : Fin 9) (p east east' : Bool),
    ∀ e ∈ segTable j p east, e.cell.1 ≤ 0 → ∀ e' ∈ segTable j p east', 31 ≤ e'.cell.1 →
      ¬ (e.cell.1 + 32 = e'.cell.1 ∧ e.cell.2.1 = e'.cell.2.1 ∧ e.cell.2.2 = e'.cell.2.2) := by
  intro j p east east' e he
  rw [segTable_shift j p east] at he
  obtain ⟨e₀, he₀, rfl⟩ := mem_shiftEntries he
  intro hx e' he'
  rw [segTable_shift j p east'] at he'
  obtain ⟨e₁, he₁, rfl⟩ := mem_shiftEntries he'
  exact segTable_apart_one p east east' e₀ he₀ hx e₁ he₁

end Tile.Section4.Round3.PassDriverFupRouteTables
