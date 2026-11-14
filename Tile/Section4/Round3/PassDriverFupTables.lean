/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFup
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Prelude

@[expose] public section


/-!
# FUP station tables for every state and parity (BOARD P11)

`PassDriverFup` built the station driver for `FUP.1` at parity `e` only.  This
module indexes the generated station templates of all nine FUP states and
both generation parities (`PassDriverFUPPieceGenerated`,
`j{j}{E,O}StationB{0,1}`, `j{j}{E,O}First`) by `j : Fin 9` (state `FUP.(j+1)`)
and `p : Bool` (`false` = parity `e`, `true` = parity `o`), and checks the
per-entry facts the pass driver needs, uniformly over all 36 station
templates.

Geometry (the source analysis, verified against the instrumented `fup_replay.py` trace,
ROUND5-FUP-the source analysis-GEOMETRY-REPLAY; the frame offsets are `j`- and
parity-independent): launch `(-1,1,1)`, its parent `(-1,1,0)`, read guard
`readGuardCell b`, fork `(31,1,0)`, nonfinal exit `(31,1,1)` guarded by
`(31,2,0)`, final exit `(31,2,0)` (the head of the pass's own return piece
`first`, translated `+31` in `x`) guarded by `(31,1,1)`.  Only the stock rows
differ between states and parities; they are the literal tables
`launchRow`/`forkRow`/`resetRow` below, each tied to the generated templates
by a kernel check (`stationTable_head`, `stationTable_fork_mem`,
`firstTable_head`).

The parity-`o` station differs from parity `e`: its guide runs up the lo face
`x = -1` (cells `(-1,y,2)` for `-1 ≤ y ≤ 13`, then `(-1,13,z)` and
`(-1,y,9)` up to `y = 19`).  The face predicates are therefore
`Lo = (z ≤ 2 ∧ q ≠ (-1,1,0)) ∨ 13 ≤ y` and `Hi = q = (31,1,0) ∨ (6 ≤ z ∧ y ≤ 9)`
(`stationTable_lo_face`, `stationTable_hi_face`), disjoint after the shift
`-32` in `x`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup

/-- The zero-origin station template of state `FUP.(j+1)`, parity `p`
(`false` = `e`), reading bit `b`. -/
def stationTable (j : Fin 9) (p b : Bool) : List Entry :=
  match j.val, p, b with
  | 0, false, false => j1EStationB0
  | 0, false, true => j1EStationB1
  | 0, true, false => j1OStationB0
  | 0, true, true => j1OStationB1
  | 1, false, false => j2EStationB0
  | 1, false, true => j2EStationB1
  | 1, true, false => j2OStationB0
  | 1, true, true => j2OStationB1
  | 2, false, false => j3EStationB0
  | 2, false, true => j3EStationB1
  | 2, true, false => j3OStationB0
  | 2, true, true => j3OStationB1
  | 3, false, false => j4EStationB0
  | 3, false, true => j4EStationB1
  | 3, true, false => j4OStationB0
  | 3, true, true => j4OStationB1
  | 4, false, false => j5EStationB0
  | 4, false, true => j5EStationB1
  | 4, true, false => j5OStationB0
  | 4, true, true => j5OStationB1
  | 5, false, false => j6EStationB0
  | 5, false, true => j6EStationB1
  | 5, true, false => j6OStationB0
  | 5, true, true => j6OStationB1
  | 6, false, false => j7EStationB0
  | 6, false, true => j7EStationB1
  | 6, true, false => j7OStationB0
  | 6, true, true => j7OStationB1
  | 7, false, false => j8EStationB0
  | 7, false, true => j8EStationB1
  | 7, true, false => j8OStationB0
  | 7, true, true => j8OStationB1
  | 8, false, false => j9EStationB0
  | 8, false, true => j9EStationB1
  | 8, true, false => j9OStationB0
  | 8, true, true => j9OStationB1
  | _, _, _ => []

/-- The generated return piece `first` (`continue_tail` + fork) of state
`FUP.(j+1)`, parity `p`, in its own frame (anchored at the first return tile). -/
def firstTable (j : Fin 9) (p : Bool) : List Entry :=
  match j.val, p with
  | 0, false => j1EFirst
  | 0, true => j1OFirst
  | 1, false => j2EFirst
  | 1, true => j2OFirst
  | 2, false => j3EFirst
  | 2, true => j3OFirst
  | 3, false => j4EFirst
  | 3, true => j4OFirst
  | 4, false => j5EFirst
  | 4, true => j5OFirst
  | 5, false => j6EFirst
  | 5, true => j6OFirst
  | 6, false => j7EFirst
  | 6, true => j7OFirst
  | 7, false => j8EFirst
  | 7, true => j8OFirst
  | 8, false => j9EFirst
  | 8, true => j9OFirst
  | _, _ => []

/-- Stock row of the launch tile `(-1,1,1)` (the same for both bits). -/
def launchRow (j : Fin 9) (p : Bool) : ℕ :=
  match j.val, p with
  | 0, false => 0
  | 0, true => 433
  | 1, false => 876
  | 1, true => 1309
  | 2, false => 1752
  | 2, true => 2185
  | 3, false => 2628
  | 3, true => 3061
  | 4, false => 3504
  | 4, true => 3937
  | 5, false => 4380
  | 5, true => 4813
  | 6, false => 5256
  | 6, true => 5689
  | 7, false => 6132
  | 7, true => 6565
  | 8, false => 7008
  | 8, true => 7441
  | _, _ => 0

/-- Stock row of the decision fork `(31,1,0)` (the same for both bits). -/
def forkRow (j : Fin 9) (p : Bool) : ℕ :=
  match j.val, p with
  | 0, false => 141
  | 0, true => 578
  | 1, false => 1017
  | 1, true => 1454
  | 2, false => 1893
  | 2, true => 2330
  | 3, false => 2769
  | 3, true => 3206
  | 4, false => 3645
  | 4, true => 4082
  | 5, false => 4521
  | 5, true => 4958
  | 6, false => 5397
  | 6, true => 5834
  | 7, false => 6273
  | 7, true => 6710
  | 8, false => 7149
  | 8, true => 7586
  | _, _ => 0

/-- Stock row of the first tile of the pass's own return route. -/
def resetRow (j : Fin 9) (p : Bool) : ℕ :=
  match j.val, p with
  | 0, false => 208
  | 0, true => 651
  | 1, false => 1084
  | 1, true => 1527
  | 2, false => 1960
  | 2, true => 2403
  | 3, false => 2836
  | 3, true => 3279
  | 4, false => 3712
  | 4, true => 4155
  | 5, false => 4588
  | 5, true => 5031
  | 6, false => 5464
  | 6, true => 5907
  | 7, false => 6340
  | 7, true => 6783
  | 8, false => 7216
  | 8, true => 7659
  | _, _ => 0

/-- The exit move (checked, not placed): nonfinal = the next station's launch,
final = the first tile of the return route. -/
def exitTable (j : Fin 9) (p final : Bool) : Entry :=
  if final then (31, 2, 0, resetRow j p) else (31, 1, 1, launchRow j p)

/-! ## Pass `j` is pass 1 with its stock rows shifted

The generator emits the tables of `FUP.(j+1)` as `shiftEntries (876 * j)` of the
`FUP.1` table (`gen_round5_fup_lean.py` checks this on the generated pieces): the
passes are added to the stock one after another, `876` rows each, and the cells do
not depend on the pass.  So every per-entry fact about cells is proved once for
`FUP.1` and transported; the row facts shift by `876 * j`. -/

theorem shiftEntries_zero : ∀ l : List Entry, shiftEntries 0 l = l
  | [] => rfl
  | e :: l => congrArg (e :: ·) (shiftEntries_zero l)

@[simp] theorem shiftEntry_cell (n : ℕ) (e : Entry) : (shiftEntry n e).cell = e.cell := (rfl)

@[simp] theorem shiftEntry_row (n : ℕ) (e : Entry) : (shiftEntry n e).row = e.row + n := (rfl)

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem cells_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).map Entry.cell = l.map Entry.cell := by
  rw [shiftEntries_eq_map, List.map_map]
  rfl

theorem head?_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).head? = l.head?.map (shiftEntry n) := by
  rw [shiftEntries_eq_map, List.head?_map]

theorem getLast?_cell_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).getLast?.map Entry.cell = l.getLast?.map Entry.cell := by
  rw [shiftEntries_eq_map, List.getLast?_map, Option.map_map]
  rfl

theorem mem_shiftEntries {n : ℕ} {l : List Entry} {e : Entry} (h : e ∈ shiftEntries n l) :
    ∃ e' ∈ l, shiftEntry n e' = e := by
  rw [shiftEntries_eq_map] at h
  exact List.mem_map.mp h

theorem mem_shiftEntries_of_mem (n : ℕ) {l : List Entry} {e : Entry} (h : e ∈ l) :
    shiftEntry n e ∈ shiftEntries n l := by
  rw [shiftEntries_eq_map]
  exact List.mem_map_of_mem h

/-- A cell fact of every entry transports along the row shift. -/
theorem forall_shiftEntries {n : ℕ} {l : List Entry} {P : Cell → Prop}
    (h : ∀ e ∈ l, P e.cell) : ∀ e ∈ shiftEntries n l, P e.cell := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_shiftEntries he
  exact h e' he'

/-- A cell witness transports along the row shift. -/
theorem exists_shiftEntries {n : ℕ} {l : List Entry} {P : Cell → Prop}
    (h : ∃ e ∈ l, P e.cell) : ∃ e ∈ shiftEntries n l, P e.cell := by
  obtain ⟨e, he, hp⟩ := h
  exact ⟨shiftEntry n e, mem_shiftEntries_of_mem n he, hp⟩

theorem stationTable_shift (j : Fin 9) (p b : Bool) :
    stationTable j p b = shiftEntries (876 * j.val) (stationTable 0 p b) := by
  obtain ⟨j, hj⟩ := j
  cases p <;> cases b <;>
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

theorem firstTable_shift (j : Fin 9) (p : Bool) :
    firstTable j p = shiftEntries (876 * j.val) (firstTable 0 p) := by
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

theorem launchRow_shift (j : Fin 9) (p : Bool) : launchRow j p = launchRow 0 p + 876 * j.val := by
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

theorem forkRow_shift (j : Fin 9) (p : Bool) : forkRow j p = forkRow 0 p + 876 * j.val := by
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

theorem resetRow_shift (j : Fin 9) (p : Bool) : resetRow j p = resetRow 0 p + 876 * j.val := by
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

theorem exitTable_cell (j : Fin 9) (p final : Bool) :
    (exitTable j p final).cell = (exitTable 0 p final).cell := by
  cases final <;> rfl

/-! ## Per-entry facts, proved on the four `FUP.1` station templates -/

private theorem stationTable_head_one : ∀ p b : Bool,
    (stationTable 0 p b).head? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ), launchRow 0 p) := by
  decide +kernel

theorem stationTable_head : ∀ (j : Fin 9) (p b : Bool),
    (stationTable j p b).head? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ), launchRow j p) := by
  intro j p b
  rw [stationTable_shift j p b, head?_shiftEntries, stationTable_head_one p b, launchRow_shift j p]
  rfl

private theorem stationTable_fork_mem_one : ∀ p b : Bool,
    ((31 : ℤ), (1 : ℤ), (0 : ℤ), forkRow 0 p) ∈ stationTable 0 p b := by
  decide +kernel

theorem stationTable_fork_mem : ∀ (j : Fin 9) (p b : Bool),
    ((31 : ℤ), (1 : ℤ), (0 : ℤ), forkRow j p) ∈ stationTable j p b := by
  intro j p b
  rw [stationTable_shift j p b, forkRow_shift j p]
  exact mem_shiftEntries_of_mem (876 * j.val) (stationTable_fork_mem_one p b)

private theorem firstTable_head_one : ∀ p : Bool,
    (firstTable 0 p).head? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ), resetRow 0 p) := by
  decide +kernel

/-- The final exit's row is the head of the generated return piece `first`,
whose own frame is anchored at `(0,2,0)`: `(0,2,0) + (31,0,0) = (31,2,0)`. -/
theorem firstTable_head : ∀ (j : Fin 9) (p : Bool),
    (firstTable j p).head? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) := by
  intro j p
  rw [firstTable_shift j p, head?_shiftEntries, firstTable_head_one p, resetRow_shift j p]
  rfl

private theorem stationTable_cells_nodup_one : ∀ (p b final : Bool),
    ((stationTable 0 p b ++ [exitTable 0 p final]).map Entry.cell).Nodup := by
  decide +kernel

theorem stationTable_cells_nodup : ∀ (j : Fin 9) (p b final : Bool),
    ((stationTable j p b ++ [exitTable j p final]).map Entry.cell).Nodup := by
  intro j p b final
  have h := stationTable_cells_nodup_one p b final
  rw [List.map_append, List.map_singleton] at h ⊢
  rw [stationTable_shift j p b, cells_shiftEntries, exitTable_cell j p final]
  exact h

private theorem stationTable_extent_one : ∀ (p b : Bool),
    ∀ e ∈ stationTable 0 p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  decide +kernel

theorem stationTable_extent : ∀ (j : Fin 9) (p b : Bool),
    ∀ e ∈ stationTable j p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  intro j p b
  rw [stationTable_shift j p b]
  exact forall_shiftEntries (P := fun c => -1 ≤ c.1 ∧ c.1 ≤ 31) (stationTable_extent_one p b)

private theorem stationTable_lo_face_one : ∀ (p b : Bool),
    ∀ e ∈ stationTable 0 p b, e.cell.1 = -1 →
      (e.cell.2.2 ≤ 2 ∧ e.cell ≠ ((-1 : ℤ), (1 : ℤ), (0 : ℤ))) ∨ 13 ≤ e.cell.2.1 := by
  decide +kernel

theorem stationTable_lo_face : ∀ (j : Fin 9) (p b : Bool),
    ∀ e ∈ stationTable j p b, e.cell.1 = -1 →
      (e.cell.2.2 ≤ 2 ∧ e.cell ≠ ((-1 : ℤ), (1 : ℤ), (0 : ℤ))) ∨ 13 ≤ e.cell.2.1 := by
  intro j p b
  rw [stationTable_shift j p b]
  exact forall_shiftEntries
    (P := fun c => c.1 = -1 → (c.2.2 ≤ 2 ∧ c ≠ ((-1 : ℤ), (1 : ℤ), (0 : ℤ))) ∨ 13 ≤ c.2.1)
    (stationTable_lo_face_one p b)

private theorem stationTable_hi_face_one : ∀ (p b : Bool),
    ∀ e ∈ stationTable 0 p b, e.cell.1 = 31 →
      e.cell = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ e.cell.2.2 ∧ e.cell.2.1 ≤ 9) := by
  decide +kernel

theorem stationTable_hi_face : ∀ (j : Fin 9) (p b : Bool),
    ∀ e ∈ stationTable j p b, e.cell.1 = 31 →
      e.cell = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ e.cell.2.2 ∧ e.cell.2.1 ≤ 9) := by
  intro j p b
  rw [stationTable_shift j p b]
  exact forall_shiftEntries
    (P := fun c => c.1 = 31 → c = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ c.2.2 ∧ c.2.1 ≤ 9))
    (stationTable_hi_face_one p b)

end Tile.Section4.Round3.PassDriverFupTables
