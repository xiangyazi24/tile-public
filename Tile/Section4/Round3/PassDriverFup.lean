/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriver
public import Tile.Section4.Round3.PassDriverFUPStock
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Mathlib.Data.Finset.Insert
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.List.Basic
import all Init.Prelude

@[expose] public section


/-!
# One FUP station row as a pass driver (BOARD P11)

R5 (`.tilecc/rebuild/R5/FUP-PHYSICAL.md`, `design-round5/fup/fup_stock.py`): the
FUP physical stage is nine serial R1 passes `FUP.1 .. FUP.9` between the BF
PACE-final `OUT` handoff and FAN.  `FUP = lift.copy_driver("FUP", ...)` is a
single nine-state *identity* driver table (`delta[(s,b)] = (b,s)`, the source analysis):
within one pass the driver state never changes, so one FUP pass, for a fixed
station index `j` and generation parity `p`, is a `PassDriver.Driver 3 Label`
with a trivial one-element `State`.

Geometry (the source analysis, verified against an instrumented `fup_replay.py` trace,
`LW-STATUS-fup.md` 2026-09-28): in the station's own zero-origin frame,
* the launch is `(-1, 1, 1)`, its parent (positive) blocker `(-1, 1, 0)`;
* the read guard of bit `b` (occupied from an earlier pass, the *other*
  bit's read cell) is `readGuard b = if b then (2,0,0) else (2,2,0)`
  (`DelayGenerated.Templates.readGuard`, the same convention DELAY uses);
* the decision fork is `(31, 1, 0)`;
* a nonfinal station's exit is `(31, 1, 1)` (the next station's launch,
  one pitch down), guarded by the carried cell `(31, 2, 0)`;
* a final station's exit is `(31, 2, 0)` (the first tile of the pass's own
  return route, the "reset tail"), guarded by the carried cell `(31, 1, 1)`.

This module builds the driver for `FUP.1`, parity `e`, directly from the
generated station templates `j1EStationB0`/`j1EStationB1`
(`PassDriverFUPPieceGenerated`) and the stock's own `rawRouteCheck`
(`PassDriverFUPStock`, itself derived from that generated file's `tileRows`
by `gen_round5_fup_stock_buckets.py`, not by re-running `fup_stock.py`).  The
final exit's tile is stock row `208`: the head of the generated route piece
`j1EFirst` (its own frame anchored at the first tile of the return route)
translated `+31` in `x` into the station frame — `(0,2,0) + (31,0,0) =
(31,2,0)`, confirmed against `j1EFirst`'s own last entry `(0,8,5)` matching
the source analysis's verified reset-fork endpoint `(31,8,5)`.

Since FUP has no key branching (unlike DELAY's `contOK`/`finalOK`), every
`(state, bit)` pair is `live`: any station may end a row, so `exit _ _ true`
does not depend on the bit read either.

* `fupDriver1E`: the `PassDriver.Driver 3 Label` for `FUP.1`, parity `e`.
* the per-entry station facts and its separation `Extent`; the route
  obligations of every state and parity are in `PassDriverFupAll`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFup

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverFUPPieceGenerated

/-! ## The driver -/

/-- The read guard cell of bit `b`: the cell of the *other* bit's read tile,
occupied by an earlier pass. -/
def readGuardCell (b : Bool) : Cell := if b then (2, 0, 0) else (2, 2, 0)

/-- The exit guard cell: occupied at a nonfinal station on the reset cell, at
the final station on the next-LU cell. -/
def exitGuardCell (final : Bool) : Cell := if final then (31, 1, 1) else (31, 2, 0)

def readGuard (b : Bool) : Position 3 := cellPos (readGuardCell b)
def exitGuard (final : Bool) : Position 3 := cellPos (exitGuardCell final)

/-- The zero-origin station template entries reading bit `b`
(`FUP.1`, parity `e`). -/
def stationEntries (b : Bool) : List Entry := if b then j1EStationB1 else j1EStationB0

/-- The move checked but not placed after a station: for a nonfinal station
the next station's launch (row `0`, one pitch down); for the final station
the first tile of the pass's own return route (row `208`). -/
def exitEntry (final : Bool) : Entry := if final then (31, 2, 0, 208) else (31, 1, 1, 0)

/-- The launch tile common to both station templates: row `0` at `(-1,1,1)`. -/
def luMove : Position 3 × PhysicalTile := decodeEntry ((-1), 1, 1, 0)

/-- **One FUP pass, `FUP.1` at parity `e`, as a pass driver.**  A trivial
one-element `State`: the driver table is the identity, so nothing about the
entered state changes within a pass. -/
def fupDriver1E : Driver 3 Label where
  State := Unit
  step := fun _ _ => ()
  shift := pos (-32) 0 0
  template := fun _ b => (stationEntries b).map decodeEntry
  first := fun _ _ => luMove
  exit := fun _ _ final => decodeEntry (exitEntry final)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun _ _ => true

/-! ## The station facts, checked on the generated tables -/

theorem stationEntries_head (b : Bool) :
    (stationEntries b).head? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ), (0 : ℕ)) := by
  cases b <;> decide +kernel

theorem stationEntries_fork_mem (b : Bool) :
    ((31 : ℤ), (1 : ℤ), (0 : ℤ), (141 : ℕ)) ∈ stationEntries b := by
  cases b <;> decide +kernel

theorem stationEntries_cells_nodup (b : Bool) (final : Bool) :
    ((stationEntries b ++ [exitEntry final]).map Entry.cell).Nodup := by
  cases b <;> cases final <;> decide +kernel

/-- The `x`-bound of every station template entry. -/
theorem stationEntries_extent (b : Bool) :
    ∀ e ∈ stationEntries b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  cases b <;> decide +kernel

/-- The unique lo-face (`x = -1`) entry of a station template is the launch. -/
theorem stationEntries_lo_face (b : Bool) :
    ∀ e ∈ stationEntries b, e.cell.1 = -1 → e.cell = (-1, 1, 1) := by
  cases b <;> decide +kernel

/-- Every hi-face (`x = 31`) entry of a station template is the fork or has
`z ≥ 6`. -/
theorem stationEntries_hi_face (b : Bool) :
    ∀ e ∈ stationEntries b, e.cell.1 = 31 → e.cell = (31, 1, 0) ∨ 6 ≤ e.cell.2.2 := by
  cases b <;> decide +kernel

/-! ## The obligations -/

theorem fup_head_first : ∀ (s : Unit) (b : Bool),
    (fupDriver1E.template s b).head? = some (fupDriver1E.first s b) := by
  intro s b
  show ((stationEntries b).map decodeEntry).head? = some luMove
  rw [List.head?_map, stationEntries_head]
  rfl

theorem fup_carried_eq (b final : Bool) :
    ((([readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))] : List Cell).map
        cellPos)).toFinset = fupDriver1E.carried () b final ∪ fupDriver1E.parent () b final := by
  show ((([readGuardCell b, exitGuardCell final, ((-1:ℤ),(1:ℤ),(0:ℤ))] : List Cell).map
      cellPos)).toFinset =
    ({readGuard b, exitGuard final} : Finset (Position 3)) ∪ {pos (-1) 1 0}
  have hpos : cellPos (((-1:ℤ),(1:ℤ),(0:ℤ)) : Cell) = pos (-1) 1 0 := by
    funext axis; fin_cases axis <;> simp [cellPos, pos]
  ext x
  simp [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    readGuard, exitGuard, hpos]

/-- The `Extent` of the FUP station templates: the slab `-1 ≤ x ≤ 31`, shift
`-32`, and the two face predicates of the separation argument (identical to
DELAY's, since the FUP station shares the same fork/launch geometry). -/
def fupExtent : fupDriver1E.Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [fupDriver1E, pos]
  extent := by
    intro s b q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have h := stationEntries_extent b e he
    simpa [decodeEntry] using h
  lo_face := by
    intro s b q hq hlo
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hlo' : e.cell.1 = -1 := by simpa [decodeEntry] using hlo
    have hcell := stationEntries_lo_face b e he hlo'
    have hne : cellPos e.cell ≠ pos (-1) 1 0 := by
      rw [hcell]
      intro h
      have h2 := congrFun h 2
      simp [cellPos, pos] at h2
    refine ⟨?_, ?_⟩
    · show cellPos e.cell 2 ≤ 2
      rw [hcell]; decide
    · exact hne
  hi_face := by
    intro s b q hq hhi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hhi' : e.cell.1 = 31 := by simpa [decodeEntry] using hhi
    have hcell := stationEntries_hi_face b e he hhi'
    rcases hcell with hcell | hcell
    · left
      show cellPos e.cell = pos 31 1 0
      rw [hcell]
      decide
    · right
      show 6 ≤ cellPos e.cell 2
      rw [cellPos_two]
      exact hcell
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [fupDriver1E, pos, Position.translate_apply]
    · simp [fupDriver1E, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s b _
    have heq : fupDriver1E.exit s b true = decodeEntry (31, 2, 0, 208) := rfl
    rw [heq]
    show (-1:ℤ) ≤ cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 ∧ cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 ≤ 31
    rw [cellPos_zero]
    norm_num
  exit_lo := by
    intro s b _ h
    exfalso
    have heq : fupDriver1E.exit s b true = decodeEntry (31, 2, 0, 208) := rfl
    rw [heq] at h
    have h' : cellPos ((31:ℤ), (2:ℤ), (0:ℤ)) 0 = (-1:ℤ) := h
    rw [cellPos_zero] at h'
    norm_num at h'

/-! The route obligation of this `FUP.1`/`e` driver (`stationEntries_route`,
`fup_obligations1E`, `fup_pass_forced1E`, one whole-stock kernel route check of
10 GiB) was removed on 2026-11-07: no root reaches it and no module uses it.  The
driver of every state and parity, with its obligations, is `PassDriverFupAll`. -/

end Tile.Section4.Round3.PassDriverFup
