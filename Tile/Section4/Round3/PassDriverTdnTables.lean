/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTDNStock
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Init.Data.Bool
import all Init.Data.Int.Basic
import all Init.Data.List.Basic
import all Init.Prelude

@[expose] public section


/-!
# `TDN.12` station, return and head tables (Gate 5, the source analysis)

The generated pieces of the last transfer-down pass `TDN.12`
(`PassDriverTDNPieceGenerated`, `gen_round5_tdn_lean.py`, every tile checked
against `lift.lift_pass('tdn', 12, ..)`), indexed by the generation parity
`p : Bool` (`false` = `e`, `true` = `o`) and the read bit `b`.  `lift.TDN`
is `lift.copy_driver`: at state `TDN.12` the table is the identity, so the
whole station row of `TDN.12` is one pass driver with a one-element state.

## Geometry, in the pass frame (the last station at the origin)

The pass frame is the source frame of `lift.lift_pass` (`y = 0`), before
the source analysis's placement `(x, y, z) ↦ (x, y - 17, z + 7)` into the frame of the
Q6SER delivered input row.  All cells with `y ≥ 13` are sheared by `-7` in
`z` (`lift.shear`).  The offsets are those of the FUP passes
(`PassDriverFupTables`, the source analysis), except for the sheared cells:

* station: launch `(-1,1,1)`, its parent `(-1,1,0)`, read guard
  `readGuardCell b`, fork `(31,1,0)`, nonfinal exit `(31,1,1)` guarded by
  `(31,2,0)`, final exit `(31,2,0)` (the first return tile) guarded by
  `(31,1,1)`; the stored bit `DST_ST{b}` at `(2, 17 + 2 (1 - b), -7)`;
* prefix (`continue_tail` + fork): `(31,2,0)` to the fork `(31,8,5)`,
  blockers `(31,1,0)`, `(31,8,6)`, exit `(31,8,4)`;
* segment (`lower_reset_path` + `west_chain` + `middle_fork`): `(31,8,4)`
  to its middle fork `(-1,8,5)`, parent `(31,8,5)`; nonfinal blocker
  `(-1,8,6)` and exit `(-1,8,4)`; final blocker `(-1,8,4)` and exit
  `(-1,8,6)`.  The first (east) segment carries the final cap `retFirst`
  at `(31,18,-6)`, the others the guard `retMid` at `(31,19,-7)`;
* head (`head_path`): `(-1,8,6)` to the gate `(-1,18,-7)`, parent
  `(-1,8,5)`, through the marker `(-1,25,-3)` (the source analysis's `drpStop`); the
  gate's `zp` face is the Q6SER writer's launch `q6ser_launch(nxt)`,
  received by the Q6SER first LU of parity `nxt` (`lift_r5` part `LAND`) at
  `(-1,18,-6)`, which the pass does not place.

Under the source analysis's placement these are `DST_ST (2, 2(1-b), 0)`, `retMid
(32k-1, 2, 0)`, `retFirst (32L-1, 1, 1)`, marker `(-1, 8, 4)`, gate
`(-1, 1, 0)` and the first Q6SER LU `(-1, 1, 1)`.

The rows below (`launchRow`, `forkRow`, `resetRow`) are literal and each is
tied to the generated tables by a kernel check.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTdnTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverTDNPieceGenerated

/-! ## Station guards -/

/-- The read guard cell of bit `b`: the other bit's read cell, occupied by an
earlier pass. -/
def readGuardCell (b : Bool) : Cell := if b then (2, 0, 0) else (2, 2, 0)

/-- The exit guard cell: nonfinal, the reset cell; final, the next-LU cell. -/
def exitGuardCell (final : Bool) : Cell := if final then (31, 1, 1) else (31, 2, 0)

def readGuard (b : Bool) : Position 3 := cellPos (readGuardCell b)
def exitGuard (final : Bool) : Position 3 := cellPos (exitGuardCell final)

/-! ## Station tables -/

/-- The zero-origin station template of `TDN.12` at parity `p`, reading `b`. -/
def stationTable (p b : Bool) : List Entry :=
  match p, b with
  | false, false => j12EStationB0
  | false, true => j12EStationB1
  | true, false => j12OStationB0
  | true, true => j12OStationB1

/-- The generated `first` piece (`continue_tail` + fork), own frame. -/
def firstTable (p : Bool) : List Entry := if p then j12OFirst else j12EFirst

/-- Stock row of the launch tile `(-1,1,1)`. -/
def launchRow (p : Bool) : ℕ := if p then 10069 else 9636

/-- Stock row of the decision fork `(31,1,0)`. -/
def forkRow (p : Bool) : ℕ := if p then 10210 else 9773

/-- Stock row of the first tile of the pass's own return route. -/
def resetRow (p : Bool) : ℕ := if p then 10211 else 9774

/-- The exit move (checked, not placed). -/
def exitTable (p final : Bool) : Entry :=
  if final then (31, 2, 0, resetRow p) else (31, 1, 1, launchRow p)

theorem stationTable_head : ∀ (p b : Bool),
    (stationTable p b).head? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ), launchRow p) := by
  decide +kernel

theorem stationTable_fork_mem : ∀ (p b : Bool),
    ((31 : ℤ), (1 : ℤ), (0 : ℤ), forkRow p) ∈ stationTable p b := by
  decide +kernel

theorem firstTable_head : ∀ (p : Bool),
    (firstTable p).head? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ), resetRow p) := by
  decide +kernel

theorem stationTable_cells_nodup : ∀ (p b final : Bool),
    ((stationTable p b ++ [exitTable p final]).map Entry.cell).Nodup := by
  decide +kernel

theorem stationTable_extent : ∀ (p b : Bool),
    ∀ e ∈ stationTable p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  decide +kernel

theorem stationTable_lo_face : ∀ (p b : Bool),
    ∀ e ∈ stationTable p b, e.cell.1 = -1 →
      (e.cell.2.2 ≤ 2 ∧ e.cell ≠ ((-1 : ℤ), (1 : ℤ), (0 : ℤ))) ∨ 13 ≤ e.cell.2.1 := by
  decide +kernel

theorem stationTable_hi_face : ∀ (p b : Bool),
    ∀ e ∈ stationTable p b, e.cell.1 = 31 →
      e.cell = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ e.cell.2.2 ∧ e.cell.2.1 ≤ 9) := by
  decide +kernel

/-- The stored bit: every station template reading `b` places its
`DST_ST{b}` tile at `(2, 17 + 2 (1 - b), -7)` (the source analysis §1.2, the copied
input bit). -/
theorem stationTable_dst : ∀ (p b : Bool),
    ∃ e ∈ stationTable p b, e.cell = ((2 : ℤ), (if b then 17 else 19 : ℤ), (-7 : ℤ)) := by
  decide +kernel

/-- Every station template carries the guide cell `(31,8,6)`. -/
theorem station_guide : ∀ (p b : Bool),
    ∃ e ∈ stationTable p b, e.cell = ((31 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  decide +kernel

/-! ## Return-route and head tables -/

/-- Translate a numeric entry by `dx` in `x`. -/
def shiftX (dx : ℤ) (e : Entry) : Entry := (e.1 + dx, e.2.1, e.2.2.1, e.2.2.2)

def segEastRaw (p : Bool) : List Entry := if p then j12OSegEast else j12ESegEast
def segWestRaw (p : Bool) : List Entry := if p then j12OSegWest else j12ESegWest
def headRaw (p : Bool) : List Entry := if p then j12OHead else j12EHead
def nextLURaw (p : Bool) : Entry := if p then j12ONextLU else j12ENextLU

/-- The westmost west segment (the one before the head) is the interior one:
the generator's periodicity check, here as a kernel fact. -/
theorem segWestAtHead_eq : ∀ p : Bool,
    (if p then j12OSegWestAtHead else j12ESegWestAtHead) = segWestRaw p := by
  decide +kernel

/-- The return prefix in the last station's frame. -/
def prefixTable (p : Bool) : List Entry := (firstTable p).map (shiftX 31)

/-- A segment in its own station frame: `east = true` for the east segment. -/
def segTable (p east : Bool) : List Entry :=
  (if east then segEastRaw p else segWestRaw p).map (shiftX 31)

/-- The head, in the westmost station's frame; its last tile is the gate. -/
def headTable (p : Bool) : List Entry := (headRaw p).map (shiftX (-1))

/-- The Q6SER first LU on the gate's `+z` face, westmost station frame (the
next pass's move, not placed by `TDN.12`). -/
def nextLUEntry (p : Bool) : Entry := shiftX (-1) (nextLURaw p)

/-- The head followed by the next LU: every cell the head phase places or
checks. -/
def gateTable (p : Bool) : List Entry := headTable p ++ [nextLUEntry p]

def segRow (p east : Bool) : ℕ := ((segTable p east).headD (0, 0, 0, 0)).row
def headRow (p : Bool) : ℕ := ((headTable p).headD (0, 0, 0, 0)).row

/-- The exit of the prefix: the east segment's first tile. -/
def prefixExit (p : Bool) : Entry := (31, 8, 4, segRow p true)

/-- The exit of a segment: nonfinal, the next segment's first tile one pitch
west; final, the head's first tile. -/
def segExit (p final : Bool) : Entry :=
  if final then (-1, 8, 6, headRow p) else (-1, 8, 4, segRow p false)

theorem prefixTable_head : ∀ (p : Bool),
    (prefixTable p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow p) := by
  decide +kernel

theorem segTable_head : ∀ (p east : Bool),
    (segTable p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow p east) := by
  decide +kernel

theorem segTable_fork_mem : ∀ (p east : Bool),
    ∃ e ∈ segTable p east, e.cell = ((-1 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  decide +kernel

theorem headTable_head : ∀ (p : Bool),
    (headTable p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow p) := by
  decide +kernel

/-- The gate: the head's last tile, at `(-1,18,-7)`. -/
theorem headTable_last : ∀ (p : Bool),
    ((headTable p).getLast?.map Entry.cell) = some ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) := by
  decide +kernel

/-- The gate `(-1,18,-7)` is a head cell. -/
theorem head_gate_mem : ∀ (p : Bool),
    ∃ e ∈ headTable p, e.cell = ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) := by
  decide +kernel

theorem nextLUEntry_cell : ∀ (p : Bool),
    (nextLUEntry p).cell = ((-1 : ℤ), (18 : ℤ), (-6 : ℤ)) := by
  decide +kernel

theorem prefix_cells_nodup : ∀ (p : Bool),
    ((prefixTable p ++ [prefixExit p]).map Entry.cell).Nodup := by
  decide +kernel

theorem seg_cells_nodup : ∀ (p east final : Bool),
    ((segTable p east ++ [segExit p final]).map Entry.cell).Nodup := by
  decide +kernel

theorem gate_cells_nodup : ∀ (p : Bool),
    ((headTable p ++ [nextLUEntry p]).map Entry.cell).Nodup := by
  decide +kernel

theorem segTable_x : ∀ (p east : Bool),
    ∀ e ∈ segTable p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  decide +kernel

theorem segTable_apart : ∀ (p east east' : Bool),
    ∀ e ∈ segTable p east, e.cell.1 ≤ 0 → ∀ e' ∈ segTable p east', 31 ≤ e'.cell.1 →
      ¬ (e.cell.1 + 32 = e'.cell.1 ∧ e.cell.2.1 = e'.cell.2.1 ∧ e.cell.2.2 = e'.cell.2.2) := by
  decide +kernel

theorem prefix_x : ∀ (p : Bool),
    ∀ e ∈ prefixTable p ++ [prefixExit p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  decide +kernel

theorem gate_x : ∀ (p : Bool),
    ∀ e ∈ gateTable p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  decide +kernel

theorem prefix_fork : ∀ (p : Bool),
    ∃ e ∈ prefixTable p, e.cell = ((31 : ℤ), (8 : ℤ), (5 : ℤ)) := by
  decide +kernel

theorem head_first_mem : ∀ (p : Bool),
    ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow p) ∈ gateTable p := by
  decide +kernel

/-! ## the source analysis markers on the return route and head -/

/-- The east (first) segment carries the final cap `retFirst` at
`(31,18,-6)`. -/
theorem segEast_retFirst : ∀ (p : Bool),
    ∃ e ∈ segTable p true, e.cell = ((31 : ℤ), (18 : ℤ), (-6 : ℤ)) := by
  decide +kernel

/-- Every west segment carries the guard `retMid` at `(31,19,-7)`. -/
theorem segWest_retMid : ∀ (p : Bool),
    ∃ e ∈ segTable p false, e.cell = ((31 : ℤ), (19 : ℤ), (-7 : ℤ)) := by
  decide +kernel

/-- The head carries the marker `(-1,25,-3)` (the source analysis's `drpStop`). -/
theorem head_marker : ∀ (p : Bool),
    ∃ e ∈ headTable p, e.cell = ((-1 : ℤ), (25 : ℤ), (-3 : ℤ)) := by
  decide +kernel

/-! ## Disjointness on keys -/

/-- A natural-number key of a cell. -/
def nkey (c : Cell) : ℕ :=
  ((c.1 + 64).toNat * 256 + (c.2.1 + 64).toNat) * 256 + (c.2.2 + 64).toNat

def shiftCell (dx : ℤ) (c : Cell) : Cell := (c.1 + dx, c.2.1, c.2.2)

def keys (dx : ℤ) (l : List Entry) : List ℕ := l.map fun e => nkey (shiftCell dx e.cell)

/-- No cell of `l` is a cell of `l'` translated by `dx` (keys compared). -/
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

end Tile.Section4.Round3.PassDriverTdnTables
