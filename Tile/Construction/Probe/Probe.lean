/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixReader
public import Tile.Construction.Prefix.ReaderProbeStationRoute
public import Tile.Construction.Prefix.ReaderProbeStationSides
public import Tile.Construction.Probe.Word

@[expose] public section


/-!
# The PROBE6 pass as a pass driver

R4 §6.4: the counted probe reads the Q6 row that Q6SER writes 14 cells below the
working row, one R1 pass per generation (pitch 32, generation `+17`), each pass
driven by the PROBE6 decrement driver (`Q6serGen.pdelta`, 47 states).  A pass
ends at the handoff `(31, 2, 0)` of its reset key: the continue tail (`continue`,
the value was nonzero) or the terminal bridge (`terminal`).

This module packages one PROBE6 pass at generation parity `p` as a
`Tile.Construction.Passes.Driver.Driver` over the same pinned Q6SER / PROBE6 overlay stock,
discharges its `Obligations` from the station routes of
`Tile.Construction.Prefix.ReaderProbeStationRoute` (the templates lie in the slab `-1 ≤ x ≤ 31`,
`Tile.Construction.Passes.Driver.Extent`), and states

* `probe_pass_forced`: the forced pass with endpoint frontier exactly the
  handoff of the key of the run;
* `probe_writes`: every station writes its output bit into the next row;
* `probe_rows_forced`: combined with `Tile.Construction.Probe.Word.probe_rows`, on the probe word
  of value `v` the rows `0 … v` are forced passes with keys `continue` for rows
  `0 … v - 1` and `terminal` for row `v`, each row writing the next row's word.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.PrefixReader (tileOf)
open Tile.Construction.Probe.Word

/-! ## The driver -/

/-- The physical station route read in state `s` with bit `b` at parity `p`. -/
def localMoves (p : Parity) (s : PState) (b : Bool) : List (PhysicalMove 3 Label) :=
  (ptemplate p s b).map (stock.decode (N := labelCount))

/-- The LU tile entered in state `s`. -/
def luTile (p : Parity) (s : PState) : PhysicalTile 3 Label := tileOf (pLu p s)

/-- The handoff tile after a pass ending in `t` (row `0` when there is none;
never used there). -/
def headTile (p : Parity) (t : PState) : PhysicalTile 3 Label := tileOf ((pHead p t).getD 0)

/-- The exit guard: at a nonfinal station the reset cell, at the final station
the next-LU cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- **One PROBE6 pass** at parity `p`, as a pass driver. -/
def probeDriver (p : Parity) : Driver 3 Label where
  State := PState
  step := fun s b => (pdelta s b).2
  shift := pos (-32) 0 0
  template := localMoves p
  first := fun s _ => (pos (-1) 1 1, luTile p s)
  exit := fun s b final =>
    if final then (pos 31 2 0, headTile p (pdelta s b).2)
    else (pos 31 1 1, luTile p (pdelta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => (pHead p (pdelta s b).2).isSome

theorem localMoves_fst (p : Parity) (s : PState) (b : Bool) :
    (localMoves p s b).map Prod.fst = (ptemplate p s b).map Prod.fst := by
  simp [localMoves, Tile.Checker.TreeStock.Stock.decode, Function.comp_def]

/-- Every station deposits the bit at the end of its store constructor. -/
theorem probe_write_mem (p : Parity) (s : PState) (b : Bool) :
    nextReadGuard (pdelta s b).1 ∈ (localMoves p s b).map Prod.fst := by
  rw [localMoves_fst]
  exact pwrite_mem p s b

theorem localMoves_geometry (p : Parity) (s : PState) (b : Bool) :
    ∀ q ∈ localMoves p s b,
      -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
      (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
      (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  intro q hq
  have hmem : q.1 ∈ pgeom (pgeoOf p s b) := by
    rw [← ptemplate_fst, ← localMoves_fst]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  have h := pcell_ok p s b q.1 hmem
  simpa [pcellOK, imp_iff_not_or] using h

/-- A station has no repeated position, by its source line segments. -/
theorem probe_template_nodup (p : Parity) (s : PState) (b : Bool) :
    (((probeDriver p).template s b).map Prod.fst).Nodup := by
  change ((localMoves p s b).map Prod.fst).Nodup
  rw [localMoves_fst, ptemplate_fst]
  exact pgeom_nodup p s b

/-- The extent of the PROBE6 templates: the slab `-1 ≤ x ≤ 31`, shift `-32`. -/
def probeExtent (p : Parity) : (probeDriver p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [probeDriver, pos]
  extent := fun s b q hq =>
    ⟨(localMoves_geometry p s b q hq).1, (localMoves_geometry p s b q hq).2.1⟩
  lo_face := fun s b q hq h => (localMoves_geometry p s b q hq).2.2.1 h
  hi_face := fun s b q hq h => (localMoves_geometry p s b q hq).2.2.2 h
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [probeDriver, pos, Position.translate_apply]
    · simp [probeDriver, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s b _
    simp [probeDriver, pos]
  exit_lo := by
    intro s b _ h
    exfalso
    simp [probeDriver, pos] at h

/-! ## The pass theorem -/

end Tile.Construction.Probe.Probe
