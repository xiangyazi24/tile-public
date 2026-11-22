/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.Reset
public import Tile.Construction.Probe.GuideProducer
public import Tile.Construction.Prefix.GeometrySegments
public import Tile.Construction.Prefix.ResetSegments
public import Tile.Construction.Chain.SepXBoxes

@[expose] public section


/-!
# A `continue` probe row ends in the entry cut of the reset

`Tile.Construction.Probe.Reset.probe_reset_forced` starts from `ResetCut`.  This module
shows that the forced prefix of a PROBE6 row whose run ends in the `continue`
state `pDone false` ends in a state satisfying `ResetCut`, with `n + 1` the
row length, given only two facts about the row's START state:

* (a) the head guard `(-1, 8, 4)` of the first station is occupied;
* (b) every cell of the reset (`resetSchedule`) and the reset exit are vacant.

Everything else is produced by the row itself:

* the fork `(31, 1, 0)` of the last station: every PROBE6 template contains
  it (`stationOK_parts`), so it is placed (`passSchedule_hits`);
* the guide `(31, 8, 6)` of every station: `Tile.Construction.Probe.GuideProducer`;
* the entry move `(31, 2, 0)` with the continue tail's head: the endpoint
  frontier of `probe_pass_forced`, since the run ends in `pDone false`;
* (a) persists along the forced prefix;
* (b) persists because no PROBE6 station cell meets a reset cell: a `sepX`
  separation of the eight PROBE6 geometries against the tail (at column `0`,
  stations at `-j ≤ 0`), the column pieces (at no offset at all) and the head
  path with its exit (at column `-n`, stations at `-j ≥ -n`).  Both sides are
  source polylines, so each separation is a check on the boxes of their corner
  segments (`Tile.Construction.Chain.SepXBoxes.sepX_of_covers`): the station corners `probeCorners`
  after the incoming parent, and the reset source paths translated along `x`
  (`Tile.Construction.Prefix.ResetSegments`).  No cell of either side is listed.

`probe_row_resetCut` specialises to row `k < val ds` of the probe word
(key `continue`), under the hypotheses of `probe_rows_forced`, and
`probe_row_reset_forced` chains it with `probe_reset_forced`: the row and the
reset together are one forced prefix ending at the next row's LU.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RowReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word
open Tile.Construction.Probe.GuideProducer (passSchedule_hits guideCell
  probe_guide_mem pgeoOf_lt)
open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes sepAllB shift shiftBox segBox segBox_left
  inBoxB_iff)
open Tile.Construction.Prefix.PathGeometry (polyline_drop_one_eq_pairSegments)
open Tile.Construction.Probe.ResetBoxes

/-! ## PROBE6 station cells as lattice triples -/

/-- The coordinate triple of a position. -/
def posCell (q : Position 3) : Cell := (q 0, q 1, q 2)

theorem cellPos_posCell (q : Position 3) : cellPos (posCell q) = q := by
  funext i
  fin_cases i <;> rfl

/-- The cells of the PROBE6 station geometry `g`. -/
def pgCells (g : ℕ) : List Cell := (pgeom g).map posCell

/-! ## Box covers of the station geometries -/

theorem posCell_probePosition (r : Cell) : posCell (probePosition r) = r := by
  rcases r with ⟨x, y, z⟩
  rfl

/-- The station path of flags `p b w` is the polyline of its corners after the incoming
parent: the parent's first step is the single cell `(-1, 1, 1)`. -/
theorem pgeom_shape_polyline (p b w : Bool) :
    pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) =
      (Tile.Construction.Prefix.Guide.polyline (probeCorners p b w).tail).map probePosition := by
  rw [pgeom_shape_segments]
  congr 1
  unfold probeSegments
  rw [← polyline_drop_one_eq_pairSegments]
  have hc : probeCorners p b w = (-1, 1, 0) :: (-1, 1, 1) :: (probeCorners p b w).drop 2 := by
    cases p <;> cases b <;> cases w <;> rfl
  rw [hc, List.tail_cons]
  refine polyline_drop_unit ?_
  rfl

/-- The corner boxes of the station geometry of flags `p b w`. -/
def shapeBoxes (p b w : Bool) : List Box := cornerBoxes (probeCorners p b w).tail

theorem shape_covers (p b w : Bool) :
    Cover (pgCells (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w))
        (shapeBoxes p b w) := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  rw [pgeom_shape_polyline] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  rw [posCell_probePosition]
  exact cover_q6polyline _ r hr

/-- The corner boxes of all eight station geometries, each once: the lead and the hook
are shared. -/
def probeBoxes : List Box :=
  boxUnion ([false, true].flatMap fun p => [false, true].flatMap fun b =>
    [false, true].flatMap fun w => shapeBoxes p b w)

theorem shapeBoxes_sub (p b w : Bool) : ∀ B ∈ shapeBoxes p b w, B ∈ probeBoxes := by
  intro B hB
  have hb : ∀ x : Bool, x ∈ [false, true] := fun x => by cases x <;> simp
  exact mem_boxUnion (List.mem_flatMap.mpr ⟨p, hb p, List.mem_flatMap.mpr
    ⟨b, hb b, List.mem_flatMap.mpr ⟨w, hb w, hB⟩⟩⟩)

theorem pgCells_covers (g : ℕ) : Cover (pgCells g) probeBoxes := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  obtain ⟨B, hB, h⟩ := shape_covers p b w (posCell q) (List.mem_map_of_mem hq)
  exact ⟨B, shapeBoxes_sub p b w B hB, h⟩

/-! ## Station cells against the reset pieces -/

theorem probe_sep_tail (p : Parity) (g : Fin 8) :
    sepX (fun d => decide (0 ≤ d)) (pgCells g) ((resetTail p).map Entry.cell) = true :=
  sepX_of_covers (pgCells_covers g) (tail_covers p) (by decide +kernel)

theorem probe_sep_col (p : Parity) (s : Bool) (g : Fin 8) :
    sepX (fun _ => true) (pgCells g) ((colT p s).map Entry.cell) = true :=
  sepX_of_covers (pgCells_covers g) (col_covers p s) (by cases s <;> decide +kernel)

theorem probe_sep_head (p : Parity) (g : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) (pgCells g) (headCells p) = true :=
  sepX_of_covers (pgCells_covers g) (headCells_covers p) (by decide +kernel)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- Every placement of a PROBE6 row is a cell of one of the eight geometries
at the column `-j` of its station `j < length`. -/
theorem probe_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ j : ℕ, j < w.length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g, pl.position = cp (-(j : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t.2.2.length, (probeDriver p).stations_length_lt _ _ t ht,
    ⟨pgeoOf p t.1 t.2.1, pgeoOf_lt p t.1 t.2.1⟩, posCell q.1, ?_, ?_⟩
  · have hlen := plen_ok p t.1 t.2.1
    have hgeom : (localMoves p t.1 t.2.1).map Prod.fst = pgeom (pgeoOf p t.1 t.2.1) := by
      rw [localMoves_fst]
      unfold ptemplate
      rw [List.map_fst_zip (le_of_eq hlen)]
    have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← hgeom]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

/-! ## The cut at the end of a `continue` row -/

end Tile.Construction.Probe.RowReset
