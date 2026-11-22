/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ResetSegments
public import Tile.Construction.Chain.SepXBoxes

@[expose] public section


/-!
# Box covers of the PROBE6 reset pieces

The reset pieces are the source restart paths translated along `x`
(`Tile.Construction.Prefix.ResetSegments`), so each is covered by the boxes of the corner segments
of its source path (`Tile.Construction.Prefix.Stitch.tailCorners`, `lowerFirstCorners`,
`lowerMiddleCorners`, `headCorners`), translated by the same amount.  A `sepX` separation of two
pieces is then one `sepAllB` check on their boxes
(`Tile.Construction.Chain.SepXBoxes.sepX_of_covers`); no cell is listed.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetBoxes

open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox segBox_left
  inBoxB_iff)

/-! ## The source paths as polylines of their corners -/

theorem tail_points_eq :
    Tile.Construction.Prefix.Stitch.points .tail =
      (Tile.Construction.Prefix.Guide.polyline
          Tile.Construction.Prefix.Stitch.tailCorners).dropLast := rfl

theorem lowerFirst_points_eq :
    Tile.Construction.Prefix.Stitch.points .lowerFirst =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.lowerFirstCorners :=
          rfl

theorem lowerMiddle_points_eq :
    Tile.Construction.Prefix.Stitch.points .lowerMiddle =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.lowerMiddleCorners :=
          rfl

theorem head_points_eq :
    Tile.Construction.Prefix.ProbeResetLN.points .head =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.headCorners := rfl

theorem entry_cell_map (L : List Entry) : L.map Entry.cell = L.map resetEntryPt := rfl

theorem map_resetShift (d : ℤ) (L : List Cell) :
    L.map (resetShift d) = L.map fun c => shift c (d, 0, 0) :=
  List.map_congr_left fun c _ => by
    show (c.1 + d, c.2.1, c.2.2) = (c.1 + d, c.2.1 + 0, c.2.2 + 0)
    rw [Int.add_zero, Int.add_zero]

/-! ## Covers of the pieces -/

def tailBoxes : List Box :=
  (cornerBoxes Tile.Construction.Prefix.Stitch.tailCorners).map (fun s => shiftBox s (31, 0, 0)) ++
    [segBox (31, 8, 5) (31, 8, 5)]

theorem tail_covers (p : Parity) : Cover ((resetTail p).map Entry.cell) tailBoxes := by
  rw [entry_cell_map, resetTail_points, tail_points_eq, map_resetShift]
  unfold tailBoxes
  refine Tile.Checker.SegmentBoxes.Cover.append
    (Tile.Checker.SegmentBoxes.Cover.map_shift ?_ _) (cover_single _)
  exact (cover_q6polyline Tile.Construction.Prefix.Stitch.tailCorners).sub
    fun c hc => List.mem_of_mem_dropLast hc

def lowerBoxes (s : Bool) : List Box :=
  (cornerBoxes (if s then Tile.Construction.Prefix.Stitch.lowerFirstCorners
    else Tile.Construction.Prefix.Stitch.lowerMiddleCorners)).map fun b => shiftBox b (31, 0, 0)

theorem lower_covers (p : Parity) (s : Bool) :
    Cover ((if s then resetLowerFirst p else resetLowerMid p).map Entry.cell) (lowerBoxes s) := by
  cases s
  · show Cover ((resetLowerMid p).map Entry.cell)
      ((cornerBoxes Tile.Construction.Prefix.Stitch.lowerMiddleCorners).map fun b =>
          shiftBox b (31, 0, 0))
    rw [entry_cell_map, resetLowerMid_points, lowerMiddle_points_eq, map_resetShift]
    exact (cover_q6polyline _).map_shift _
  · show Cover ((resetLowerFirst p).map Entry.cell)
      ((cornerBoxes Tile.Construction.Prefix.Stitch.lowerFirstCorners).map fun b =>
          shiftBox b (31, 0, 0))
    rw [entry_cell_map, resetLowerFirst_points, lowerFirst_points_eq, map_resetShift]
    exact (cover_q6polyline _).map_shift _

/-- The west chain `x ∈ [0, 29]` at `y = 8`, `z = 5`. -/
def westBox : Box := ((0, 8, 5), (29, 8, 5))

theorem west_covers (p : Parity) : Cover ((resetWest p).map Entry.cell) [westBox] := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
  refine ⟨westBox, List.mem_singleton.mpr rfl, (inBoxB_iff _ _).2 ?_⟩
  show ((((0 ≤ e.1 ∧ e.1 ≤ 29) ∧ 8 ≤ e.2.1) ∧ e.2.1 ≤ 8) ∧ 5 ≤ e.2.2.1) ∧ e.2.2.1 ≤ 5
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem mfork_covers (p : Parity) :
    Cover ((resetMfork p).map Entry.cell) [segBox (-1, 8, 5) (-1, 8, 5)] := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
  have hcell : Entry.cell e = (-1, 8, 5) := by
    show (e.1, e.2.1, e.2.2.1) = (-1, 8, 5)
    rw [h1, h2, h3]
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rw [hcell]
  exact segBox_left _ _

/-- The boxes of a column piece: lower path, west chain, middle fork. -/
def colBoxes (s : Bool) : List Box := lowerBoxes s ++ [westBox] ++ [segBox (-1, 8, 5) (-1, 8, 5)]

def headBoxes : List Box :=
  (cornerBoxes Tile.Construction.Prefix.Stitch.headCorners).map fun b => shiftBox b (-1, 0, 0)

theorem head_covers (p : Parity) : Cover ((resetHead p).map Entry.cell) headBoxes := by
  rw [entry_cell_map, resetHead_points, head_points_eq, map_resetShift]
  exact (cover_q6polyline _).map_shift _

end Tile.Construction.Probe.ResetBoxes
