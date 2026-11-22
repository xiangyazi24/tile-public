/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Travel.Cells
public import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# The TRAVEL keyed return routes `TRVtdn{k}` lie in the R1 pass box

`Tile.Construction.Travel.Cells` bounds the station cells of a TRAVEL pass; its route head is the
last station's station-local `(31, 2, 0)`, leg-frame `(32L - 1, 2, 0)`.  This module bounds the
rest of the pass: the keyed return route `TRVtdn{k}` (`k = 0, 1, 3`) that runs from the
handoff back west to the gate handing over to `TDN.s`.

**The route of `L` stations** is the serial route of
`Tile.Construction.Passes.Delay.StructuralRouteGeometry`, unsheared, the same for every key and
parity: the prefix (reset tail and tail fork, `preCells`), the east segment (`segCells true`) at the
last station, an interior segment (`segCells false`) at slots `L - 1, …, 1`, then the head
(`headCells`, last tile the gate), in the leg frame of
`Tile.Construction.Travel.ChainTravelBox.legLocal` (`routeCells`).  Each piece is the polyline
through its corners, the unsheared corner lists of the TDN route rule
(`Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.tailCorners`, `lowerCorners`, `headCorners`).
`routeList_eq` (in `R5TravelNumericBridge`) proves that these are the cells of the generated route
pieces (`PassDriverTRVRouteGenerated`) of every key and parity, assembled as `routeList`.

## Results

* `pre_box`, `seg_box`, `head_box`: the piece extents, read off the corners:
  prefix `[31,32]×[2,8]×[0,5]`, segments `[-1,32]×[8,19]×[-1,9]`, head `[-3,1]×[8,25]×[-1,11]`;
* `routeCells_tight`: every route cell lies in `[-3, 32L] × [2, 25] × [-1, 11]`;
* **`routeCells_stdBox`**: every route cell lies in `stdBox n` when the word has `Lz n`
  symbols.

The former statements over the generated pieces (`pieces_box`, `trv_route_tight`,
`trv_route_reached`, `trv_route_stdBox`, `routeList_head`, …) and those reading the numeric
TRAVEL driver (`route_head_eq_finalExit`, `travelFootprint`, `travel_full_stdBox`) are in
`R5TravelNumericBridge`, with their names.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.TrvRouteBox

open Tile.Construction.Passes.Tdn.TDNKGenerated
open Tile.Geometry.Segments (polyline covers_polyline InReg region_of_covers)

/-! ## 1. The pieces -/

/-- The chains whose TRAVEL leg ends in a `TRVtdn{k}` route. -/
inductive Key
  | k0
  | k1
  | k3
  deriving DecidableEq

/-- The prefix of the route (reset tail and tail fork), station frame of the last station. -/
def preCells : List Tile.Construction.Model.Scale.Pt :=
    polyline (Rule.tailCorners 31 0 ++ [((31, 8, 5) : Tile.Construction.Model.Scale.Pt)])

/-- A return segment (`east`: the first one): lower path, west chain and middle fork. -/
def segCells (east : Bool) : List Tile.Construction.Model.Scale.Pt :=
  polyline (Rule.lowerCorners 31 0 east ++ [((-1, 8, 5) : Tile.Construction.Model.Scale.Pt)])

/-- The head (last tile the gate). -/
def headCells : List Tile.Construction.Model.Scale.Pt := polyline (Rule.headCorners (-1) 0)

/-- A cell moved by `d` along `x`. -/
def shiftX (d : ℤ) (c : Tile.Construction.Model.Scale.Pt) : Tile.Construction.Model.Scale.Pt :=
    (c.1 + d, c.2.1, c.2.2)

/-- **The keyed route of `L` stations in the leg frame**, in route order:
prefix and east segment at the last station, interior segments at slots `L-1, …, 1`, head. -/
def routeCells (L : ℕ) : List Tile.Construction.Model.Scale.Pt :=
  preCells.map (shiftX (32 * ((L : ℤ) - 1))) ++ (segCells true).map (shiftX (32 * ((L : ℤ) - 1))) ++
    (List.range (L - 1)).reverse.flatMap (fun i : ℕ =>
        (segCells false).map (shiftX (32 * (i : ℤ)))) ++
    headCells.map (shiftX 0)

/-! ## 2. The piece extents (from the corners) -/

theorem pre_box : ∀ c ∈ preCells, InReg 31 32 2 8 0 5 c :=
  region_of_covers (covers_polyline (Rule.tailCorners 31 0 ++
      [((31, 8, 5) : Tile.Construction.Model.Scale.Pt)]))
    (x0 := 31) (x1 := 32) (y0 := 2) (y1 := 8) (z0 := 0) (z1 := 5) (by decide +kernel)

theorem seg_box (east : Bool) : ∀ c ∈ segCells east, InReg (-1) 32 8 19 (-1) 9 c :=
  region_of_covers (covers_polyline (Rule.lowerCorners 31 0 east ++
      [((-1, 8, 5) : Tile.Construction.Model.Scale.Pt)]))
    (x0 := -1) (x1 := 32) (y0 := 8) (y1 := 19) (z0 := -1) (z1 := 9)
    (by cases east <;> decide +kernel)

theorem head_box : ∀ c ∈ headCells, InReg (-3) 1 8 25 (-1) 11 c :=
  region_of_covers (covers_polyline (Rule.headCorners (-1) 0))
    (x0 := -3) (x1 := 1) (y0 := 8) (y1 := 25) (z0 := -1) (z1 := 11) (by decide +kernel)

/-! ## 3. The route box -/

/-- The exact box of a route of `L` stations in the leg frame. -/
def RouteBox (L : ℤ) (c : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * L ∧ 2 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -1 ≤ c.2.2 ∧ c.2.2 ≤ 11

/-- **Every cell of the route of `L ≥ 1` stations lies in `[-3, 32L] × [2, 25] × [-1, 11]`**
in the leg frame. -/
theorem routeCells_tight (L : ℕ) (hL : 1 ≤ L) : ∀ c ∈ routeCells L, RouteBox L c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pre_box e he
        simp only [RouteBox, shiftX]; omega
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := seg_box true e he
        simp only [RouteBox, shiftX]; omega
    · obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
      have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := seg_box false e he
      simp only [RouteBox, shiftX]; omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := head_box e he
    simp only [RouteBox, shiftX]; omega

/-- **The route of a word of `Lz n` symbols lies in the R1 pass box `stdBox n`** of the leg
frame. -/
theorem routeCells_stdBox (n : ℕ) (w : List Bool) (hL : (w.length : ℤ) =
    Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ c ∈ routeCells w.length, Tile.Construction.Chain.Footprint.stdBox n c := by
  have h1 := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
  intro c hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := routeCells_tight w.length (by omega) c hc
  unfold Tile.Construction.Chain.Footprint.stdBox
  omega

end Tile.Construction.Chain.TrvRouteBox

#print axioms Tile.Construction.Chain.TrvRouteBox.pre_box
#print axioms Tile.Construction.Chain.TrvRouteBox.seg_box
#print axioms Tile.Construction.Chain.TrvRouteBox.head_box
#print axioms Tile.Construction.Chain.TrvRouteBox.routeCells_tight
#print axioms Tile.Construction.Chain.TrvRouteBox.routeCells_stdBox
