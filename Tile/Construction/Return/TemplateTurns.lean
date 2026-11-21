/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.Stock
public import Tile.Construction.Chain.TemplateBoxes
import all Tile.Construction.Return.Generated

@[expose] public section

/-!
# The winner-return templates as polylines through their turning points

Each of the seven winner-return template pieces (`startT`, `ainFork`, `acontT`, `astopT`,
`binFork`, `bcontT`, `bstopT` of `Tile.Construction.Return.Generated`) is a single axis path, so its
cells are the polyline through its turning points (`startTurns`, …).  `pieces_poly` checks this
once for all seven pieces; it is the only contact with the template data.  Facts about the
cells that a box or another betweenness-closed property expresses then follow from the corners
(`Tile.Construction.Chain.TemplateBoxes.polyline_closed`), with no cell enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.TemplateTurns

open Tile.Construction.Return.Generated (Entry Entry.cell startT ainFork acontT
  astopT binFork bcontT bstopT)
open Tile.Geometry.Segments (Pt polyline)

/-- Turning points of the start route (claim to the A fork). -/
def startTurns : List Pt := [(49, 39, 1), (49, 39, 12), (49, 8, 12), (0, 8, 12)]

/-- Turning points of the A fork. -/
def ainForkTurns : List Pt := [(-1, 8, 12), (-2, 8, 12), (-2, 8, 5), (-1, 8, 5)]

/-- Turning points of the A continuation. -/
def acontTurns : List Pt := [(31, 8, 4), (2, 8, 4), (2, 8, 5), (0, 8, 5), (0, 8, 12)]

/-- Turning points of the A stop. -/
def astopTurns : List Pt := [(-1, 8, 6), (-1, 7, 6), (-2, 7, 6), (-2, 3, 6), (-2, 3, 12)]

/-- Turning points of the B fork. -/
def binForkTurns : List Pt :=
  [(-2, 2, 12), (-2, 2, 11), (1, 2, 11), (1, 4, 11), (1, 4, 1), (0, 4, 1), (0, 4, -1)]

/-- Turning points of the B continuation. -/
def bcontTurns : List Pt := [(0, 20, -1), (0, 17, -1), (-2, 17, -1), (-2, 3, -1), (-2, 3, 12)]

/-- Turning points of the B stop. -/
def bstopTurns : List Pt :=
  [(-1, 4, -1), (-1, 5, -1), (1, 5, -1), (1, 5, 3), (-1, 5, 3), (-1, 2, 3), (-2, 2, 3),
    (-2, -4, 3), (-2, -4, 12)]

/-- **The seven winner-return pieces are the polylines through their turning points.** -/
theorem pieces_poly :
    startT.map Entry.cell = polyline startTurns ∧
    ainFork.map Entry.cell = polyline ainForkTurns ∧
    acontT.map Entry.cell = polyline acontTurns ∧
    astopT.map Entry.cell = polyline astopTurns ∧
    binFork.map Entry.cell = polyline binForkTurns ∧
    bcontT.map Entry.cell = polyline bcontTurns ∧
    bstopT.map Entry.cell = polyline bstopTurns := by
  decide +kernel

theorem startT_poly : startT.map Entry.cell = polyline startTurns := pieces_poly.1
theorem ainFork_poly : ainFork.map Entry.cell = polyline ainForkTurns := pieces_poly.2.1
theorem acontT_poly : acontT.map Entry.cell = polyline acontTurns := pieces_poly.2.2.1
theorem astopT_poly : astopT.map Entry.cell = polyline astopTurns := pieces_poly.2.2.2.1
theorem binFork_poly : binFork.map Entry.cell = polyline binForkTurns := pieces_poly.2.2.2.2.1
theorem bcontT_poly : bcontT.map Entry.cell = polyline bcontTurns := pieces_poly.2.2.2.2.2.1
theorem bstopT_poly : bstopT.map Entry.cell = polyline bstopTurns := pieces_poly.2.2.2.2.2.2

end Tile.Construction.Return.TemplateTurns

#print axioms Tile.Construction.Return.TemplateTurns.pieces_poly
