/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ThreeD.Clean
public import Tile.Negative.ThreeD.Critical

@[expose] public section


/-!
# Joining `z`-confinement to the repaired critical region

`ThreeD/Critical.lean` states the six-block critical region, its eighteen-block
collar and the three-block flagpole column with the macro-height bounded
*inside the predicate*: each carries an explicit `-1 ≤ z ∧ z ≤ 1`.  That is
deliberate — those predicates must be usable for an arbitrary
`RawAssembly 3`, with no cleanliness available.

`ThreeD/Clean.lean` proves the complementary fact for assemblies that *do* map
cleanly onto the two-dimensional target: no macroblock of macro-height `|z| ≥ 2`
can be occupied at all.

This module is the seam between them, and exists so that the two facts are
joined **once**.  Downstream modules classify a cell by its macro-column and
macro-row and then need to conclude membership of the repaired region; without
this seam each of them would separately have to rule out remote heights, and
the six-block repair of the critical predicate would be decorative rather than
load-bearing.  The lemmas below are stated in the "occupied plus coordinates
implies membership" direction that those classifications actually consume.

Nothing here assumes flatness, planarity, or absence of off-slice growth: the
height bound is *derived* from `MapsCleanlyTo` in every case.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM

section Confinement

variable {scale : ℕ+} {column : ℤ} {SimulatorTile TargetTile : Type*}
  {simulator : Configuration (Geometry.Position 3) SimulatorTile}
  {target : Configuration (Geometry.Position 2) TargetTile}

/-- An occupied cell whose macroblock has the right column and macro-row `0`
lies in the repaired six-block critical region.

The macro-height is *not* a hypothesis: cleanliness supplies it.  This is the
form in which a window-override or first-event classification meets the
region — it knows the column and the row, and must not be forced to rediscover
the height bound. -/
theorem inCriticalBox3_of_occupied_of_blockRow_zero
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {p : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator
      (Blocks.blockIndex scale p))
    (hcolumn : Blocks.blockIndex scale p 0 = column - 1 ∨
      Blocks.blockIndex scale p 0 = column)
    (hrow : Blocks.blockIndex scale p 1 = 0) :
    InCriticalBox3 scale column p := by
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  refine ⟨Blocks.blockIndex scale p 2, hlow, hhigh, ?_⟩
  rcases hcolumn with hwest | heast
  · left
    funext i
    fin_cases i <;> simp [hwest, hrow]
  · right
    funext i
    fin_cases i <;> simp [heast, hrow]

/-- The collar version: an occupied cell in the two critical macro-columns whose
macro-row is one of `-1, 0, 1` lies in the eighteen-block collar. -/
theorem inCriticalCollar3_of_occupied_of_blockRow_bounds
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {p : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator
      (Blocks.blockIndex scale p))
    (hcolumn : Blocks.blockIndex scale p 0 = column - 1 ∨
      Blocks.blockIndex scale p 0 = column)
    (hlowRow : -1 ≤ Blocks.blockIndex scale p 1)
    (hhighRow : Blocks.blockIndex scale p 1 ≤ 1) :
    InCriticalCollar3 scale column p := by
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  refine ⟨Blocks.blockIndex scale p 1, Blocks.blockIndex scale p 2,
    hlowRow, hhighRow, hlow, hhigh, ?_⟩
  rcases hcolumn with hwest | heast
  · left
    funext i
    fin_cases i <;> simp [hwest]
  · right
    funext i
    fin_cases i <;> simp [heast]

/-- The flagpole column version.  Used by the first-event case analysis, where
a placement east of the keystone must be recognised as a flagpole event at
*any* legal macro-height rather than only in the drawn plane. -/
theorem inFlagpoleColumn3_of_occupied_of_coords
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {p : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator
      (Blocks.blockIndex scale p))
    (hcolumn : Blocks.blockIndex scale p 0 = column + 1)
    (hrow : Blocks.blockIndex scale p 1 = 0) :
    InFlagpoleColumn3 scale column p := by
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  refine ⟨Blocks.blockIndex scale p 2, hlow, hhigh, ?_⟩
  funext i
  fin_cases i <;> simp [hcolumn, hrow]

/-- Occupancy of *some* macroblock over a given horizontal position forces
occupancy at one of the three legal macro-heights.  This is the form the
flagpole-occupancy predicate `FlagpoleColumnOccupied3` is established in: a
decoded flagpole gives an occupied block whose height is not known a priori. -/
theorem flagpoleColumnOccupied3_of_occupiedBlock
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator b)
    (hcolumn : b 0 = column + 1) (hrow : b 1 = 0) :
    FlagpoleColumnOccupied3 scale column simulator := by
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  refine ⟨b 2, hlow, hhigh, ?_⟩
  have hb : b = ![column + 1, 0, b 2] := by
    funext i
    fin_cases i <;> simp [hcolumn, hrow]
  rwa [← hb]

/-- Contrapositive seam, in the form the window and replay classifications use:
a macroblock at a remote macro-height is empty, so it can be dismissed without
any reference to the critical region at all. -/
theorem not_occupiedBlock_of_blockHeight_remote
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hremote : b 2 < -1 ∨ 1 < b 2) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  intro hoccupied
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  omega

end Confinement

end ThreeD
end Negative
end Tile
