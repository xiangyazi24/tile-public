/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.Envelope

@[expose] public section


/-!
# Clean-map eliminators for the Figure-4 geometry

These theorems bridge two independently proved layers:

* `Witness.T18.Envelope` classifies the represented target support by exact
  coordinates;
* `Blocks.MapsCleanlyTo` permits simulator occupancy only in the represented
  block or one full-grid face away (apart from the literal origin-only case).

The resulting empty macroblocks are conclusions.  They are not visual axioms
and are not assumptions of the later double-window theorem.
-/

namespace Tile
namespace Negative

open Witness.T18

variable {scale : ℕ+} {SimulatorTile : Type*}
  {simulator : Configuration (Geometry.Position 2) SimulatorTile}

private theorem point_ne_origin_of_x_ge_two {x y : ℤ} (hx : 2 ≤ x) :
    point x y ≠ (Geometry.Position.origin : Geometry.Position 2) := by
  intro horigin
  have hcoordinates := point_eq_origin.mp horigin
  omega

/-- E1: every simulator macroblock in the one-row-high central moat, with one
clear column on each side, is empty. -/
theorem figure4InteriorMoat_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale (Blocks.SliceEmbedding.sameDimension 2)
      simulator (shapeAssembly shape))
    {x y : ℤ} (hwest : 2 ≤ x) (heast : x ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ y) (htop : y ≤ 1) :
    ¬Blocks.OccupiedBlock scale simulator (point x y) := by
  apply hclean.not_occupiedBlock_of_forall_not_withinOneFace
    (point_ne_origin_of_x_ge_two hwest)
  intro q hq
  simpa only [Blocks.SliceEmbedding.sameDimension_embed] using
    hshape.no_target_neighbor_interiorMoat hwest heast hbottom htop q hq

/-- E5/E6: starting two columns beyond the possible finger/keystone column,
all simulator macroblocks are empty. -/
theorem figure4FarEast_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale (Blocks.SliceEmbedding.sameDimension 2)
      simulator (shapeAssembly shape))
    {x y : ℤ} (heast : (repeats : ℤ) + 3 ≤ x) :
    ¬Blocks.OccupiedBlock scale simulator (point x y) := by
  have hwest : 2 ≤ x := by omega
  apply hclean.not_occupiedBlock_of_forall_not_withinOneFace
    (point_ne_origin_of_x_ge_two hwest)
  intro q hq
  simpa only [Blocks.SliceEmbedding.sameDimension_embed] using
    hshape.no_target_neighbor_farEast heast q hq

/-- Northern half of E7. -/
theorem figure4FarNorth_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale (Blocks.SliceEmbedding.sameDimension 2)
      simulator (shapeAssembly shape))
    {x y : ℤ} (hx : x ≠ 0) (hnorth : 5 ≤ y) :
    ¬Blocks.OccupiedBlock scale simulator (point x y) := by
  apply hclean.not_occupiedBlock_of_forall_not_withinOneFace
  · intro horigin
    exact hx (point_eq_origin.mp horigin).1
  · intro q hq
    simpa only [Blocks.SliceEmbedding.sameDimension_embed] using
      hshape.no_target_neighbor_farNorth hnorth q hq

/-- Southern half of E7. -/
theorem figure4FarSouth_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale (Blocks.SliceEmbedding.sameDimension 2)
      simulator (shapeAssembly shape))
    {x y : ℤ} (hx : x ≠ 0) (hsouth : y ≤ -5) :
    ¬Blocks.OccupiedBlock scale simulator (point x y) := by
  apply hclean.not_occupiedBlock_of_forall_not_withinOneFace
  · intro horigin
    exact hx (point_eq_origin.mp horigin).1
  · intro q hq
    simpa only [Blocks.SliceEmbedding.sameDimension_embed] using
      hshape.no_target_neighbor_farSouth hsouth q hq

end Negative
end Tile
