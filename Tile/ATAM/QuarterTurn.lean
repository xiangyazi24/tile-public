/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.QuarterTurn
public import Tile.ATAM.LocalAttachment

@[expose] public section


/-!
# Rotating fixed-orientation three-dimensional tile assemblies

Rotating only a gadget's coordinates is unsound in the aTAM because a tile
type is a fixed function on oriented faces.  This module rotates the tile face
function and the occupied coordinates together, then proves preservation of
bond strength, directional contribution, total attachment strength, and the
local enabledness predicate.

These theorems are independent of any Section 4 inventory.  A four-sided
construction may instantiate them with each quarter-turn orbit of its finite
role family.
-/

namespace Tile
namespace ATAM

open Geometry

variable {PortState : Type*}

/-- Rotate a fixed-orientation tile by precomposing its face function with the
inverse direction rotation.  Thus the rotated image of an original face keeps
exactly the original port value. -/
def rotateTile (q : QuarterTurn) (tile : TileType 3 PortState) :
    TileType 3 PortState := fun direction =>
  tile (q.inverse.rotateDirection direction)

/-- A rotated tile read on a rotated face returns the original face value. -/
@[simp]
theorem rotateTile_apply_rotate (q : QuarterTurn)
    (tile : TileType 3 PortState) (direction : Direction 3) :
    rotateTile q tile (q.rotateDirection direction) = tile direction := by
  simp [rotateTile]

/-- Rotating a tile and then applying the inverse rotation recovers the tile. -/
@[simp]
theorem rotateTile_inverse (q : QuarterTurn) (tile : TileType 3 PortState) :
    rotateTile q.inverse (rotateTile q tile) = tile := by
  funext direction
  simp [rotateTile]

/-- Rotation is injective on fixed-orientation tile types. -/
theorem rotateTile_injective (q : QuarterTurn) :
    Function.Injective (@rotateTile PortState q) := by
  intro tile neighbor h
  have h' := congrArg (rotateTile q.inverse) h
  simpa using h'

/-- Rotate both the occupied coordinates and every fixed-orientation tile in a
raw assembly. -/
def rotateRawAssembly (q : QuarterTurn) (assembly : RawAssembly 3 PortState) :
    RawAssembly 3 PortState := fun p =>
  (assembly (q.inverse.rotatePosition p)).map (rotateTile q)

/-- Looking up a rotated source cell gives the rotated source tile. -/
@[simp]
theorem rotateRawAssembly_apply_rotate (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) (p : Position 3) :
    rotateRawAssembly q assembly (q.rotatePosition p) =
      (assembly p).map (rotateTile q) := by
  simp [rotateRawAssembly]

/-- Rotating an assembly and then rotating back recovers every occupied cell
and its original fixed-orientation tile. -/
@[simp]
theorem rotateRawAssembly_inverse (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) :
    rotateRawAssembly q.inverse (rotateRawAssembly q assembly) = assembly := by
  funext p
  simp [rotateRawAssembly, Option.map_map, Function.comp_def]

/-- Pointwise subconfiguration extension is preserved by simultaneous
coordinate-and-tile rotation. -/
theorem rotateRawAssembly_mono (q : QuarterTurn)
    {small large : RawAssembly 3 PortState}
    (hsub : Configuration.IsSubconfiguration small large) :
    Configuration.IsSubconfiguration (rotateRawAssembly q small)
      (rotateRawAssembly q large) := by
  intro p tile htile
  unfold rotateRawAssembly at htile ⊢
  cases hsmall : small (q.inverse.rotatePosition p) with
  | none => simp [hsmall] at htile
  | some sourceTile =>
      have hlarge : large (q.inverse.rotatePosition p) = some sourceTile :=
        hsub _ sourceTile hsmall
      simp [hsmall, hlarge] at htile ⊢
      exact htile

/-! ## Local physics covariance -/

/-- Simultaneously rotating two fixed-orientation tiles and their common face
preserves the physical bond strength exactly. -/
theorem bondStrength_rotate (law : Model.InteractionLaw PortState)
    (q : QuarterTurn) (tile neighbor : TileType 3 PortState)
    (direction : Direction 3) :
    bondStrength law (rotateTile q tile) (rotateTile q neighbor)
        (q.rotateDirection direction) =
      bondStrength law tile neighbor direction := by
  unfold bondStrength
  rw [rotateTile_apply_rotate]
  rw [← q.rotateDirection_opposite direction]
  rw [rotateTile_apply_rotate]

/-- One directional attachment contribution is unchanged by simultaneous
rotation of the assembly, candidate, position, tile, and face. -/
theorem contribution_rotate (law : Model.InteractionLaw PortState)
    (q : QuarterTurn) (assembly : RawAssembly 3 PortState)
    (p : Position 3) (tile : TileType 3 PortState)
    (direction : Direction 3) :
    contribution law (rotateRawAssembly q assembly) (q.rotatePosition p)
        (rotateTile q tile) (q.rotateDirection direction) =
      contribution law assembly p tile direction := by
  unfold contribution
  rw [← q.rotate_step p direction]
  rw [rotateRawAssembly_apply_rotate]
  cases hneighbor : assembly (Position.translate direction.step p) with
  | none => rfl
  | some neighbor =>
      simp only [Option.map_some]
      exact bondStrength_rotate law q tile neighbor direction

/-- The sum of all six directional contributions is rotation-invariant.  The
proof reindexes the finite sum through the explicit direction equivalence. -/
theorem attachmentStrength_rotate (law : Model.InteractionLaw PortState)
    (q : QuarterTurn) (assembly : RawAssembly 3 PortState)
    (p : Position 3) (tile : TileType 3 PortState) :
    attachmentStrength law (rotateRawAssembly q assembly)
        (q.rotatePosition p) (rotateTile q tile) =
      attachmentStrength law assembly p tile := by
  unfold attachmentStrength
  exact (Fintype.sum_equiv q.directionEquiv
    (fun direction => contribution law assembly p tile direction)
    (fun direction => contribution law (rotateRawAssembly q assembly)
      (q.rotatePosition p) (rotateTile q tile) direction)
    (fun direction => (contribution_rotate law q assembly p tile direction).symm)).symm

/-- Vacancy at a cell is exactly invariant under simultaneous rotation. -/
theorem vacant_rotate_iff (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) (p : Position 3) :
    Configuration.Vacant (rotateRawAssembly q assembly) (q.rotatePosition p) ↔
      Configuration.Vacant assembly p := by
  unfold Configuration.Vacant
  rw [rotateRawAssembly_apply_rotate]
  simp

/-- The complete local threshold attachment test is rotation-invariant.  This
is the transport needed to reuse one rigorously checked superside gadget on all
four sides of a three-dimensional macroblock. -/
theorem enabledAt_rotate_iff (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (q : QuarterTurn)
    (assembly : RawAssembly 3 PortState) (p : Position 3)
    (tile : TileType 3 PortState) :
    EnabledAt temperature law (rotateRawAssembly q assembly)
        (q.rotatePosition p) (rotateTile q tile) ↔
      EnabledAt temperature law assembly p tile := by
  unfold EnabledAt
  rw [vacant_rotate_iff, attachmentStrength_rotate]

end ATAM
end Tile
