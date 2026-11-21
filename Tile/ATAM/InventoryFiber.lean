/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.System

/-!
# Physical face fibers of a finite tile inventory

Candidate inversion must range over the physical tiles in a system, not over
nominal role constructors.  Distinct roles may define the same face function,
and `System.tileSet` deliberately identifies such aliases.

This module defines the exact physical fiber selected by one face value.  When
an inventory is presented as the image of a finite origin type, the physical
fiber is exactly the image of the corresponding origin fiber.  The statement
does not assume that the origin-to-tile map is injective.
-/

namespace Tile
namespace ATAM

universe u v

variable {d : ℕ} {Label : Type u} [DecidableEq Label]

namespace System

/-- Physical inventory tiles carrying one specified port on one specified face. -/
def faceFiber (S : System d Label) (direction : Geometry.Direction d)
    (port : GluePort Label) : Finset (TileType d (GluePort Label)) :=
  S.tileSet.filter fun tile => tile direction = port

/-- Membership in a physical face fiber records both inventory and face membership. -/
@[simp]
theorem mem_faceFiber_iff (S : System d Label)
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : TileType d (GluePort Label)) :
    tile ∈ S.faceFiber direction port ↔
      tile ∈ S.tileSet ∧ tile direction = port := by
  simp [faceFiber]

/-- Physical inventory tiles exposing one nonblank glue on one specified face. -/
def incomingGlueFiber (S : System d Label)
    (direction : Geometry.Direction d) (glue : Label) :
    Finset (TileType d (GluePort Label)) :=
  S.faceFiber direction (some glue)

/-- Membership in a nonblank incoming fiber is exact physical face equality. -/
@[simp]
theorem mem_incomingGlueFiber_iff (S : System d Label)
    (direction : Geometry.Direction d) (glue : Label)
    (tile : TileType d (GluePort Label)) :
    tile ∈ S.incomingGlueFiber direction glue ↔
      tile ∈ S.tileSet ∧ tile direction = some glue := by
  simp [incomingGlueFiber]

variable {Origin : Type v} [Fintype Origin] [DecidableEq Origin]

/-- Origins whose physical tile carries the requested port on the requested face. -/
def originFaceFiber (tile : Origin → TileType d (GluePort Label))
    (direction : Geometry.Direction d) (port : GluePort Label) :
    Finset Origin :=
  Finset.univ.filter fun origin => tile origin direction = port

omit [DecidableEq Origin] in
/-- Membership in an origin face fiber is the corresponding face-table equation. -/
@[simp]
theorem mem_originFaceFiber_iff
    (tile : Origin → TileType d (GluePort Label))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (origin : Origin) :
    origin ∈ originFaceFiber tile direction port ↔
      tile origin direction = port := by
  simp [originFaceFiber]

/-
If the actual system inventory is exactly the image of a finite origin table,
then every physical face fiber is exactly the image of the matching origin
fiber.  Aliased origins are collapsed by physical tile equality on both sides.
-/
omit [DecidableEq Origin] in
/-- The physical face fiber is the image of its matching origin fiber. -/
theorem faceFiber_eq_image_originFaceFiber
    (S : System d Label) (tile : Origin → TileType d (GluePort Label))
    (htileSet : S.tileSet = Finset.univ.image tile)
    (direction : Geometry.Direction d) (port : GluePort Label) :
    S.faceFiber direction port =
      (originFaceFiber tile direction port).image tile := by
  ext candidate
  constructor
  · intro hcandidate
    rcases (S.mem_faceFiber_iff direction port candidate).mp hcandidate with
      ⟨hinventory, hface⟩
    rw [htileSet] at hinventory
    rcases Finset.mem_image.mp hinventory with ⟨origin, -, horigin⟩
    subst candidate
    exact Finset.mem_image.mpr
      ⟨origin, (mem_originFaceFiber_iff tile direction port origin).mpr hface, rfl⟩
  · intro hcandidate
    rcases Finset.mem_image.mp hcandidate with ⟨origin, horigin, rfl⟩
    apply (S.mem_faceFiber_iff direction port (tile origin)).mpr
    constructor
    · rw [htileSet]
      exact Finset.mem_image.mpr ⟨origin, Finset.mem_univ origin, rfl⟩
    · exact (mem_originFaceFiber_iff tile direction port origin).mp horigin

omit [DecidableEq Origin] in
/-- The nonblank physical incoming fiber is the image of its exact origin fiber. -/
theorem incomingGlueFiber_eq_image_originFaceFiber
    (S : System d Label) (tile : Origin → TileType d (GluePort Label))
    (htileSet : S.tileSet = Finset.univ.image tile)
    (direction : Geometry.Direction d) (glue : Label) :
    S.incomingGlueFiber direction glue =
      (originFaceFiber tile direction (some glue)).image tile :=
  S.faceFiber_eq_image_originFaceFiber tile htileSet direction (some glue)

/-- Origins describing exactly one physical inventory tile. -/
def physicalOriginFiber (tile : Origin → TileType d (GluePort Label))
    (candidate : TileType d (GluePort Label)) : Finset Origin :=
  Finset.univ.filter fun origin => tile origin = candidate

omit [DecidableEq Origin] in
/-- Membership in a physical origin fiber is exact equality of face functions. -/
@[simp]
theorem mem_physicalOriginFiber_iff
    (tile : Origin → TileType d (GluePort Label))
    (candidate : TileType d (GluePort Label)) (origin : Origin) :
    origin ∈ physicalOriginFiber tile candidate ↔
      tile origin = candidate := by
  simp [physicalOriginFiber]

omit [DecidableEq Origin] in
/-- Every tile in an image-presented inventory has a nonempty physical origin fiber. -/
theorem physicalOriginFiber_nonempty_of_mem
    (S : System d Label) (tile : Origin → TileType d (GluePort Label))
    (htileSet : S.tileSet = Finset.univ.image tile)
    {candidate : TileType d (GluePort Label)}
    (hcandidate : candidate ∈ S.tileSet) :
    (physicalOriginFiber tile candidate).Nonempty := by
  rw [htileSet] at hcandidate
  rcases Finset.mem_image.mp hcandidate with ⟨origin, -, horigin⟩
  exact ⟨origin,
    (mem_physicalOriginFiber_iff tile candidate origin).mpr horigin⟩

end System
end ATAM
end Tile
