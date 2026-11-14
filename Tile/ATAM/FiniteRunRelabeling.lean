/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.SystemRelabeling

@[expose] public section


/-!
# Relabeling explicit finite placement runs

`SystemRelabeling` already transports legal states and one-step production.
This module retains the stronger chronological witness: every placement is
relabelled facewise, the dependent attachment state commutes with relabelling,
and a complete `PlacementRun` maps to the corresponding placement list.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

universe u v

namespace SystemRelabeling

variable {d : ℕ}
  {LabelA : Type u} {LabelB : Type v}
  [DecidableEq LabelA] [DecidableEq LabelB]
  {S : System d LabelA} {T : System d LabelB}

/-- Relabel one chronological placement without changing its position. -/
def relabelPlacement (rho : SystemRelabeling S T)
    (placement : S.Placement) : T.Placement where
  position := placement.position
  tile := rho.relabelTile placement.tile

@[simp]
theorem relabelPlacement_position (rho : SystemRelabeling S T)
    (placement : S.Placement) :
    (rho.relabelPlacement placement).position = placement.position := rfl

@[simp]
theorem relabelPlacement_tile (rho : SystemRelabeling S T)
    (placement : S.Placement) :
    (rho.relabelPlacement placement).tile = rho.relabelTile placement.tile := rfl

/-- A legal attachment remains legal after exact system relabeling. -/
theorem canAttach_relabelState (rho : SystemRelabeling S T)
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)}
    (enabled : S.CanAttach before position tile) :
    T.CanAttach (rho.relabelState before) position (rho.relabelTile tile) := by
  refine ⟨?_, ?_⟩
  · rw [rho.tileSet_eq]
    exact Finset.mem_image_of_mem _ enabled.1
  · exact rho.enabledAt_relabelAssembly before.2.1
      (S.facesUsed_of_mem_tileSet enabled.1) enabled.2

/-- Relabeling commutes with the legal state produced by one attachment. -/
theorem relabelState_attachState (rho : SystemRelabeling S T)
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)}
    (enabled : S.CanAttach before position tile) :
    rho.relabelState (S.attachState before position tile enabled) =
      T.attachState (rho.relabelState before) position (rho.relabelTile tile)
        (rho.canAttach_relabelState enabled) := by
  apply Subtype.ext
  rw [relabelState_val, S.attachState_val, rho.relabelAssembly_place,
    T.attachState_val]
  rfl

end SystemRelabeling

namespace System
namespace PlacementRun

variable {d : ℕ}
  {LabelA : Type u} {LabelB : Type v}
  [DecidableEq LabelA] [DecidableEq LabelB]
  {S : System d LabelA} {T : System d LabelB}

/-- Relabel an explicit chronological run placement by placement. -/
theorem relabel (rho : SystemRelabeling S T)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    T.PlacementRun
      (rho.relabelState before)
      (placements.map rho.relabelPlacement)
      (rho.relabelState finish) := by
  induction run with
  | nil =>
      exact PlacementRun.nil _
  | @cons before finish placement rest enabled tail ih =>
      simp only [List.map_cons]
      let relabeledEnabled :
          T.CanAttach
            (rho.relabelState before)
            (rho.relabelPlacement placement).position
            (rho.relabelPlacement placement).tile := by
        simpa using rho.canAttach_relabelState enabled
      apply PlacementRun.cons relabeledEnabled
      rw [show
        T.attachState
            (rho.relabelState before)
            (rho.relabelPlacement placement).position
            (rho.relabelPlacement placement).tile relabeledEnabled =
          rho.relabelState
            (S.attachState before placement.position placement.tile enabled) by
        have hproof :
            relabeledEnabled = rho.canAttach_relabelState enabled :=
          Subsingleton.elim _ _
        subst relabeledEnabled
        exact (rho.relabelState_attachState enabled).symm]
      exact ih

end PlacementRun
end System

end ATAM
end Tile

#check Tile.ATAM.SystemRelabeling.relabelPlacement
#check Tile.ATAM.SystemRelabeling.canAttach_relabelState
#check Tile.ATAM.SystemRelabeling.relabelState_attachState
#check Tile.ATAM.System.PlacementRun.relabel

#print axioms Tile.ATAM.SystemRelabeling.canAttach_relabelState
#print axioms Tile.ATAM.System.PlacementRun.relabel
