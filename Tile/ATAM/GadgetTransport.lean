/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.AmbientReplay
public import Tile.ATAM.TranslateRun
public import Tile.ATAM.FiniteRunRelabeling

@[expose] public section


/-!
# Landing a gadget's chronology in the system that has to contain it

A tile-level gadget in this development is always built in the smallest system
that can carry it: its own glue alphabet, its own seed, its own local frame.
The system that has to exhibit it is none of those.  It speaks a larger
alphabet, its cells sit somewhere else entirely, and by the time the gadget is
supposed to run there is already an assembly all around it.

Three transports answer those three differences, and all three are already
exact:

* `SystemRelabeling` renames the alphabet, with `relabel` carrying the
  chronology;
* `PlacementRun.translate` moves the frame;
* `PlacementRun.replayAcross` replays the list inside an ambient assembly of a
  system that merely stocks the tiles.

`PlacementRun.land` is the three composed, so a gadget's client states its
hypotheses once.  `landedPlacement` is what the composition does to one
placement: rename its tile, move its cell, and read the result in the ambient
system.

The hypotheses are exactly the union of the three transports' own, with nothing
added: the ambient physics and temperature agree with the renamed gadget's, the
ambient system stocks every renamed tile, the moved gadget start is contained in
the ambient assembly, and every moved cell is still free there.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System
namespace PlacementRun

open Tile.Geometry
open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {LabelA LabelB : Type*} [DecidableEq LabelA] [DecidableEq LabelB]

/-- One gadget placement, renamed, moved, and read in the ambient system. -/
def landedPlacement {S : System d LabelA} {T : System d LabelB}
    (rho : SystemRelabeling S T) (v : Position d) (U : System d LabelB)
    (placement : S.Placement) : U.Placement where
  position := Position.translate v placement.position
  tile := rho.relabelTile placement.tile

@[simp]
theorem landedPlacement_position {S : System d LabelA} {T : System d LabelB}
    (rho : SystemRelabeling S T) (v : Position d) (U : System d LabelB)
    (placement : S.Placement) :
    (landedPlacement rho v U placement).position
      = Position.translate v placement.position := rfl

@[simp]
theorem landedPlacement_tile {S : System d LabelA} {T : System d LabelB}
    (rho : SystemRelabeling S T) (v : Position d) (U : System d LabelB)
    (placement : S.Placement) :
    (landedPlacement rho v U placement).tile
      = rho.relabelTile placement.tile := rfl

/-- **A gadget's chronology, landed.** -/
theorem land {S : System d LabelA} {T : System d LabelB}
    (rho : SystemRelabeling S T) (v : Position d) {U : System d LabelB}
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    (ambient : U.State)
    (hlaw : U.glue.interactionLaw = T.glue.interactionLaw)
    (htemperature : U.temperature = T.temperature)
    (hstock : ∀ placement ∈ placements,
      rho.relabelTile placement.tile ∈ U.tileSet)
    (hsub : Configuration.IsSubconfiguration
      (Configuration.translate v (rho.relabelState before).1) ambient.1)
    (hvac : ∀ placement ∈ placements,
      Configuration.Vacant ambient.1 (Position.translate v placement.position)) :
    ∃ ambientFinish : U.State,
      U.PlacementRun ambient (placements.map (landedPlacement rho v U))
          ambientFinish ∧
        Configuration.IsSubconfiguration
          (Configuration.translate v (rho.relabelState finish).1)
          ambientFinish.1 := by
  have hrelabelled := PlacementRun.relabel rho run
  have hmoved := PlacementRun.translate (S := T) v hrelabelled
  obtain ⟨ambientFinish, hrun, hfinal⟩ :=
    PlacementRun.replayAcross hmoved ambient hlaw htemperature
      (by
        intro placement hplacement
        obtain ⟨middle, hmiddle, rfl⟩ := List.mem_map.mp hplacement
        obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hmiddle
        exact hstock source hsource)
      hsub
      (by
        intro placement hplacement
        obtain ⟨middle, hmiddle, rfl⟩ := List.mem_map.mp hplacement
        obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hmiddle
        exact hvac source hsource)
  refine ⟨ambientFinish, ?_, hfinal⟩
  have hlist : ((placements.map rho.relabelPlacement).map
        (translatePlacement v T)).map (replayPlacement U)
      = placements.map (landedPlacement rho v U) := by
    simp only [List.map_map]
    rfl
  rwa [hlist] at hrun

end PlacementRun
end System
end ATAM
end Tile

namespace Tile.ATAM.System.PlacementRun
#check landedPlacement
#check land
end Tile.ATAM.System.PlacementRun
