/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.GadgetTransport

/-!
# Landing a gadget in a system that merely stocks it

`PlacementRun.land` asks its client to check, placement by placement, that the
ambient system stocks the renamed tile.  A platform's inventory is not built
placement by placement — it is built as a union of whole gadget inventories.
So the condition a platform can actually check is the inclusion of one finite
set in another.

The two are the same condition.  Every tile a run places is an inventory tile
of the gadget, because attaching it required it; and the renamed gadget's
inventory is by definition the exact image of the gadget's.  This file records
that, and restates the landing with the inclusion in front.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System
namespace PlacementRun

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every tile a run places is stocked: attaching it required it. -/
theorem tile_mem_tileSet {S : System d Label} {before finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    placement.tile ∈ S.tileSet := by
  induction run with
  | nil st => simp at hmem
  | @cons before finish head rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact enabled.1
      · exact ih hrest

variable {LabelA LabelB : Type*} [DecidableEq LabelA] [DecidableEq LabelB]

/-- **Landing, with the inventory condition in the form a platform checks.**
The ambient system need only stock the whole renamed gadget. -/
theorem land_of_stock_subset {S : System d LabelA} {T : System d LabelB}
    (rho : SystemRelabeling S T) (v : Position d) {U : System d LabelB}
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) (ambient : U.State)
    (hlaw : U.glue.interactionLaw = T.glue.interactionLaw)
    (htemperature : U.temperature = T.temperature)
    (hstock : T.tileSet ⊆ U.tileSet)
    (hsub : Configuration.IsSubconfiguration
      (Configuration.translate v (rho.relabelState before).1) ambient.1)
    (hvac : ∀ placement ∈ placements,
      Configuration.Vacant ambient.1 (Position.translate v placement.position)) :
    ∃ ambientFinish : U.State,
      U.PlacementRun ambient (placements.map (landedPlacement rho v U)) ambientFinish ∧
        Configuration.IsSubconfiguration
          (Configuration.translate v (rho.relabelState finish).1) ambientFinish.1 :=
  land rho v run ambient hlaw htemperature
    (fun placement hplacement => by
      refine hstock ?_
      rw [rho.tileSet_eq]
      exact Finset.mem_image_of_mem _ (run.tile_mem_tileSet hplacement))
    hsub hvac

end PlacementRun
end System
end ATAM
end Tile
