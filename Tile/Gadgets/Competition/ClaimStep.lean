/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Frame
import Tile.Gadgets.Primitives.CounterProbe.Inventory
import Tile.ATAM.LocalAttachment

/-!
# The canonical counter's tip-to-centre attachment

These are the existing Inventory roles, not the separate paper competition
fixture's side-tagged tiles. The geometric plan alone does not assign them:
the theorem explicitly requires the actual tip tile to be present. It proves
the temperature-one local attachment test, without assuming legal production
of that tip or a common-system inventory and state certificate.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.ClaimStep

open Tile.Geometry Tile.ATAM
open Tile.Gadgets.CounterProbe

/-- Inventory's terminal stem role: stemStep outward, claimEnter inward.
Source: CounterProbe/Inventory.lean, Role.tipTile and its declared face table. -/
def tipTile : TileType 3 (GluePort Inventory.Glue) := Inventory.roleTile .tipTile

/-- Inventory's centre claim role, receiving claimEnter on its outward face.
Source: CounterProbe/Inventory.lean, Role.claimTile and its declared face table. -/
def centreTile : TileType 3 (GluePort Inventory.Glue) := Inventory.roleTile .claimTile

/-- Viewed from the proposed centre tile, the north tip is its outward neighbour. -/
theorem centre_outward_tip (L : Layout.Data) :
    Position.translate Inventory.outw.step L.center = L.tip := by
  rw [← L.translate_inward_tip]
  ext i
  fin_cases i <;>
    simp [Position.translate, Inventory.outw, Layout.inward, Direction.step,
      AxisSign.coefficient]

/-- The existing two fixed tile types make an exact strength-one claim bond. -/
theorem tip_centre_bond :
    bondStrength Inventory.physics.interactionLaw centreTile tipTile Inventory.outw = 1 := by
  decide

/-- A correct occupied tip and vacant centre suffice for the actual local
attachment predicate, under the counter inventory's temperature-one physics. -/
theorem claim_enabled_of_tip (L : Layout.Data)
    (cfg : RawAssembly 3 (GluePort Inventory.Glue))
    (htip : cfg L.tip = some tipTile) (hcentre : cfg L.center = none) :
    EnabledAt 1 Inventory.physics.interactionLaw cfg L.center centreTile := by
  apply (enabledAt_one_iff Inventory.physics.interactionLaw cfg L.center centreTile).mpr
  refine ⟨hcentre, Inventory.outw, ?_⟩
  simp only [SupportingSide, contribution, centre_outward_tip, htip, tip_centre_bond]
  decide

#print axioms centre_outward_tip
#print axioms tip_centre_bond
#print axioms claim_enabled_of_tip

end Tile.Gadgets.Competition.ClaimStep
