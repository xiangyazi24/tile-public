/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReceivers
public import Tile.Section4.U4.FrozenFrames

@[expose] public section


/-!
Source-native String images of the FAN structural families. `systemFamily`
retains the two shared BF launchers needed by the local route proof; `ownFamily`
contains only FAN-owned tiles and is the source of the frozen FAN rows.
No global spelling injectivity or equality to the frozen table is assumed.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanString

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralSpelling
open Tile.Section4.U4.FanStructuralCanonicalInventory

/-- The source-native FAN-owned roles, without the two BF launcher tiles. -/
def ownFamily : Family Label := stationFamily.union routeRoleFamily

/-- The local proof stock includes its shared BF launcher receivers. -/
def systemFamily : Family String := canonicalFanFamily.lift spell

theorem stock_systemFamily :
    systemFamily.stock = canonicalFanFamily.stock.image spellTile := by
  rw [systemFamily, Family.stock_lift]
  rfl

theorem mem_systemFamily_iff (t : PhysicalTile 3 String) :
    t ∈ systemFamily.stock ↔
      ∃ s ∈ canonicalFanFamily.stock, spellTile s = t := by
  rw [stock_systemFamily]
  exact Finset.mem_image

theorem own_stock_union_launchers :
    canonicalFanFamily.stock = ownFamily.stock ∪ bfLauncherFamily.stock := by
  simp only [canonicalFanFamily, ownFamily, Family.stock_union]

theorem stock_systemFamily_union :
    systemFamily.stock =
      ownFamily.stock.image spellTile ∪ bfLauncherFamily.stock.image spellTile := by
  rw [stock_systemFamily, own_stock_union_launchers, Finset.image_union]

/-- Rename source-side namespaces before the physical outer frame. -/
def sideSpell (side : Fin 4) (s : String) : String :=
  (s.replace "FAN0" ("FAN" ++ toString side.val)).replace
    "BF0" ("BF" ++ toString side.val)

def labelName (side : Fin 4) (g : Label) : String := sideSpell side (spell g)

def sourceFamily (side : Fin 4) : Family String := ownFamily.lift (labelName side)

def outerFrame (side : Fin 4) : Fin 4 :=
  ⟨(4 - side.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Both parities of the FAN-owned source stock at physical side `side`. -/
def family (side : Fin 4) : Family String :=
  FrozenFrames.family (outerFrame side) (sourceFamily side)

theorem stock_sourceFamily (side : Fin 4) :
    (sourceFamily side).stock =
      ownFamily.stock.image (Tile.ATAM.GlueLift.liftTile (labelName side)) :=
  Family.stock_lift _ _

theorem mem_sourceFamily_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sourceFamily side).stock ↔
      ∃ s ∈ ownFamily.stock,
        Tile.ATAM.GlueLift.liftTile (labelName side) s = t := by
  rw [stock_sourceFamily]
  exact Finset.mem_image

theorem stock_family (side : Fin 4) :
    (family side).stock =
      (sourceFamily side).stock.image (FrozenFrames.tile (outerFrame side)) :=
  FrozenFrames.stock_family _ _

theorem mem_family_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family side).stock ↔
      ∃ s ∈ (sourceFamily side).stock,
        FrozenFrames.tile (outerFrame side) s = t := by
  rw [stock_family]
  exact Finset.mem_image

#print axioms stock_systemFamily
#print axioms mem_systemFamily_iff
#print axioms own_stock_union_launchers
#print axioms stock_systemFamily_union
#print axioms stock_sourceFamily
#print axioms mem_sourceFamily_iff
#print axioms stock_family
#print axioms mem_family_iff

end Tile.Section4.U4.FanString
