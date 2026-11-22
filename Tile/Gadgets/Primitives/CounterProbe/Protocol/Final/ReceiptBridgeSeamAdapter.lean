/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptBridgeInventory
import Tile.Geometry.QuarterTurn
import Tile.Construction.Orientation

/-!
# Side-separated carrier for the repaired receipt bridge

This adapter tags every receipt-bridge identity by its macroblock side.  It
preserves all bonds within one fixed side and makes every cross-side contact
zero.  It changes labels only; any geometric quarter turn belongs to the
caller that places the corresponding side occurrence.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final
namespace ReceiptBridgeSeamAdapter

open Tile.ATAM

/-- A private copy of every repaired receipt identity for each side. -/
inductive Glue where
  | side (owner : Tile.Construction.Orientation.Side4) (receipt : ReceiptBridgeLabel)
  deriving DecidableEq, Fintype, Repr

/-- Equality physics at the inherited unit strength. -/
def physics : GluePhysics Glue where
  strength := fun _ => 1

/-- Fixed-side label embedding. -/
def relabelGlue (side : Tile.Construction.Orientation.Side4) (receipt : ReceiptBridgeLabel) :
    Glue :=
  .side side receipt

theorem relabelGlue_injective (side : Tile.Construction.Orientation.Side4) :
    Function.Injective (relabelGlue side) := by
  intro first second h
  simpa [relabelGlue] using h

/-- Preserve blankness while relabeling an optional face. -/
def relabelPort (side : Tile.Construction.Orientation.Side4) :
    GluePort ReceiptBridgeLabel → GluePort Glue
  | none => none
  | some receipt => some (relabelGlue side receipt)

/-- Facewise fixed-side relabeling. -/
def relabelTile (side : Tile.Construction.Orientation.Side4)
    (tile : TileType 3 (GluePort ReceiptBridgeLabel)) :
    TileType 3 (GluePort Glue) :=
  fun direction => relabelPort side (tile direction)

/-- Complete side-tagged image of the repaired receipt inventory. -/
noncomputable def tileSet : Finset (TileType 3 (GluePort Glue)) :=
  (Finset.univ : Finset Tile.Construction.Orientation.Side4).biUnion fun side =>
    receiptBridgeTileSet.image (relabelTile side)

/-- Exact alias-safe provenance of the side-tagged receipt inventory. -/
theorem mem_tileSet_iff_exists_local
    (candidate : TileType 3 (GluePort Glue)) :
    candidate ∈ tileSet ↔
      ∃ side : Tile.Construction.Orientation.Side4,
        ∃ receipt ∈ receiptBridgeTileSet,
          relabelTile side receipt = candidate := by
  simp [tileSet, eq_comm]

@[simp]
theorem relabelTile_apply (side : Tile.Construction.Orientation.Side4)
    (tile : TileType 3 (GluePort ReceiptBridgeLabel))
    (direction : Geometry.Direction 3) :
    relabelTile side tile direction = relabelPort side (tile direction) := rfl

/-- Optional-port bonds are preserved exactly within one fixed side. -/
theorem physics_bond_relabelPort (side : Tile.Construction.Orientation.Side4)
    (first second : GluePort ReceiptBridgeLabel) :
    physics.bond (relabelPort side first) (relabelPort side second) =
      receiptBridgePhysics.bond first second := by
  cases first <;> cases second <;>
    simp [relabelPort, relabelGlue, physics, receiptBridgePhysics,
      GluePhysics.bond]

/-- Every repaired receipt bond survives the side tag exactly. -/
theorem bondStrength_relabelTile (side : Tile.Construction.Orientation.Side4)
    (first second : TileType 3 (GluePort ReceiptBridgeLabel))
    (direction : Geometry.Direction 3) :
    bondStrength physics.interactionLaw
        (relabelTile side first) (relabelTile side second) direction =
      bondStrength receiptBridgePhysics.interactionLaw first second direction := by
  change physics.bond
      (relabelPort side (first direction))
      (relabelPort side (second direction.opposite)) =
    receiptBridgePhysics.bond
      (first direction) (second direction.opposite)
  exact physics_bond_relabelPort side _ _

/-- Distinct side tags cannot bind, independently of the local receipt tiles. -/
theorem bondStrength_cross_side_zero
    {firstSide secondSide : Tile.Construction.Orientation.Side4}
    (hne : firstSide ≠ secondSide)
    (first second : TileType 3 (GluePort ReceiptBridgeLabel))
    (direction : Geometry.Direction 3) :
    bondStrength physics.interactionLaw
        (relabelTile firstSide first) (relabelTile secondSide second) direction = 0 := by
  change physics.bond
      (relabelPort firstSide (first direction))
      (relabelPort secondSide (second direction.opposite)) = 0
  cases hfirst : first direction <;>
    cases hsecond : second direction.opposite <;>
      simp [relabelPort, relabelGlue, GluePhysics.bond, hne]

end ReceiptBridgeSeamAdapter
end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
