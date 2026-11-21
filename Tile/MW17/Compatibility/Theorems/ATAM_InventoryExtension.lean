/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.InventoryExtension

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_extendInventory_glue (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) : Prop :=
    (S.extendInventory added).glue = S.glue
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_extendInventory_tileSet (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) : Prop :=
    (S.extendInventory added).tileSet = S.tileSet ∪ added
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_extendInventory_seed (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) : Prop :=
    (S.extendInventory added).seed = S.seed
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_extendInventory_temperature (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) : Prop :=
    (S.extendInventory added).temperature = S.temperature
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_liftState_val (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (before : S.State) : Prop :=
    (S.liftState added before).1 = before.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_canAttach_lift (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (enabled : S.CanAttach before position tile) : Prop :=
    (S.extendInventory added).CanAttach
      (S.liftState added before) position tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_liftState_attachState (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (enabled : S.CanAttach before position tile) : Prop :=
    S.liftState added
        (S.attachState before position tile enabled) =
      (S.extendInventory added).attachState
        (S.liftState added before) position tile
        (S.canAttach_lift added enabled)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_liftPlacement_position (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (placement : S.Placement) : Prop :=
    (S.liftPlacement added placement).position = placement.position
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_liftPlacement_tile (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (placement : S.Placement) : Prop :=
    (S.liftPlacement added placement).tile = placement.tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_liftInventory (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) : Prop :=
    (S.extendInventory added).PlacementRun
      (S.liftState added before)
      (placements.map (S.liftPlacement added))
      (S.liftState added finish)
end
end Tile.ATAM.System.PlacementRun

