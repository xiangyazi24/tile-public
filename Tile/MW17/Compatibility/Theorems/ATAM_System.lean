/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.System

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_seed_finitelyProduces_self (S : System d Label) : Prop :=
    S.FiniteProduces S.seedState S.seedState
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_finite_support (S : System d Label)
    {before after : S.State} (hproduces : S.FiniteProduces before after)
    (hbefore : before.1.support.Finite) : Prop := after.1.support.Finite
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_finite_support_of_seed (S : System d Label)
    {after : S.State} (hproduces : S.FiniteProduces S.seedState after) : Prop :=
    after.1.support.Finite
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OneStep.mw17Signature_isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) : Prop :=
    Configuration.IsSubconfiguration before.1 after.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_usesOnly_place {inventory : Finset (TileType d (GluePort Label))}
    {assembly : RawAssembly d (GluePort Label)}
    (huses : UsesOnly inventory assembly) {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (htile : tile ∈ inventory) : Prop :=
    UsesOnly inventory (assembly.place p tile)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_attachState_val (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) : Prop :=
    (S.attachState before p tile h).1 = before.1.place p tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_canAttach_oneStep (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) : Prop :=
    S.OneStep before (S.attachState before p tile h)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OneStep.mw17Signature_exists_canAttach (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) : Prop :=
    ∃ p tile, S.CanAttach before p tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_oneStep_iff_exists_canAttach (S : System d Label)
    (before after : S.State) : Prop :=
    S.OneStep before after ↔
      ∃ p tile, ∃ h : S.CanAttach before p tile,
        after = S.attachState before p tile h
end
end Tile.ATAM.System

