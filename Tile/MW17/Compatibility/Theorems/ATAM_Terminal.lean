/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Terminal

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_mem_frontier_iff (S : System d Label) (assembly : S.State)
    (p : Geometry.Position d) : Prop :=
    p ∈ S.frontier assembly ↔ ∃ tile, S.CanAttach assembly p tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_mem_tileFrontier_iff (S : System d Label) (assembly : S.State)
    (tile : TileType d (GluePort Label)) (p : Geometry.Position d) : Prop :=
    p ∈ S.tileFrontier assembly tile ↔ S.CanAttach assembly p tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_seed_producible (S : System d Label) : Prop :=
    S.Producible S.seedState
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_terminal_iff_no_canAttach (S : System d Label)
    (assembly : S.State) : Prop :=
    S.Terminal assembly ↔
      ∀ p tile, ¬S.CanAttach assembly p tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_terminal_iff_frontier_eq_empty (S : System d Label)
    (assembly : S.State) : Prop :=
    S.Terminal assembly ↔ S.frontier assembly = ∅
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Terminal.mw17Signature_eq_of_finiteProduces (S : System d Label)
    {before after : S.State} (hterminal : S.Terminal before)
    (hproduces : S.FiniteProduces before after) : Prop := after = before
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Terminal.mw17Signature_eq_of_produces (S : System d Label)
    {before after : S.State} (hterminal : S.Terminal before)
    (hproduces : S.Produces before after) : Prop := after = before
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_tileFrontier_subset_frontier (S : System d Label)
    (assembly : S.State) (tile : TileType d (GluePort Label)) : Prop :=
    S.tileFrontier assembly tile ⊆ S.frontier assembly
end
end Tile.ATAM.System

