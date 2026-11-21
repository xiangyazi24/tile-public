/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Assembly

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def IsAssembly.mw17Signature_nonempty {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (h : IsAssembly c) : Prop :=
    c.support.Nonempty
end
end Tile.ATAM

namespace Tile.ATAM
section

def IsAssembly.mw17Signature_connected {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (h : IsAssembly c) : Prop :=
    Geometry.ConnectedWithin Geometry.Adjacent c.support
end
end Tile.ATAM

namespace Tile.ATAM
section

def IsAssembly.mw17Signature_place_of_occupied_neighbor {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (hc : IsAssembly c)
    (p : Geometry.Position d) (tile : α) (e : Geometry.Direction d)
    (hneighbor : Geometry.Position.translate e.step p ∈ c.support) : Prop :=
    IsAssembly (c.place p tile)
end
end Tile.ATAM

