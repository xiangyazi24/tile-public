/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Manhattan

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Geometry
section

def Adjacent.mw17Signature_manhattanDist_eq_one {d : ℕ} {p q : Position d}
    (h : Adjacent p q) : Prop := manhattanDist p q = 1
end
end Tile.Geometry

namespace Tile.Geometry
section

def mw17Signature_adjacent_of_manhattanDist_eq_one {d : ℕ} {p q : Position d}
    (h : manhattanDist p q = 1) : Prop := Adjacent p q
end
end Tile.Geometry

namespace Tile.Geometry
section

def mw17Signature_adjacent_iff_manhattanDist_eq_one {d : ℕ} (p q : Position d) : Prop :=
    Adjacent p q ↔ manhattanDist p q = 1
end
end Tile.Geometry

