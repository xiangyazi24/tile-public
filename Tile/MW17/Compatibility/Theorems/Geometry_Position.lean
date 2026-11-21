/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Position

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Geometry
section

def Position.mw17Signature_origin_apply {d : ℕ} (i : Fin d) : Prop :=
    (Position.origin : Position d) i = 0
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_apply {d : ℕ} (v p : Position d) (i : Fin d) : Prop :=
    Position.translate v p i = v i + p i
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_origin {d : ℕ} (v : Position d) : Prop :=
    Position.translate v Position.origin = v
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_origin_translate {d : ℕ} (p : Position d) : Prop :=
    Position.translate Position.origin p = p
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_translate {d : ℕ} (u v p : Position d) : Prop :=
    Position.translate u (Position.translate v p) =
      Position.translate (u + v) p
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_commute {d : ℕ} (u v p : Position d) : Prop :=
    Position.translate u (Position.translate v p) =
      Position.translate v (Position.translate u p)
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_neg {d : ℕ} (v p : Position d) : Prop :=
    Position.translate (-v) (Position.translate v p) = p
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_neg_left {d : ℕ} (v p : Position d) : Prop :=
    Position.translate v (Position.translate (-v) p) = p
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_sub_translate {d : ℕ} (v p q : Position d) : Prop :=
    Position.translate v p - Position.translate v q = p - q
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_translate_injective {d : ℕ} (v : Position d) : Prop :=
    Function.Injective (Position.translate v)
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_ne_of_coord {d : ℕ} {p q : Position d} (i : Fin d)
    (h : p i ≠ q i) : Prop := p ≠ q
end
end Tile.Geometry

namespace Tile.Geometry
section

def Position.mw17Signature_exists_coord_ne {d : ℕ} {p q : Position d} (h : p ≠ q) : Prop :=
    ∃ i, p i ≠ q i
end
end Tile.Geometry

