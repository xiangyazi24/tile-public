/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Grid

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Geometry.Adjacent
section

def mw17Signature_of_step {d : ℕ} (p : Position d) (e : Direction d) : Prop :=
    Adjacent p (Position.translate e.step p)
end
end Tile.Geometry.Adjacent

namespace Tile.Geometry.Adjacent
section

def mw17Signature_not_self {d : ℕ} (p : Position d) : Prop := ¬Adjacent p p
end
end Tile.Geometry.Adjacent

namespace Tile.Geometry.Adjacent
section

def mw17Signature_ne {d : ℕ} {p q : Position d} (h : Adjacent p q) : Prop := p ≠ q
end
end Tile.Geometry.Adjacent

namespace Tile.Geometry.Adjacent
section

def mw17Signature_symm {d : ℕ} {p q : Position d} (h : Adjacent p q) : Prop := Adjacent q p
end
end Tile.Geometry.Adjacent

namespace Tile.Geometry.Adjacent
section

def mw17Signature_translate {d : ℕ} (v : Position d) {p q : Position d}
    (h : Adjacent p q) : Prop :=
    Adjacent (Position.translate v p) (Position.translate v q)
end
end Tile.Geometry.Adjacent

namespace Tile.Geometry.Adjacent
section

def mw17Signature_translate_iff {d : ℕ} (v p q : Position d) : Prop :=
    Adjacent (Position.translate v p) (Position.translate v q) ↔ Adjacent p q
end
end Tile.Geometry.Adjacent

namespace Tile.Geometry.Adjacent
section

def mw17Signature_direction_unique {d : ℕ} {p q : Position d} {e f : Direction d}
    (he : q = Position.translate e.step p)
    (hf : q = Position.translate f.step p) : Prop := e = f
end
end Tile.Geometry.Adjacent

namespace Tile.Geometry.Adjacent
section

def mw17Signature_existsUnique_direction {d : ℕ} {p q : Position d}
    (h : Adjacent p q) : Prop :=
    ∃! e : Direction d, q = Position.translate e.step p
end
end Tile.Geometry.Adjacent

