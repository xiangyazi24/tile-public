/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Window

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Geometry.Window
section

def mw17Signature_translate_apply {d : ℕ} (v : Position d) (w : Window d)
    (p : Position d) : Prop := w.translate v (Position.translate v p) = w p
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_mem_boundary {d : ℕ} (w : Window d) (f : Face d) : Prop :=
    f ∈ w.boundary ↔ w f.cell ≠ w f.neighbor
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_mate_mem_boundary_iff {d : ℕ} (w : Window d) (f : Face d) : Prop :=
    f.mate ∈ w.boundary ↔ f ∈ w.boundary
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_translate_face_mem_boundary_iff {d : ℕ} (v : Position d)
    (w : Window d) (f : Face d) : Prop :=
    f.translate v ∈ (w.translate v).boundary ↔ f ∈ w.boundary
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_boundary_translate {d : ℕ} (v : Position d) (w : Window d) : Prop :=
    (w.translate v).boundary = Face.translate v '' w.boundary
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_translate_neg {d : ℕ} (v : Position d) (w : Window d) : Prop :=
    (w.translate v).translate (-v) = w
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_translate_neg_left {d : ℕ} (v : Position d) (w : Window d) : Prop :=
    (w.translate (-v)).translate v = w
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_shore_complement {d : ℕ} (w : Window d) (p : Position d) : Prop :=
    p ∈ w.shore false ↔ p ∉ w.shore true
end
end Tile.Geometry.Window

namespace Tile.Geometry.Window
section

def mw17Signature_adjacent_crosses_iff {d : ℕ} (w : Window d) {p q : Position d}
    (h : Adjacent p q) : Prop :=
    w p ≠ w q ↔ ∃! f : Face d,
      f.cell = p ∧ f.neighbor = q ∧ f ∈ w.boundary
end
end Tile.Geometry.Window

