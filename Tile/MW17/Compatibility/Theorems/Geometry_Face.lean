/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Face

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Geometry.Face
section

def mw17Signature_based_cell {d : ℕ} (p : Position d) (e : Direction d) : Prop :=
    (based p e).cell = p
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_based_direction {d : ℕ} (p : Position d) (e : Direction d) : Prop :=
    (based p e).direction = e
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_based_neighbor {d : ℕ} (p : Position d) (e : Direction d) : Prop :=
    (based p e).neighbor = Position.translate e.step p
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_neighbor_apply {d : ℕ} (f : Face d) (i : Fin d) : Prop :=
    f.neighbor i = f.direction.step i + f.cell i
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_mate_cell {d : ℕ} (f : Face d) : Prop := f.mate.cell = f.neighbor
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_mate_direction {d : ℕ} (f : Face d) : Prop :=
    f.mate.direction = f.direction.opposite
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_mate_neighbor {d : ℕ} (f : Face d) : Prop := f.mate.neighbor = f.cell
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_mate_mate {d : ℕ} (f : Face d) : Prop := f.mate.mate = f
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_mate_ne_self {d : ℕ} (f : Face d) : Prop := f.mate ≠ f
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_cell {d : ℕ} (v : Position d) (f : Face d) : Prop :=
    (f.translate v).cell = Position.translate v f.cell
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_direction {d : ℕ} (v : Position d) (f : Face d) : Prop :=
    (f.translate v).direction = f.direction
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_neighbor {d : ℕ} (v : Position d) (f : Face d) : Prop :=
    (f.translate v).neighbor = Position.translate v f.neighbor
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_mate {d : ℕ} (v : Position d) (f : Face d) : Prop :=
    f.mate.translate v = (f.translate v).mate
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_zero {d : ℕ} (f : Face d) : Prop := f.translate 0 = f
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_translate {d : ℕ} (u v : Position d) (f : Face d) : Prop :=
    (f.translate v).translate u = f.translate (u + v)
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_injective {d : ℕ} (v : Position d) : Prop :=
    Function.Injective (translate v)
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_neg {d : ℕ} (v : Position d) (f : Face d) : Prop :=
    (f.translate v).translate (-v) = f
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_translate_neg_left {d : ℕ} (v : Position d) (f : Face d) : Prop :=
    (f.translate (-v)).translate v = f
end
end Tile.Geometry.Face

namespace Tile.Geometry.Face
section

def mw17Signature_existsUnique_between {d : ℕ} {p q : Position d} (h : Adjacent p q) : Prop :=
    ∃! f : Face d, f.cell = p ∧ f.neighbor = q
end
end Tile.Geometry.Face

