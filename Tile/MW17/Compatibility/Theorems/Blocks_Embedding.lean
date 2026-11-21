/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Embedding

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_project_embed_apply (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position targetDim) : Prop :=
    e.project (e.embed p) = p
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_embed_injective (e : SliceEmbedding targetDim simulatorDim) : Prop :=
    Function.Injective e.embed
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_onSlice_embed (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position targetDim) : Prop :=
    e.OnSlice (e.embed p)
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_onSlice_iff_mem_range (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position simulatorDim) : Prop :=
    e.OnSlice p ↔ p ∈ Set.range e.embed
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_project_injective_onSlice (e : SliceEmbedding targetDim simulatorDim)
    {p q : Geometry.Position simulatorDim}
    (hp : e.OnSlice p) (hq : e.OnSlice q)
    (hproject : e.project p = e.project q) : Prop := p = q
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_embed_translate (e : SliceEmbedding targetDim simulatorDim)
    (v p : Geometry.Position targetDim) : Prop :=
    e.embed (Geometry.Position.translate v p) =
      Geometry.Position.translate (e.embed v) (e.embed p)
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_project_translate (e : SliceEmbedding targetDim simulatorDim)
    (v p : Geometry.Position simulatorDim) : Prop :=
    e.project (Geometry.Position.translate v p) =
      Geometry.Position.translate (e.project v) (e.project p)
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_onSlice_translate (e : SliceEmbedding targetDim simulatorDim)
    (v : Geometry.Position targetDim) {p : Geometry.Position simulatorDim}
    (hp : e.OnSlice p) : Prop :=
    e.OnSlice (Geometry.Position.translate (e.embed v) p)
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_sameDimension_embed (d : ℕ) (p : Geometry.Position d) : Prop :=
    (sameDimension d).embed p = p
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_sameDimension_project (d : ℕ) (p : Geometry.Position d) : Prop :=
    (sameDimension d).project p = p
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_sameDimension_onSlice (d : ℕ) (p : Geometry.Position d) : Prop :=
    (sameDimension d).OnSlice p
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_plane2In3_embed (p : Geometry.Position 2) : Prop :=
    plane2In3.embed p = ![p 0, p 1, 0]
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_plane2In3_project (p : Geometry.Position 3) : Prop :=
    plane2In3.project p = ![p 0, p 1]
end
end Tile.Blocks.SliceEmbedding

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}

def mw17Signature_plane2In3_onSlice_iff (p : Geometry.Position 3) : Prop :=
    plane2In3.OnSlice p ↔ p 2 = 0
end
end Tile.Blocks.SliceEmbedding

