/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Content

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Blocks
section

def mw17Signature_extract_apply {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) (r : Offset d scale) : Prop :=
    extract scale c q r = c (cellOf scale q r)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_extract_address {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) : Prop :=
    extract scale c (blockIndex scale p) (offset scale p) = c p
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_extract_mono {d : ℕ} {payload : Type*} (scale : ℕ+)
    {small large : Configuration (Geometry.Position d) payload}
    (hsub : Configuration.IsSubconfiguration small large)
    (q : Geometry.Position d) : Prop :=
    Configuration.IsSubconfiguration (extract scale small q)
      (extract scale large q)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_extract_eq_of_eq_on_cells {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c c' : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d)
    (h : ∀ p ∈ cells scale q, c p = c' p) : Prop :=
    extract scale c q = extract scale c' q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_extract_place_of_blockIndex_ne {d : ℕ} {payload : Type*}
    (scale : ℕ+) (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) (value : payload) (q : Geometry.Position d)
    (hblock : blockIndex scale p ≠ q) : Prop :=
    extract scale (c.place p value) q = extract scale c q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_cellOf_translate_block {d : ℕ} (scale : ℕ+)
    (k q : Geometry.Position d) (r : Offset d scale) : Prop :=
    cellOf scale (Geometry.Position.translate k q) r =
      Geometry.Position.translate (scaleVector scale k) (cellOf scale q r)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_extract_translate_scale {d : ℕ} {payload : Type*}
    (scale : ℕ+) (k q : Geometry.Position d)
    (c : Configuration (Geometry.Position d) payload) : Prop :=
    extract scale (c.translate (scaleVector scale k))
        (Geometry.Position.translate k q) =
      extract scale c q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_extract_support_nonempty_iff {d : ℕ} {payload : Type*}
    (scale : ℕ+) (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) : Prop :=
    (extract scale c q).support.Nonempty ↔
      ∃ p, p ∈ cells scale q ∧ p ∈ c.support
end
end Tile.Blocks

namespace Tile.Configuration.OmegaChain
section

def mw17Signature_extract_eventually_eq_limit
    {d : ℕ} {payload : Type*}
    (chain : Configuration.OmegaChain (Geometry.Position d) payload)
    (scale : ℕ+) (q : Geometry.Position d) : Prop :=
    ∃ N, ∀ n, N ≤ n →
      Blocks.extract scale (chain.state n) q =
        Blocks.extract scale chain.limit q
end
end Tile.Configuration.OmegaChain

