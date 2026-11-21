/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.LocalConsistency

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def NoGlueMismatches.mw17Signature_place {d : ℕ} {Label : Type*}
    {assembly : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {placed : TileType d (GluePort Label)}
    (hold : NoGlueMismatches assembly)
    (hcontacts : ∀ direction neighbor,
      assembly (Geometry.Position.translate direction.step p) = some neighbor →
        placed direction = neighbor direction.opposite) : Prop :=
    NoGlueMismatches (assembly.place p placed)
end
end Tile.ATAM

