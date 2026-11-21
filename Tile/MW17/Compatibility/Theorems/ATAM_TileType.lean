/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.TileType

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def mw17Signature_bondStrength_reverse {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile neighbor : TileType d PortState) (e : Geometry.Direction d) : Prop :=
    bondStrength law neighbor tile e.opposite =
      bondStrength law tile neighbor e
end
end Tile.ATAM

