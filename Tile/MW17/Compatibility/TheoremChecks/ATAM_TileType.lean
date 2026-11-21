/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_TileType

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.ATAM.bondStrength_reverse Tile.ATAM.mw17Signature_bondStrength_reverse as MW17.Compatibility.TheoremChecks.ATAM_TileType.ATAM_bondStrength_reverse
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TileType.ATAM_bondStrength_reverse

