/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_LocalConsistency

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.ATAM.NoGlueMismatches.place Tile.ATAM.NoGlueMismatches.mw17Signature_place as MW17.Compatibility.TheoremChecks.ATAM_LocalConsistency.ATAM_NoGlueMismatches_place
#print axioms MW17.Compatibility.TheoremChecks.ATAM_LocalConsistency.ATAM_NoGlueMismatches_place

