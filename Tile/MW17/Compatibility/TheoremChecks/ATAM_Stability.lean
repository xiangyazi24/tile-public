/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_Stability

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.ATAM.Stable.mono_temperature Tile.ATAM.Stable.mw17Signature_mono_temperature as MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_Stable_mono_temperature
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_Stable_mono_temperature

#literal_signature_receipt Tile.ATAM.stable_zero Tile.ATAM.mw17Signature_stable_zero as MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_stable_zero
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_stable_zero

#literal_signature_receipt Tile.ATAM.CutFace.not_mate Tile.ATAM.CutFace.mw17Signature_not_mate as MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_CutFace_not_mate
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_CutFace_not_mate

#literal_signature_receipt Tile.ATAM.CutHasWeightAtLeast.place Tile.ATAM.CutHasWeightAtLeast.mw17Signature_place as MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_CutHasWeightAtLeast_place
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_CutHasWeightAtLeast_place

#literal_signature_receipt Tile.ATAM.CutHasWeightAtLeast.mono Tile.ATAM.CutHasWeightAtLeast.mw17Signature_mono as MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_CutHasWeightAtLeast_mono
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Stability.ATAM_CutHasWeightAtLeast_mono

