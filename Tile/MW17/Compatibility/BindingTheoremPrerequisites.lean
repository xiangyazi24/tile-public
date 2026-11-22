/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_Binding

set_option autoImplicit false

#literal_signature_receipt Tile.ATAM.Bonded.symm Tile.ATAM.Bonded.mw17Signature_symm as
    MW17.Compatibility.TheoremPrerequisites.bonded_symm_type
#literal_signature_receipt Tile.ATAM.Bonded.adjacent Tile.ATAM.Bonded.mw17Signature_adjacent as
    MW17.Compatibility.TheoremPrerequisites.bonded_adjacent_type
#print axioms MW17.Compatibility.TheoremPrerequisites.bonded_symm_type
#print axioms MW17.Compatibility.TheoremPrerequisites.bonded_adjacent_type
