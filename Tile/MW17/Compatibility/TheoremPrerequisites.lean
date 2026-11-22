/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_Glue

set_option autoImplicit false

/-! The frozen symmetric-bond signature is a prerequisite of the literal
interaction-law definition's proof field. Its expected proposition comes only
from the literal signature definition, never from applying the native proof. -/
#literal_signature_receipt Tile.ATAM.GluePhysics.bond_symmetric
    Tile.ATAM.GluePhysics.mw17Signature_bond_symmetric as
    MW17.Compatibility.TheoremPrerequisites.bond_symmetric_type
#print axioms MW17.Compatibility.TheoremPrerequisites.bond_symmetric_type
