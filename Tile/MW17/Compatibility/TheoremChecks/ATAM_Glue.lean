/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_Glue

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.ATAM.GluePhysics.bond_none_left Tile.ATAM.GluePhysics.mw17Signature_bond_none_left as MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_none_left
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_none_left

#literal_signature_receipt Tile.ATAM.GluePhysics.bond_none_right Tile.ATAM.GluePhysics.mw17Signature_bond_none_right as MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_none_right
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_none_right

#literal_signature_receipt Tile.ATAM.GluePhysics.bond_same Tile.ATAM.GluePhysics.mw17Signature_bond_same as MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_same
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_same

#literal_signature_receipt Tile.ATAM.GluePhysics.bond_mismatch Tile.ATAM.GluePhysics.mw17Signature_bond_mismatch as MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_mismatch
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_mismatch

#literal_signature_receipt Tile.ATAM.GluePhysics.bond_pos_iff Tile.ATAM.GluePhysics.mw17Signature_bond_pos_iff as MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_pos_iff
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_pos_iff

#literal_signature_receipt Tile.ATAM.GluePhysics.bond_symmetric Tile.ATAM.GluePhysics.mw17Signature_bond_symmetric as MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_symmetric
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Glue.ATAM_GluePhysics_bond_symmetric

