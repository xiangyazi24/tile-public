/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.Geometry_Grid

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.Geometry.Adjacent.of_step Tile.Geometry.Adjacent.mw17Signature_of_step as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_of_step
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_of_step

#literal_signature_receipt Tile.Geometry.Adjacent.not_self Tile.Geometry.Adjacent.mw17Signature_not_self as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_not_self
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_not_self

#literal_signature_receipt Tile.Geometry.Adjacent.ne Tile.Geometry.Adjacent.mw17Signature_ne as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_ne
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_ne

#literal_signature_receipt Tile.Geometry.Adjacent.symm Tile.Geometry.Adjacent.mw17Signature_symm as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_symm
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_symm

#literal_signature_receipt Tile.Geometry.Adjacent.translate Tile.Geometry.Adjacent.mw17Signature_translate as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_translate
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_translate

#literal_signature_receipt Tile.Geometry.Adjacent.translate_iff Tile.Geometry.Adjacent.mw17Signature_translate_iff as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_translate_iff
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_translate_iff

#literal_signature_receipt Tile.Geometry.Adjacent.direction_unique Tile.Geometry.Adjacent.mw17Signature_direction_unique as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_direction_unique
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_direction_unique

#literal_signature_receipt Tile.Geometry.Adjacent.existsUnique_direction Tile.Geometry.Adjacent.mw17Signature_existsUnique_direction as MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_existsUnique_direction
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Grid.Geometry_Adjacent_existsUnique_direction

