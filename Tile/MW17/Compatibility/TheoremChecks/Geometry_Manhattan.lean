/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.Geometry_Manhattan

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.Geometry.Adjacent.manhattanDist_eq_one Tile.Geometry.Adjacent.mw17Signature_manhattanDist_eq_one as MW17.Compatibility.TheoremChecks.Geometry_Manhattan.Geometry_Adjacent_manhattanDist_eq_one
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Manhattan.Geometry_Adjacent_manhattanDist_eq_one

#literal_signature_receipt Tile.Geometry.adjacent_of_manhattanDist_eq_one Tile.Geometry.mw17Signature_adjacent_of_manhattanDist_eq_one as MW17.Compatibility.TheoremChecks.Geometry_Manhattan.Geometry_adjacent_of_manhattanDist_eq_one
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Manhattan.Geometry_adjacent_of_manhattanDist_eq_one

#literal_signature_receipt Tile.Geometry.adjacent_iff_manhattanDist_eq_one Tile.Geometry.mw17Signature_adjacent_iff_manhattanDist_eq_one as MW17.Compatibility.TheoremChecks.Geometry_Manhattan.Geometry_adjacent_iff_manhattanDist_eq_one
#print axioms MW17.Compatibility.TheoremChecks.Geometry_Manhattan.Geometry_adjacent_iff_manhattanDist_eq_one

