/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.Assembly_Assembly

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.ATAM.IsAssembly.nonempty Tile.ATAM.IsAssembly.mw17Signature_nonempty as MW17.Compatibility.TheoremChecks.Assembly_Assembly.ATAM_IsAssembly_nonempty
#print axioms MW17.Compatibility.TheoremChecks.Assembly_Assembly.ATAM_IsAssembly_nonempty

#literal_signature_receipt Tile.ATAM.IsAssembly.connected Tile.ATAM.IsAssembly.mw17Signature_connected as MW17.Compatibility.TheoremChecks.Assembly_Assembly.ATAM_IsAssembly_connected
#print axioms MW17.Compatibility.TheoremChecks.Assembly_Assembly.ATAM_IsAssembly_connected

#literal_signature_receipt Tile.ATAM.IsAssembly.place_of_occupied_neighbor Tile.ATAM.IsAssembly.mw17Signature_place_of_occupied_neighbor as MW17.Compatibility.TheoremChecks.Assembly_Assembly.ATAM_IsAssembly_place_of_occupied_neighbor
#print axioms MW17.Compatibility.TheoremChecks.Assembly_Assembly.ATAM_IsAssembly_place_of_occupied_neighbor

