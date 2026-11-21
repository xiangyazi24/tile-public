/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.Simulation_Dynamics

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.Simulation.models_iff_cofinalModels Tile.Simulation.mw17Signature_models_iff_cofinalModels as MW17.Compatibility.TheoremChecks.Simulation_Dynamics.Simulation_models_iff_cofinalModels
#print axioms MW17.Compatibility.TheoremChecks.Simulation_Dynamics.Simulation_models_iff_cofinalModels

