/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.Model_Dynamics

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.Model.Dynamics.produces_refl Tile.Model.Dynamics.mw17Signature_produces_refl as MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_produces_refl
#print axioms MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_produces_refl

#literal_signature_receipt Tile.Model.Dynamics.produces_step Tile.Model.Dynamics.mw17Signature_produces_step as MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_produces_step
#print axioms MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_produces_step

#literal_signature_receipt Tile.Model.Dynamics.produces_trans Tile.Model.Dynamics.mw17Signature_produces_trans as MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_produces_trans
#print axioms MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_produces_trans

#literal_signature_receipt Tile.Model.Dynamics.OmegaRun.finiteProduces_state Tile.Model.Dynamics.OmegaRun.mw17Signature_finiteProduces_state as MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_OmegaRun_finiteProduces_state
#print axioms MW17.Compatibility.TheoremChecks.Model_Dynamics.Model_Dynamics_OmegaRun_finiteProduces_state

