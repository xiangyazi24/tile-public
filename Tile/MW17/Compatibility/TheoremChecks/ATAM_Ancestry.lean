/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_Ancestry

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.ATAM.System.OneStep.exists_earlier_positive_parent Tile.ATAM.System.OneStep.mw17Signature_exists_earlier_positive_parent as MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_OneStep_exists_earlier_positive_parent
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_OneStep_exists_earlier_positive_parent

#literal_signature_receipt Tile.ATAM.System.SeedBondReachable.oneStep Tile.ATAM.System.SeedBondReachable.mw17Signature_oneStep as MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_SeedBondReachable_oneStep
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_SeedBondReachable_oneStep

#literal_signature_receipt Tile.ATAM.System.FiniteProduces.seedBondReachable Tile.ATAM.System.FiniteProduces.mw17Signature_seedBondReachable as MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_FiniteProduces_seedBondReachable
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_FiniteProduces_seedBondReachable

#literal_signature_receipt Tile.ATAM.System.SeedBondReachable.seedBondPath Tile.ATAM.System.SeedBondReachable.mw17Signature_seedBondPath as MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_SeedBondReachable_seedBondPath
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_SeedBondReachable_seedBondPath

#literal_signature_receipt Tile.ATAM.System.FiniteProduces.seedBondPath Tile.ATAM.System.FiniteProduces.mw17Signature_seedBondPath as MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_FiniteProduces_seedBondPath
#print axioms MW17.Compatibility.TheoremChecks.ATAM_Ancestry.ATAM_System_FiniteProduces_seedBondPath

