/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCaseAssembly
import Tile.Section4.Round3.R5StarCleanRoot
import Tile.Section4.Round3.R5StarIntakeStock
import Tile.Section4.Round3.R5StarIntakeSites
import Tile.Section4.Round3.R5StarIntakeParents
import Tile.Section4.Round3.R5StarSeedIntake
import Tile.Section4.Round3.R5StarForeignIntakeSeed

/-! Case §2.2 with all intake, seed and foreign-export producers supplied.
Only the original temperature-one condition remains. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCaseHeadNoClaimClosed
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Section4.U4
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The actual HEAD/no-claim case, with no remaining intake or exporter
premises and the original simulator and prime representation unchanged. -/
theorem caseHeadNoClaim (h1 : code.temperature=1) :
    R5StarFiniteEnvelope.CaseHeadNoClaim code hcode hseed :=
  R5StarCaseAssembly.caseHeadNoClaim_reduced h1
    R5StarOutgoingEnvelope.outgoingFromDispatch
    (R5StarSenderPrime.rootsCanonical (R5StarCleanRoot.chainFacts code hcode hseed))
    R5StarIntakeStock.intakeStock R5StarIntakeSites.intakeFunctional
    R5StarIntakeParents.intakeParents R5StarSeedIntake.seedIntake
    R5StarForeignIntakeSeed.foreignExportIntake

end Tile.Section4.Round3.R5StarCaseHeadNoClaimClosed

open Tile.Section4.Round3.R5StarCaseHeadNoClaimClosed in
#print axioms caseHeadNoClaim
open Tile.Section4.Round3.R5StarCaseHeadNoClaimClosed in
#check @caseHeadNoClaim
