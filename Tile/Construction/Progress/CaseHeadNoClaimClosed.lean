/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseAssembly
import Tile.Construction.Invariant.CleanRoot
import Tile.Construction.Intake.Stock
import Tile.Construction.Intake.Sites
import Tile.Construction.Intake.Parents
import Tile.Construction.Seed.Intake
import Tile.Construction.Labels.ForeignIntakeSeed

/-! Case §2.2 with all intake, seed and foreign-export producers supplied.
Only the original temperature-one condition remains. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.CaseHeadNoClaimClosed
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The actual HEAD/no-claim case, with no remaining intake or exporter
premises and the original simulator and prime representation unchanged. -/
theorem caseHeadNoClaim (h1 : code.temperature=1) :
    Tile.Construction.Progress.FiniteEnvelope.CaseHeadNoClaim code hcode hseed :=
  Tile.Construction.Progress.CaseAssembly.caseHeadNoClaim_reduced h1
    Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
    Tile.Construction.Intake.Stock.intakeStock Tile.Construction.Intake.Sites.intakeFunctional
    Tile.Construction.Intake.Parents.intakeParents Tile.Construction.Seed.Intake.seedIntake
    Tile.Construction.Labels.ForeignIntakeSeed.foreignExportIntake

end Tile.Construction.Progress.CaseHeadNoClaimClosed

open Tile.Construction.Progress.CaseHeadNoClaimClosed in
#print axioms caseHeadNoClaim
open Tile.Construction.Progress.CaseHeadNoClaimClosed in
#check @caseHeadNoClaim
