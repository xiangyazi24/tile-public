/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.PreEntryDeep
import Tile.Construction.Intake.OwnIntakeCd
import Tile.Construction.Progress.LosingIntake
import Tile.Construction.Return.RetCdFunctional
import Tile.Construction.Intake.Static
import Tile.Construction.Select.Cube
import Tile.Construction.Dispatch.Cube
import Tile.Construction.Progress.CaseNoHead

/-! # M4 cases 1–3 with their proved residuals plugged in

The registration envelope enters only through an earlier draft B's remaining outgoing half:
`RegistrationEnvelope` is `Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing out
roots` (receiver, SELECT, SELECT-return and dispatch cubes proved), and `SelectCube` is
`Tile.Construction.Select.Cube.selectCube`.

* `caseClaimNoEntry_reduced`: from `OutgoingFromDispatch`, `RootsCanonical` and
  `PreEntryScript` (RetCdFunctional, OwnIntakeClear, LosingIntakeClear, PreEntryDeep proved);
* `caseHeadNoClaim_reduced`: from `OutgoingFromDispatch`, `RootsCanonical`, `IntakeStock`,
  `IntakeFunctional`, `IntakeParents`, `SeedIntake`, `ForeignExportIntake`
  (ClaimSiteUnique, SidesDisjoint proved);
* `caseNoHead_reduced`: from `OutgoingFromDispatch`, `RootsCanonical`,
  `NoPostSelectBeforeDecode`, `DecodedOwnerExtraction`, `DeliveryScriptLocal`. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.CaseAssembly
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Invariant.RootOwnership Tile.Construction.Progress.FiniteEnvelope
open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Progress.CaseHeadNoClaim

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem caseHeadNoClaim_reduced (h1 : code.temperature = 1)
    (out : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed)
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed)
    (stock : IntakeStock code hcode hseed) (functional : IntakeFunctional code hcode hseed)
    (parents : IntakeParents code hcode hseed)
    (seedR : SeedIntake code hcode hseed) (exportR : ForeignExportIntake code hcode hseed) :
    CaseHeadNoClaim code hcode hseed :=
  caseHeadNoClaim_of h1 (Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing out roots)
      stock
    functional Tile.Construction.Intake.Static.claimSiteUnique parents
        Tile.Construction.Intake.Bands.sidesDisjoint seedR
    exportR

theorem caseNoHead_reduced (h1 : code.temperature = 1)
    (out : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed)
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed)
    (noPost : Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode code hcode hseed)
    (extraction : Tile.Construction.Progress.CaseNoHead.DecodedOwnerExtraction code hcode hseed)
    (delivery : Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed :=
  Tile.Construction.Progress.CaseNoHead.caseNoHead_of h1
      (Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing out roots)
    noPost extraction delivery

end Tile.Construction.Progress.CaseAssembly

#print axioms Tile.Construction.Progress.CaseAssembly.caseHeadNoClaim_reduced
#print axioms Tile.Construction.Progress.CaseAssembly.caseNoHead_reduced
