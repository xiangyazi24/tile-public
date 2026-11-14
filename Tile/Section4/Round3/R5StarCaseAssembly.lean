/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarPreEntryDeep
import Tile.Section4.Round3.R5StarOwnIntakeCd
import Tile.Section4.Round3.R5StarLosingIntake
import Tile.Section4.Round3.R5StarRetCdFunctional
import Tile.Section4.Round3.R5StarIntakeStatic
import Tile.Section4.Round3.R5StarSelectCube
import Tile.Section4.Round3.R5StarDispatchCube
import Tile.Section4.Round3.R5StarCaseNoHead

/-! # M4 cases 1–3 with their proved residuals plugged in

The registration envelope enters only through an earlier draft B's remaining outgoing half:
`RegistrationEnvelope` is `R5StarDispatchCube.registrationEnvelope_of_outgoing out roots`
(receiver, SELECT, SELECT-return and dispatch cubes proved), and `SelectCube` is
`R5StarSelectCube.selectCube`.

* `caseClaimNoEntry_reduced`: from `OutgoingFromDispatch`, `RootsCanonical` and
  `PreEntryScript` (RetCdFunctional, OwnIntakeClear, LosingIntakeClear, PreEntryDeep proved);
* `caseHeadNoClaim_reduced`: from `OutgoingFromDispatch`, `RootsCanonical`, `IntakeStock`,
  `IntakeFunctional`, `IntakeParents`, `SeedIntake`, `ForeignExportIntake`
  (ClaimSiteUnique, SidesDisjoint proved);
* `caseNoHead_reduced`: from `OutgoingFromDispatch`, `RootsCanonical`,
  `NoPostSelectBeforeDecode`, `DecodedOwnerExtraction`, `DeliveryScriptLocal`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCaseAssembly
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarRootOwnership R5StarFiniteEnvelope R5StarCaseClaimNoEntry R5StarCaseHeadNoClaim

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem caseClaimNoEntry_reduced (h1 : code.temperature = 1)
    (out : R5StarDispatchAnchor.OutgoingFromDispatch code hcode hseed)
    (roots : R5StarDispatchAnchor.RootsCanonical code hcode hseed)
    (scriptR : PreEntryScript code hcode hseed) :
    CaseClaimNoEntry code hcode hseed :=
  caseClaimNoEntry_of h1 (R5StarDispatchCube.registrationEnvelope_of_outgoing out roots)
    R5StarSelectCube.selectCube scriptR R5StarRetCdFunctional.retCdFunctional
    R5StarOwnIntakeCd.ownIntakeClear R5StarLosingIntake.losingIntakeClear
    R5StarPreEntryDeep.preEntryDeep

theorem caseHeadNoClaim_reduced (h1 : code.temperature = 1)
    (out : R5StarDispatchAnchor.OutgoingFromDispatch code hcode hseed)
    (roots : R5StarDispatchAnchor.RootsCanonical code hcode hseed)
    (stock : IntakeStock code hcode hseed) (functional : IntakeFunctional code hcode hseed)
    (parents : IntakeParents code hcode hseed)
    (seedR : SeedIntake code hcode hseed) (exportR : ForeignExportIntake code hcode hseed) :
    CaseHeadNoClaim code hcode hseed :=
  caseHeadNoClaim_of h1 (R5StarDispatchCube.registrationEnvelope_of_outgoing out roots) stock
    functional R5StarIntakeStatic.claimSiteUnique parents R5StarIntakeBands.sidesDisjoint seedR
    exportR

theorem caseNoHead_reduced (h1 : code.temperature = 1)
    (out : R5StarDispatchAnchor.OutgoingFromDispatch code hcode hseed)
    (roots : R5StarDispatchAnchor.RootsCanonical code hcode hseed)
    (noPost : R5StarCaseNoHead.NoPostSelectBeforeDecode code hcode hseed)
    (extraction : R5StarCaseNoHead.DecodedOwnerExtraction code hcode hseed)
    (delivery : R5StarCaseNoHead.DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed :=
  R5StarCaseNoHead.caseNoHead_of h1 (R5StarDispatchCube.registrationEnvelope_of_outgoing out roots)
    noPost extraction delivery

end Tile.Section4.Round3.R5StarCaseAssembly

#print axioms Tile.Section4.Round3.R5StarCaseAssembly.caseClaimNoEntry_reduced
#print axioms Tile.Section4.Round3.R5StarCaseAssembly.caseHeadNoClaim_reduced
#print axioms Tile.Section4.Round3.R5StarCaseAssembly.caseNoHead_reduced
