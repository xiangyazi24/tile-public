/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.Sites

/-! # Owner material after SELECT has a decoded owner

`docs/r5-m4-proof.md` §1 NoPostSelectBeforeDecode, from the semantic-TAKE decode
`Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode`.

* `dispatch_decoded`: every actual dispatch occurrence carries, in its
  authenticated root (`AuthenticatedAncestry.selected_root`), an actual
  registered semantic TAKE station of its own sender, so its owner is decoded;
* `outgoing_decoded`: actual outgoing material descends through outgoing and
  dispatch edges, with its owner, to an actual dispatch occurrence (no outgoing
  source is initial);
* `noPostSelectBeforeDecode_of`: an earlier draft D's
  `Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode` (an actual SELECT return has its
  sender decoded) from `NoTakeBeforeDecode` and the residual `ReturnHasTake`.

## Residual

```
NoPostSelectBeforeDecode
 ├─ NoTakeBeforeDecode   ⇐ CdInputEncoded (lane A)  (Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded)
 └─ ReturnHasTake        an actual SELECT return has an actual semantic TAKE station of
                         its sender (a completed SELECT row with a live exit key took)
``` -/
set_option autoImplicit false
namespace Tile.Construction.Progress.PostDecode
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.OwnerDescent
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Dispatch and outgoing -/

/-! ## 2. SELECT returns -/

/-- OPEN (M4 §1 NoPostSelectBeforeDecode, M1/M2: "reverse actual ancestry to a
completed canonical SELECT row; its earlier semantic TAKE"): an actual SELECT
return occurrence has an actual registered semantic TAKE station of its sender. -/
def ReturnHasTake (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectReturn role choice →
      ∃ (a : (SourceHistory.finite placements run).NonseedOccurrence) (sr : SelectStationRole)
        (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧
          sr.word.sender = role.word.sender

/-- **NoPostSelectBeforeDecode** from the semantic-TAKE decode and `ReturnHasTake`. -/
theorem noPostSelectBeforeDecode_of
    (noTake : Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed)
    (ret : ReturnHasTake code hcode hseed) :
    Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode code hcode hseed := by
  intro st placements run raw ancestry materials o role choice hreg
  obtain ⟨a, sr, c, hsr, htake, hsender⟩ :=
    ret st placements run raw ancestry materials o role choice hreg
  have h := noTake st placements run raw ancestry materials a sr c hsr htake
  rw [hsender] at h
  exact h

#print axioms noPostSelectBeforeDecode_of

end
end Tile.Construction.Progress.PostDecode
