/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTakeSites

/-! # Owner material after SELECT has a decoded owner

`docs/r5-m4-proof.md` §1 NoPostSelectBeforeDecode, from the semantic-TAKE decode
`R5StarCaseEntry.NoTakeBeforeDecode`.

* `dispatch_decoded`: every actual dispatch occurrence carries, in its
  authenticated root (`AuthenticatedAncestry.selected_root`), an actual
  registered semantic TAKE station of its own sender, so its owner is decoded;
* `outgoing_decoded`: actual outgoing material descends through outgoing and
  dispatch edges, with its owner, to an actual dispatch occurrence (no outgoing
  source is initial);
* `noPostSelectBeforeDecode_of`: an earlier draft D's `R5StarCaseNoHead.NoPostSelectBeforeDecode`
  (an actual SELECT return has its sender decoded) from `NoTakeBeforeDecode` and
  the residual `ReturnHasTake`.

## Residual

```
NoPostSelectBeforeDecode
 ├─ NoTakeBeforeDecode   ⇐ CdInputEncoded (lane A)  (R5StarTakeSites.noTakeBeforeDecode_of_encoded)
 └─ ReturnHasTake        an actual SELECT return has an actual semantic TAKE station of
                         its sender (a completed SELECT row with a live exit key took)
``` -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarPostDecode
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOwnerDescent
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Dispatch and outgoing -/

/-- Owner-`y` dispatch material. -/
def DispatchOf (y : Position 2) : AuthSource code hcode hseed → Prop
  | .dispatch role => role.owner = y
  | _ => False

/-- Owner-`y` dispatch or outgoing material. -/
def DispatchOrOutgoing (y : Position 2) : AuthSource code hcode hseed → Prop
  | .dispatch role => role.owner = y
  | .outgoing role => role.owner = y
  | _ => False

theorem dispatchOrOutgoing_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : R5StarOutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : DispatchOrOutgoing y s) : DispatchOf y s := by
  cases s with
  | dispatch role => exact hP
  | receiver => exact (hP : False).elim
  | selectStation => exact (hP : False).elim
  | selectReturn => exact (hP : False).elim
  | outgoing => exact (h : False).elim

theorem dispatchOrOutgoing_edge (y : Position 2) (ref : R5StarOutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : DispatchOrOutgoing y t) : DispatchOf y t ∨ DispatchOrOutgoing y s := by
  cases hedge with
  | receiver => exact (hP : False).elim
  | receiverSelect => exact (hP : False).elim
  | selectStation => exact (hP : False).elim
  | selectReset => exact (hP : False).elim
  | selectReturn => exact (hP : False).elim
  | selectDispatch => exact Or.inl hP
  | dispatch => exact Or.inl hP
  | dispatchOutgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_outgoing_owner edge]; exact hP
  | outgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [outgoing_successor_owner edge]; exact hP
  | outgoingReceiver => exact (hP : False).elim

section State
variable {st : (simulator code hcode hseed).State}
  {placements : List (simulator code hcode hseed).Placement}
  {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
    placements st}
  {raw : RawSkeleton (SourceHistory.finite placements run)}

/-- **An actual dispatch occurrence has a decoded owner.** -/
theorem dispatch_decoded (noTake : R5StarCaseEntry.NoTakeBeforeDecode code hcode hseed)
    (ancestry : AuthenticatedAncestry raw) (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    {o : (SourceHistory.finite placements run).NonseedOccurrence}
    {role : R5StarOutgoingSource.Dispatch.Occurrence}
    (hreg : (ancestry.registration o).source = .dispatch role) :
    (representation code hcode hseed).represented Paper.GridLayout.slice st.1 role.owner ≠ none := by
  obtain ⟨selected, -, sr, -, -, -, -, -, hsel, -, htake, -, -, -, -, -, hsender, -⟩ :=
    ancestry.selected_root o role hreg
  have h := noTake st placements run raw ancestry materials selected sr _ hsel htake
  rw [hsender, ← dispatch_owner_root] at h
  exact h

/-- **Actual outgoing material has a decoded owner.** -/
theorem outgoing_decoded (noTake : R5StarCaseEntry.NoTakeBeforeDecode code hcode hseed)
    (ancestry : AuthenticatedAncestry raw) (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    {o : (SourceHistory.finite placements run).NonseedOccurrence}
    {role : R5StarOutgoingSource.Occurrence}
    (hreg : (ancestry.registration o).source = .outgoing role) :
    (representation code hcode hseed).represented Paper.GridLayout.slice st.1 role.owner ≠ none := by
  have hP : DispatchOrOutgoing role.owner (ancestry.registration o).source := by
    rw [hreg]; exact (rfl : role.owner = role.owner)
  obtain ⟨a, -, hQ⟩ := exists_ancestor (dispatchOrOutgoing_init role.owner)
    (dispatchOrOutgoing_edge role.owner) ancestry o hP
  generalize hs : (ancestry.registration a).source = s at hQ
  cases s with
  | dispatch dr =>
    have h := dispatch_decoded noTake ancestry materials hs
    change dr.owner = role.owner at hQ
    rw [hQ] at h
    exact h
  | receiver => exact (hQ : False).elim
  | selectStation => exact (hQ : False).elim
  | selectReturn => exact (hQ : False).elim
  | outgoing => exact (hQ : False).elim

end State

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
      (choice : R5StarOutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectReturn role choice →
      ∃ (a : (SourceHistory.finite placements run).NonseedOccurrence) (sr : SelectStationRole)
        (c : Option R5StarOutgoingSource.EntryRef),
        (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧
          sr.word.sender = role.word.sender

/-- **NoPostSelectBeforeDecode** from the semantic-TAKE decode and `ReturnHasTake`. -/
theorem noPostSelectBeforeDecode_of (noTake : R5StarCaseEntry.NoTakeBeforeDecode code hcode hseed)
    (ret : ReturnHasTake code hcode hseed) :
    R5StarCaseNoHead.NoPostSelectBeforeDecode code hcode hseed := by
  intro st placements run raw ancestry materials o role choice hreg
  obtain ⟨a, sr, c, hsr, htake, hsender⟩ :=
    ret st placements run raw ancestry materials o role choice hreg
  have h := noTake st placements run raw ancestry materials a sr c hsr htake
  rw [hsender] at h
  exact h

#print axioms dispatchOrOutgoing_init
#print axioms dispatchOrOutgoing_edge
#print axioms dispatch_decoded
#print axioms outgoing_decoded
#print axioms noPostSelectBeforeDecode_of

end
end Tile.Section4.Round3.R5StarPostDecode
