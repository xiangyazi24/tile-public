/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Adm0

/-! Owners of authenticated source records under rank transport and stage
tags, `docs/r5-m3-tower-limit-proof.md` §5 lemmas L1 and L4 (HSE S3/S8).

* `source_owner`: every `SourceTransport.Source` step keeps the owner. Strict
  transports reindex only reference fields; pending refinements keep the word.
* `stage_owner`: the stage tag of a record determines its owner. In
  particular the consuming entry of a material cut has the consumer's owner. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.OwnerTransport
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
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

/-- Strict outgoing transport keeps the word sender. -/
theorem outgoingPiece_sender (f : Nat → Nat) (piece : SourcePiece) :
    (SourceTransport.outgoingPiece f piece).context.word.sender = piece.context.word.sender := by
  cases piece <;> rfl

/-- Every dispatch piece's word has its root's sender. -/
theorem dispatch_word_sender (piece : Dispatch.SourcePiece) :
    piece.word.sender = piece.root.word.sender := by
  cases piece <;> rfl

/-- Strict dispatch transport reindexes the root only. -/
theorem dispatchPiece_root (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (SourceTransport.dispatchPiece f piece).root = SourceTransport.dispatchRoot f piece.root := by
  cases piece <;> rfl

theorem dispatchPiece_sender (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (SourceTransport.dispatchPiece f piece).word.sender = piece.word.sender := by
  rw [dispatch_word_sender,dispatch_word_sender,dispatchPiece_root]
  rfl

theorem pendingOutgoing_owner {f : Nat → Nat} {a b : Occurrence}
    (h : SourceTransport.PendingOutgoing f a b) : b.owner = a.owner := by
  unfold SourceTransport.PendingOutgoing at h
  split at h
  · rename_i w d p c old w' d' p' c' next ha hb
    unfold Occurrence.owner
    rw [ha,hb]
    change w'.sender = w.sender
    rw [h.1]
    rfl
  · exact h.elim

theorem outgoing_owner {f : Nat → Nat} {a b : Occurrence}
    (h : SourceTransport.Outgoing f a b) : b.owner = a.owner := by
  rcases h with ⟨-,-,-,-,⟨hs,-⟩ | hp⟩
  · unfold Occurrence.owner
    rw [hs]
    exact outgoingPiece_sender f a.source
  · exact pendingOutgoing_owner hp

theorem pendingDispatch_owner {f : Nat → Nat} {a b : Dispatch.Occurrence}
    (h : SourceTransport.PendingDispatch f a b) : b.owner = a.owner := by
  unfold SourceTransport.PendingDispatch at h
  split at h
  · rename_i root phase c old root' phase' c' next ha hb
    unfold Dispatch.Occurrence.owner Dispatch.Occurrence.word
    rw [dispatch_word_sender,dispatch_word_sender,ha,hb]
    change root'.word.sender = root.word.sender
    rw [h.1]
    rfl
  · exact h.elim

theorem dispatching_owner {f : Nat → Nat} {a b : Dispatch.Occurrence}
    (h : SourceTransport.Dispatching f a b) : b.owner = a.owner := by
  rcases h with ⟨-,-,-,⟨hs,-⟩ | hp⟩
  · unfold Dispatch.Occurrence.owner Dispatch.Occurrence.word
    rw [hs]
    exact dispatchPiece_sender f a.source
  · exact pendingDispatch_owner hp

/-- L1: every metadata-preservation step keeps the computed owner. -/
theorem source_owner (f : Nat → Nat) {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) : b.owner = a.owner := by
  cases a <;> cases b <;> simp only [SourceTransport.Source] at h
  · obtain ⟨hc,-⟩ := h
    simp only [AuthSource.owner]
    rw [hc]
    rfl
  · simp only [AuthSource.owner]
    rw [h.1]
    rfl
  · simp only [AuthSource.owner]
    rw [h.1.1]
    rfl
  · exact dispatching_owner h
  · exact outgoing_owner h

/-- The owner named by a stage tag. -/
def stageOwner : SourceMaterial.Stage code → Position 2
  | .receiver context _ => context.receiver
  | .select data => data.word.sender
  | .dispatch root _ => root.word.sender
  | .outgoing context _ => context.word.sender

/-- L4: a record's stage tag determines its owner. -/
theorem stage_owner {s : AuthSource code hcode hseed} {t : SourceMaterial.Stage code}
    (h : SourceMaterial.stage s = some t) : stageOwner t = s.owner := by
  cases s with
  | receiver context role =>
    cases role <;> simp only [SourceMaterial.stage, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> rfl
  | selectStation role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | selectReturn role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | dispatch role =>
    rcases role with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp only [SourceMaterial.stage, Option.some.injEq] at h <;> subst h <;> rfl
  | outgoing role =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl

/-- Two records with the same stage tag have the same owner. -/
theorem owner_eq_of_stage {s s' : AuthSource code hcode hseed} {t : SourceMaterial.Stage code}
    (h : SourceMaterial.stage s = some t) (h' : SourceMaterial.stage s' = some t) :
    s.owner = s'.owner :=
  (stage_owner h).symm.trans (stage_owner h')

end
end Tile.Construction.Tower.OwnerTransport

#print axioms Tile.Construction.Tower.OwnerTransport.outgoingPiece_sender
#print axioms Tile.Construction.Tower.OwnerTransport.dispatchPiece_sender
#print axioms Tile.Construction.Tower.OwnerTransport.outgoing_owner
#print axioms Tile.Construction.Tower.OwnerTransport.dispatching_owner
#print axioms Tile.Construction.Tower.OwnerTransport.source_owner
#print axioms Tile.Construction.Tower.OwnerTransport.stage_owner
#print axioms Tile.Construction.Tower.OwnerTransport.owner_eq_of_stage
