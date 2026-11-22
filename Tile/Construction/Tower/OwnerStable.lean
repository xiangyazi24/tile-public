/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Progress.OwnerDescent
import Tile.Construction.Tower.PositiveParent

/-!
# OwnerStable

`docs/r5-sender-fibre-proof.md` §2.2 (B8, Lemma OwnerStable with HandoffSender).  Every
`AuthSourceEdge` keeps the source owner, except the cross-owner `outgoingReceiver` handoff
from a TDN.12 gate to the next receiver's HEAD.  The per-edge facts are the owner lemmas of
`Tile.Construction.Progress.OwnerDescent` (dispatch roots, the FAN→OUT launcher, outgoing handoffs
including `handoff_sender`); this module assembles them into
`Tile.Construction.Tower.BirthStep.OwnerStable`.

`birthAuthentication_of_open` is the resulting reduction of `BirthAuthentication` to the
remaining step items (`SourceRegistration`, `MaterialStep`; `docs/r5-transport-proof.md` §4.4:
`SelectRootStep` is absorbed into `SourceRegistration`) and the setting-B sender Commit
`SenderCommitB` of the joint sender induction (review the source analysis §3): positive parents,
owner stability and the cross-owner decoration (`crossOwnerDecoration_of_sender`, AdvanceCommit)
are discharged.
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.OwnerStable

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.OwnerDescent

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **OwnerStable.** -/
theorem ownerStable : Tile.Construction.Tower.BirthStep.OwnerStable code hcode hseed := by
  intro ref s s' hedge
  cases hedge with
  | receiver context before after edge => exact Or.inl rfl
  | receiverSelect context index after last word side parity frame column first =>
    left
    change context.receiver = after.word.sender
    rw [word]
    rfl
  | selectStation before after oldChoice newChoice edge choice =>
    left
    change before.word.sender = after.word.sender
    cases edge with
    | serial word => rw [word]
    | pending refinement next =>
      obtain ⟨word, -⟩ := refinement
      rw [word]
    | nextColumn word => rw [word]
  | selectReset before after choice edge =>
    left
    change before.word.sender = after.word.sender
    rw [edge.1]
  | selectReturn before after choice edge =>
    left
    change before.word.sender = after.word.sender
    rw [edge.1]
  | selectDispatch before choice after root phase column trace piece body last word sender =>
    left
    change before.word.sender = after.owner
    rw [dispatch_owner_root, piece]
    exact sender.symm
  | dispatch before after edge =>
    exact Or.inl (dispatch_successor_owner edge)
  | dispatchOutgoing before after edge =>
    exact Or.inl (dispatch_outgoing_owner edge)
  | outgoing before after edge =>
    exact Or.inl (outgoing_successor_owner edge)
  | outgoingReceiver before context column index target last gate firstColumn first =>
    exact Or.inr ⟨before, context, column, index, rfl, rfl⟩

/-- **`BirthAuthentication` from the remaining step items and the setting-B sender Commit.** -/
theorem birthAuthentication_of_open
    (hreg : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
    (hsender : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed)
    (hmat : Tile.Construction.Tower.BirthStep.MaterialStep code hcode hseed) :
    Tile.Construction.Passes.Cbp.Adm0.BirthAuthentication code hcode hseed :=
  Tile.Construction.Tower.BirthStep.birthAuthentication_of_items
      Tile.Construction.Tower.PositiveParent.positiveParentExists
    hreg ownerStable (Tile.Construction.Tower.BirthStep.crossOwnerDecoration_of_sender hsender) hmat

#print axioms ownerStable
#print axioms birthAuthentication_of_open

end Tile.Construction.Tower.OwnerStable
