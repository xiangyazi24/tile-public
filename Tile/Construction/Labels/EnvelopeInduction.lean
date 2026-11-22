/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.RootOwnership

/-! # RegistrationEnvelope by induction along authenticated source edges

`Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope` asks that every authenticated
registration of every actual history lies in its owner's envelope. Every
registration is either the initial seed Q6 HEAD or the target of an
`AuthSourceEdge` from the registration of its strictly earlier positive parent
(`AuthenticatedAncestry.source_edge`). Hence the envelope follows from:

* a STATIC cube lemma for every receiver role of every `ReceiverContext`
  (`ReceiverCube`: positions are functions of the context alone);
* the SELECT anchoring invariant, PROVED here to be created by
  `receiverSelect` and preserved by every SELECT station/reset/return edge,
  together with STATIC SELECT station/return cube lemmas (`SelectCube`,
  `SelectReturnCube`);
* a dispatch/outgoing invariant pair (`DispatchOutgoingEnvelope`): created at
  the SELECT→dispatch edge, closed under dispatch, dispatch→OUT and outgoing
  source successors, and implying the cube (dispatch) and cube-or-shallow
  neighbour (outgoing) envelopes. This is the source form of the receiver
  dispatch box (M1/M2 §4.3) and of CP37's outgoing actual-prefix envelope
  (M1/M2 §4.2), here only for registered roles with in-range source indices.

The strong induction on birth rank is proved; the four static/invariant
residuals are the remaining content of `RegistrationEnvelope`. -/
set_option autoImplicit false
namespace Tile.Construction.Labels.EnvelopeInduction
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Invariant.RootOwnership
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

/-- A SELECT station role of an anchored receiver context: the receiver's
normalized word version, select side, even row parity and select frame
(exactly the data fixed by `AuthSourceEdge.receiverSelect`). -/
def SelectAnchored (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (role : SelectStationRole) : Prop :=
  ∃ context : ReceiverContext code, role.word = context.selectWord ∧
    role.side = context.selectSide ∧ role.odd = false ∧ role.frame = context.selectFrame hcode hseed

/-- The same anchoring for SELECT's extra and keyed return. -/
def SelectReturnAnchored (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (role : SelectReturnRole) : Prop :=
  ∃ context : ReceiverContext code, role.word = context.selectWord ∧
    role.side = context.selectSide ∧ role.odd = false ∧ role.frame = context.selectFrame hcode hseed

/-- OPEN, static: every receiver role of every context is in the receiver cube. -/
def ReceiverCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.move.1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver

/-- OPEN, static: every anchored SELECT station is in its receiver's cube. -/
def SelectCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ role : SelectStationRole, SelectAnchored code hcode hseed role →
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.position =
      Tile.Construction.Encoding.GridLayout.slice.embed role.word.sender

/-- OPEN, static: every anchored SELECT return is in its receiver's cube. -/
def SelectReturnCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ role : SelectReturnRole, SelectReturnAnchored code hcode hseed role →
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.position =
      Tile.Construction.Encoding.GridLayout.slice.embed role.word.sender

/-- OPEN: a dispatch/outgoing source invariant pair with its envelopes. -/
structure DispatchOutgoingEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  D : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop
  O : Tile.Construction.Passes.Out.OutgoingSource.Occurrence → Prop
  /-- A history fact about registered dispatch occurrences, supplied separately
  (`registrationEnvelope_of`'s `canon`); for the R5 envelope it is the canonical
  root content (`Tile.Construction.Dispatch.Anchor.CanonicalRoot`). -/
  C : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop
  entry : ∀ (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (before : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
    AuthSourceEdge (code := code) (hcode := hcode) (hseed := hseed) ref
      (.selectReturn before choice) (.dispatch after) →
    SelectReturnAnchored code hcode hseed before → C after → D after
  dispatch_step : ∀ before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after → D before →
        D after
  outgoing_entry : ∀ (before : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before after → D before →
        O after
  outgoing_step : ∀ before after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence,
    Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor before after → O before → O after
  dispatch_cube : ∀ role : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence, D role →
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.position =
      Tile.Construction.Encoding.GridLayout.slice.embed role.owner
  outgoing_envelope : ∀ role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence, O role →
    EnvelopeAt code.tiles.length role.owner True role.position

/-- The source invariant carried along authenticated edges. -/
def AnchoredSource (D : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop)
    (O : Tile.Construction.Passes.Out.OutgoingSource.Occurrence → Prop) :
        AuthSource code hcode hseed → Prop
  | .receiver _ _ => True
  | .selectStation role _ => SelectAnchored code hcode hseed role
  | .selectReturn role _ => SelectReturnAnchored code hcode hseed role
  | .dispatch role => D role
  | .outgoing role => O role

/-- The registered-dispatch history fact `C`, read on any source. -/
def DispatchCanon (C : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop) :
    AuthSource code hcode hseed → Prop
  | .dispatch role => C role
  | _ => True

/-- `C` holds at every registered dispatch occurrence of every authenticated
ancestry (with materials), in the binders of `RegistrationEnvelope`. -/
def RegisteredCanon (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
        (C : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ child : history.NonseedOccurrence,
      DispatchCanon (code := code) (hcode := hcode) (hseed := hseed) C
        (ancestry.registration child).source

/-- `registration_invariant` with a side fact `Q` known at every registration
and available at the edge into it. -/
theorem registration_invariant_with {P Q : AuthSource code hcode hseed → Prop}
    {source : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed source}
    {raw : RawSkeleton history} (ancestry : AuthenticatedAncestry raw)
    (hQ : ∀ child : history.NonseedOccurrence, Q (ancestry.registration child).source)
    (init : ∀ (s : AuthSource code hcode hseed) (parent self :
        Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      s.Initial parent self → P s)
    (edge : ∀ (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (s t : AuthSource code hcode hseed),
      AuthSourceEdge ref s t → P s → Q t → P t)
    (child : history.NonseedOccurrence) : P (ancestry.registration child).source := by
  suffices h : ∀ k : Nat, ∀ child : history.NonseedOccurrence, history.rank child = k →
      P (ancestry.registration child).source from h _ child rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro child hk
    rcases ancestry.source_edge child with hinit | ⟨parent,href,hedge⟩
    · exact init _ _ _ hinit
    · have hlt : history.rank parent < history.rank child := by
        have hearlier := (raw.parent child).atom.earlier
        rw [href] at hearlier
        exact hearlier
      exact edge _ _ _ hedge (ih _ (hk ▸ hlt) parent rfl) (hQ child)

/-- The only initial source is a receiver Q6 role. -/
theorem anchored_initial (env : DispatchOutgoingEnvelope code hcode hseed)
    (s : AuthSource code hcode hseed)
        (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (h : s.Initial parent self) : AnchoredSource env.D env.O s := by
  cases s with
  | receiver context role => trivial
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact h.elim
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

/-- SELECT anchoring is created by the receiver CD→SELECT edge and kept by
every SELECT edge; the dispatch/outgoing invariant by its closure fields. -/
theorem anchored_edge (env : DispatchOutgoingEnvelope code hcode hseed)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (s t : AuthSource code hcode hseed)
    (hedge : AuthSourceEdge ref s t) (hs : AnchoredSource env.D env.O s)
    (ht : DispatchCanon env.C t) :
    AnchoredSource env.D env.O t := by
  have hedge' := hedge
  cases hedge with
  | receiver context before after edge => trivial
  | receiverSelect context index after last word side parity frame column first =>
    exact ⟨context,word,side,parity,frame⟩
  | selectStation before after oldChoice newChoice edge choice =>
    obtain ⟨context,hw,hsd,ho,hf⟩ := hs
    cases edge with
    | serial word side odd frame column row control written next =>
      exact ⟨context,word.symm.trans hw,side.symm.trans hsd,odd.symm.trans ho,frame.symm.trans hf⟩
    | pending refinement next =>
      obtain ⟨word,side,odd,frame,-⟩ := refinement
      exact ⟨context,word.symm.trans hw,side.symm.trans hsd,odd.symm.trans ho,frame.symm.trans hf⟩
    | nextColumn word side odd frame last first column control written =>
      exact ⟨context,word.symm.trans hw,side.symm.trans hsd,odd.symm.trans ho,frame.symm.trans hf⟩
  | selectReset before after choice edge =>
    obtain ⟨context,hw,hsd,ho,hf⟩ := hs
    obtain ⟨word,side,odd,frame,-⟩ := edge
    exact ⟨context,word.symm.trans hw,side.symm.trans hsd,odd.symm.trans ho,frame.symm.trans hf⟩
  | selectReturn before after choice edge =>
    obtain ⟨context,hw,hsd,ho,hf⟩ := hs
    obtain ⟨word,side,odd,frame,-⟩ := edge
    exact ⟨context,word.symm.trans hw,side.symm.trans hsd,odd.symm.trans ho,frame.symm.trans hf⟩
  | selectDispatch => exact env.entry _ _ _ _ hedge' hs ht
  | dispatch before after edge => exact env.dispatch_step _ _ edge hs
  | dispatchOutgoing before after edge => exact env.outgoing_entry _ _ edge hs
  | outgoing before after edge => exact env.outgoing_step _ _ edge hs
  | outgoingReceiver before context column index target last gate firstColumn first => trivial

/-- `RegistrationEnvelope` from the static receiver/SELECT cube lemmas and a
dispatch/outgoing envelope invariant. -/
theorem registrationEnvelope_of (receiver : ReceiverCube code hcode hseed)
    (select : SelectCube code hcode hseed) (selectReturn : SelectReturnCube code hcode hseed)
    (env : DispatchOutgoingEnvelope code hcode hseed) (canon :
        RegisteredCanon code hcode hseed env.C) :
    RegistrationEnvelope code hcode hseed := by
  intro source history raw ancestry materials child
  have hP := registration_invariant_with (P := AnchoredSource env.D env.O)
    (Q := DispatchCanon env.C) ancestry (canon source history raw ancestry materials)
    (anchored_initial env) (anchored_edge env) child
  have hpos : (history.placement child).position = (ancestry.registration child).source.move.1 := by
    rw [(ancestry.registration child).node_eq]
  rw [hpos]
  generalize (ancestry.registration child).source = s at hP ⊢
  cases s with
  | receiver context role => exact Or.inl (receiver context role)
  | selectStation role choice => exact Or.inl (select role hP)
  | selectReturn role choice => exact Or.inl (selectReturn role hP)
  | dispatch role => exact Or.inl (env.dispatch_cube role hP)
  | outgoing role => exact env.outgoing_envelope role hP

#print axioms registration_invariant_with
#print axioms anchored_initial
#print axioms anchored_edge
#print axioms registrationEnvelope_of

end
end Tile.Construction.Labels.EnvelopeInduction
