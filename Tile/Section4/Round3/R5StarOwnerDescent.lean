/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFiniteEnvelope

/-! # M4 §1: actual descent of owner-y phases

`docs/r5-m4-proof.md` §1, line 87: "An actual native SELECT entry descends
through START/RET/CD/BGATE_SIDE from that unique centre claim … Later owner-y
selected/dispatch/outgoing phases are excluded". This module proves the
structural part by backward strong induction along the authenticated source
edges (`AuthenticatedAncestry.source_edge`):

* `exists_ancestor`: a source predicate that is never initial and whose every
  incoming edge either already lands in `Q` or comes from the predicate has an
  ancestor (born no later) in `Q`;
* `selectPresent_claimPresent`: owner-`y` SELECT material has an earlier actual
  claim of a context anchored at `y` (owner is the SELECT word sender, which
  `receiverSelect` sets to the receiver);
* `postSelect_selectPresent`: owner-`y` dispatch or outgoing material has an
  earlier owner-`y` SELECT return (owner = word sender is preserved by every
  dispatch, dispatch→OUT and outgoing source edge, including handoffs).

Consequently in the cases without a SELECT entry (`CaseClaimNoEntry`,
`CaseHeadNoClaim`, `CaseNoHead`) no owner-`y` dispatch or outgoing material
exists, without any decoder argument. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarOwnerDescent
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarFiniteEnvelope
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Backward strong induction on birth rank along the chosen positive parents. -/
theorem exists_ancestor {P Q : AuthSource code hcode hseed → Prop}
    (init : ∀ (s : AuthSource code hcode hseed) (parent self : R5StarOutgoingSource.EntryRef),
      s.Initial parent self → P s → Q s)
    (edge : ∀ (ref : R5StarOutgoingSource.EntryRef) (s t : AuthSource code hcode hseed),
      AuthSourceEdge ref s t → P t → Q t ∨ P s)
    {source : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed source}
    {raw : RawSkeleton history} (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (h : P (ancestry.registration child).source) :
    ∃ c : history.NonseedOccurrence,
      history.rank c ≤ history.rank child ∧ Q (ancestry.registration c).source := by
  suffices key : ∀ k : Nat, ∀ child : history.NonseedOccurrence, history.rank child = k →
      P (ancestry.registration child).source →
      ∃ c : history.NonseedOccurrence,
        history.rank c ≤ history.rank child ∧ Q (ancestry.registration c).source from
    key _ child rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro child hk hP
    rcases ancestry.source_edge child with hinit | ⟨parent,href,hedge⟩
    · exact ⟨child,le_rfl,init _ _ _ hinit hP⟩
    · rcases edge _ _ _ hedge hP with hQ | hPs
      · exact ⟨child,le_rfl,hQ⟩
      · have hlt : history.rank parent < history.rank child := by
          have hearlier := (raw.parent child).atom.earlier
          rw [href] at hearlier
          exact hearlier
        obtain ⟨c,hc,hQ⟩ := ih _ (hk ▸ hlt) parent rfl hPs
        exact ⟨c,hc.trans hlt.le,hQ⟩

/-! ## 1. SELECT descends from the claim -/

/-- Owner-`y` SELECT, RET, CD and claim material. -/
def SelectDescent (y : Position 2) : AuthSource code hcode hseed → Prop
  | .receiver context .claim => context.receiver = y
  | .receiver context (.ret _) => context.receiver = y
  | .receiver context (.cd _) => context.receiver = y
  | .selectStation role _ => role.word.sender = y
  | .selectReturn role _ => role.word.sender = y
  | _ => False

/-- An owner-`y` centre claim. -/
def ClaimOf (y : Position 2) : AuthSource code hcode hseed → Prop
  | .receiver context .claim => context.receiver = y
  | _ => False

theorem selectDescent_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : R5StarOutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : SelectDescent y s) : ClaimOf y s := by
  cases s with
  | receiver context role =>
    cases role <;> first | exact h.elim | exact hP.elim | exact hP
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact h.elim
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

theorem selectDescent_edge (y : Position 2) (ref : R5StarOutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : SelectDescent y t) : ClaimOf y t ∨ SelectDescent y s := by
  cases hedge with
  | receiver context before after edge =>
    cases edge <;> first
      | exact (hP : False).elim
      | exact Or.inl hP
      | exact Or.inr hP
  | receiverSelect context index after last word side parity frame column first =>
    right
    change after.word.sender = y at hP
    change context.receiver = y
    rw [word] at hP
    exact hP
  | selectStation before after oldChoice newChoice edge choice =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    cases edge with
    | serial word => rw [word]; exact hP
    | pending refinement next =>
      obtain ⟨word,-⟩ := refinement
      rw [word]; exact hP
    | nextColumn word => rw [word]; exact hP
  | selectReset before after choice edge =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    rw [edge.1]; exact hP
  | selectReturn before after choice edge =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    rw [edge.1]; exact hP
  | selectDispatch => exact (hP : False).elim
  | dispatch => exact (hP : False).elim
  | dispatchOutgoing => exact (hP : False).elim
  | outgoing => exact (hP : False).elim
  | outgoingReceiver => exact (hP : False).elim

theorem claimOf_inv {y : Position 2} {s : AuthSource code hcode hseed} (hs : ClaimOf y s) :
    ∃ context : ReceiverContext code, s = .receiver context .claim ∧ context.receiver = y := by
  cases s with
  | receiver context role =>
    cases role <;> first | exact (hs : False).elim | exact ⟨context,rfl,hs⟩
  | selectStation => exact (hs : False).elim
  | selectReturn => exact (hs : False).elim
  | dispatch => exact (hs : False).elim
  | outgoing => exact (hs : False).elim

section State
variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- M4 §1 line 87: owner-`y` SELECT material has an earlier actual claim of `y`. -/
theorem selectPresent_claimPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    (h : SelectPresent ancestry y) : ClaimPresent ancestry y := by
  obtain ⟨child,hchild⟩ := h
  have hP : SelectDescent y (ancestry.registration child).source := by
    rcases hchild with ⟨role,choice,hreg,hy⟩ | ⟨role,choice,hreg,hy⟩
    · rw [hreg]; exact hy
    · rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (selectDescent_init y) (selectDescent_edge y) ancestry child hP
  obtain ⟨context,hreg,hy⟩ := claimOf_inv hQ
  exact ⟨c,context,hreg,hy⟩

end State

/-! ## 2. Dispatch and outgoing material descends from the owner's SELECT -/

section Owner
open R5StarOutgoingSource

theorem dispatch_piece_sender (p : Dispatch.SourcePiece) : p.word.sender = p.root.word.sender := by
  cases p <;> rfl

theorem dispatch_owner_root (r : Dispatch.Occurrence) : r.owner = r.source.root.word.sender :=
  dispatch_piece_sender r.source

theorem dispatch_pieceJoin_root {a b : Dispatch.SourcePiece} (h : Dispatch.PieceJoin a b) :
    a.root = b.root := by
  cases h <;> rfl

theorem dispatch_pending_root {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) : parent.source.root = child.source.root := by
  unfold Dispatch.PendingRefinement at h
  split at h
  · rename_i hp hc
    rw [hp,hc]
    exact h.1
  · exact h.elim

theorem dispatch_fanBranch_root {parent child : Dispatch.Occurrence}
    (h : Dispatch.FanBranch parent child) : parent.source.root = child.source.root := by
  unfold Dispatch.FanBranch at h
  split at h
  · rename_i hp hc
    rw [hp,hc]
    exact h.1
  · exact h.elim

/-- Every dispatch source edge keeps the owner. -/
theorem dispatch_successor_owner {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) : before.owner = after.owner := by
  rw [dispatch_owner_root,dispatch_owner_root]
  obtain ⟨graph,-⟩ := h
  cases graph with
  | serial source => rw [source]
  | pending index refine => rw [dispatch_pending_root refine]
  | join join => rw [dispatch_pieceJoin_root join]
  | fanBranch branch => rw [dispatch_fanBranch_root branch]

/-- The BF launcher of a FAN gate keeps the owner. -/
theorem dispatch_outgoing_owner {before : Dispatch.Occurrence} {after : Occurrence}
    (h : Dispatch.OutgoingSuccessor before after) : before.owner = after.owner := by
  obtain ⟨graph,-⟩ := h
  unfold Dispatch.OutgoingJoin at graph
  rw [dispatch_owner_root]
  unfold Occurrence.owner
  split at graph
  · rename_i root live bay word side odd column trace hp hc
    have e1 := congrArg (fun s => s.root.word.sender) hp
    have e2 := congrArg (fun s => s.context.word.sender) hc
    rw [e1,e2]
    show root.word.sender = word.sender
    rw [graph.1]
    rfl
  · exact graph.elim

/-- An outgoing handoff keeps the word sender. -/
theorem handoff_sender {piece : SourcePiece} {frame : NativeFrame} {ctx : RunContext}
    {f : NativeFrame} (h : piece.handoff frame = some (.outgoing ctx f)) :
    ctx.word.sender = piece.context.word.sender := by
  cases piece <;> simp only [SourcePiece.handoff, travelReceiver] at h <;>
    first
      | (cases h; rfl)
      | (cases h)
      | (split at h <;> first | (cases h; rfl) | (cases h))

theorem outgoing_pending_sender {parent child : Occurrence}
    (h : PendingRefinement parent child) :
    parent.source.context.word.sender = child.source.context.word.sender := by
  unfold PendingRefinement at h
  split at h
  · rename_i w d p c before w' d' p' c' after hp hc
    have e1 := congrArg (fun s => s.context.word.sender) hp
    have e2 := congrArg (fun s => s.context.word.sender) hc
    rw [e1,e2]
    show w.sender = w'.sender
    rw [h.1]
  · exact h.elim

/-- Every outgoing source edge keeps the owner. -/
theorem outgoing_successor_owner {before after : Occurrence}
    (h : SourceSuccessor before after) : before.owner = after.owner := by
  unfold Occurrence.owner
  obtain ⟨graph,-⟩ := h
  cases graph with
  | serial source => rw [source]
  | pending frame index refine => exact outgoing_pending_sender refine
  | join join => rw [PieceJoin.context_eq join]
  | handoff target => exact (handoff_sender target).symm

end Owner

/-- Owner-`y` dispatch, outgoing and SELECT-return material. -/
def PostDescent (y : Position 2) : AuthSource code hcode hseed → Prop
  | .selectReturn role _ => role.word.sender = y
  | .dispatch role => role.owner = y
  | .outgoing role => role.owner = y
  | _ => False

/-- An owner-`y` SELECT return. -/
def ReturnOf (y : Position 2) : AuthSource code hcode hseed → Prop
  | .selectReturn role _ => role.word.sender = y
  | _ => False

theorem postDescent_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : R5StarOutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : PostDescent y s) : ReturnOf y s := by
  cases s with
  | receiver context role => exact (hP : False).elim
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact hP
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

theorem postDescent_edge (y : Position 2) (ref : R5StarOutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : PostDescent y t) : ReturnOf y t ∨ PostDescent y s := by
  cases hedge with
  | receiver => exact (hP : False).elim
  | receiverSelect => exact (hP : False).elim
  | selectStation => exact (hP : False).elim
  | selectReset => exact Or.inl hP
  | selectReturn => exact Or.inl hP
  | selectDispatch before choice after root phase column trace piece body last word sender =>
    right
    change after.owner = y at hP
    change before.word.sender = y
    rw [dispatch_owner_root,piece] at hP
    rw [← sender]
    exact hP
  | dispatch before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_successor_owner edge]; exact hP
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

theorem returnOf_inv {y : Position 2} {s : AuthSource code hcode hseed} (hs : ReturnOf y s) :
    ∃ role choice, s = .selectReturn role choice ∧ role.word.sender = y := by
  cases s with
  | selectReturn role choice => exact ⟨role,choice,rfl,hs⟩
  | receiver => exact (hs : False).elim
  | selectStation => exact (hs : False).elim
  | dispatch => exact (hs : False).elim
  | outgoing => exact (hs : False).elim

section State2
variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Owner-`y` dispatch material has an earlier owner-`y` SELECT return. -/
theorem dispatch_selectPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    {child : history.NonseedOccurrence} {role : R5StarOutgoingSource.Dispatch.Occurrence}
    (hreg : (ancestry.registration child).source = .dispatch role) (hy : role.owner = y) :
    SelectPresent ancestry y := by
  have hP : PostDescent y (ancestry.registration child).source := by rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry child hP
  obtain ⟨r,ch,hr,hs⟩ := returnOf_inv hQ
  exact ⟨c,Or.inr ⟨r,ch,hr,hs⟩⟩

/-- Owner-`y` outgoing material has an earlier owner-`y` SELECT return. -/
theorem outgoing_selectPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    {child : history.NonseedOccurrence} {role : R5StarOutgoingSource.Occurrence}
    (hreg : (ancestry.registration child).source = .outgoing role) (hy : role.owner = y) :
    SelectPresent ancestry y := by
  have hP : PostDescent y (ancestry.registration child).source := by rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry child hP
  obtain ⟨r,ch,hr,hs⟩ := returnOf_inv hQ
  exact ⟨c,Or.inr ⟨r,ch,hr,hs⟩⟩

/-- Every registration of a history without owner-`y` SELECT material is
receiver material, foreign SELECT material, or foreign dispatch/outgoing material. -/
theorem owner_ne_of_noSelect {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    (hno : ¬SelectPresent ancestry y) (child : history.NonseedOccurrence) :
    (∀ role, (ancestry.registration child).source = .dispatch role → role.owner ≠ y) ∧
    (∀ role, (ancestry.registration child).source = .outgoing role → role.owner ≠ y) ∧
    (∀ role choice, (ancestry.registration child).source = .selectStation role choice →
      role.word.sender ≠ y) ∧
    (∀ role choice, (ancestry.registration child).source = .selectReturn role choice →
      role.word.sender ≠ y) :=
  ⟨fun role hreg hy => hno (dispatch_selectPresent hreg hy),
   fun role hreg hy => hno (outgoing_selectPresent hreg hy),
   fun role choice hreg hy => hno ⟨child,Or.inl ⟨role,choice,hreg,hy⟩⟩,
   fun role choice hreg hy => hno ⟨child,Or.inr ⟨role,choice,hreg,hy⟩⟩⟩

end State2

#print axioms exists_ancestor
#print axioms selectDescent_init
#print axioms selectDescent_edge
#print axioms claimOf_inv
#print axioms selectPresent_claimPresent
#print axioms dispatch_successor_owner
#print axioms dispatch_outgoing_owner
#print axioms handoff_sender
#print axioms outgoing_successor_owner
#print axioms postDescent_edge
#print axioms dispatch_selectPresent
#print axioms outgoing_selectPresent
#print axioms owner_ne_of_noSelect

end
end Tile.Section4.Round3.R5StarOwnerDescent
