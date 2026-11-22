/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Adm0

/-! Algebra for the existing chosen-record inclusions of M3 §5.
This module changes no source record or preservation relation. Identity and
composition retain the actual occurrence maps and chosen material atoms;
there is no direct-limit or tower assumption here. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.LineageTransport
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Prefix.DecoderWitness
universe u
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem receiverContext_id (context : ReceiverContext code) :
    SourceTransport.receiverContext id context = context := by
  cases context
  simp only [SourceTransport.receiverContext,WordVersion.reindex_id,EntryRef.reindex_id]

theorem receiverContext_comp (f g : Nat → Nat) (context : ReceiverContext code) :
    SourceTransport.receiverContext (g ∘ f) context =
      SourceTransport.receiverContext g (SourceTransport.receiverContext f context) := by
  cases context
  simp only [SourceTransport.receiverContext,WordVersion.reindex_comp,EntryRef.reindex_comp]

theorem selecting_id (role : SelectStationRole) (choice : Option EntryRef) :
    SourceTransport.Selecting id role role choice choice := by
  unfold SourceTransport.Selecting
  refine ⟨(WordVersion.reindex_id role.word).symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  cases choice <;> simp only [EntryRef.reindex_id,and_self]

theorem selecting_comp (f g : Nat → Nat) (first middle last : SelectStationRole)
    (firstChoice middleChoice lastChoice : Option EntryRef)
    (leading : SourceTransport.Selecting f first middle firstChoice middleChoice)
    (trailing : SourceTransport.Selecting g middle last middleChoice lastChoice) :
    SourceTransport.Selecting (g ∘ f) first last firstChoice lastChoice := by
  obtain ⟨wordA,sideA,oddA,frameA,columnA,slotA,stateA,prefixA,choiceA⟩ := leading
  obtain ⟨wordB,sideB,oddB,frameB,columnB,slotB,stateB,prefixB,choiceB⟩ := trailing
  refine ⟨?_,sideB.trans sideA,oddB.trans oddA,frameB.trans frameA,
    columnB.trans columnA,slotB.trans slotA,stateB.trans stateA,prefixB.trans prefixA,?_⟩
  · calc
      last.word = middle.word.reindex g := wordB
      _ = (first.word.reindex f).reindex g := congrArg (WordVersion.reindex g) wordA
      _ = first.word.reindex (g ∘ f) := (WordVersion.reindex_comp f g first.word).symm
  · cases firstChoice with
    | none =>
        obtain ⟨middleNone,seenA⟩ := choiceA
        rw [middleNone] at choiceB
        exact ⟨choiceB.1,seenA.trans choiceB.2⟩
    | some ref =>
        obtain ⟨middleSome,rowA⟩ := choiceA
        rw [middleSome] at choiceB
        refine ⟨?_,choiceB.2.trans rowA⟩
        exact choiceB.1.trans (congrArg some (EntryRef.reindex_comp f g ref).symm)

theorem returning_id (role : SelectReturnRole) :
    SourceTransport.Returning id role role := by
  unfold SourceTransport.Returning
  exact ⟨(WordVersion.reindex_id role.word).symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem returning_comp (f g : Nat → Nat) (first middle last : SelectReturnRole)
    (leading : SourceTransport.Returning f first middle)
    (trailing : SourceTransport.Returning g middle last) :
    SourceTransport.Returning (g ∘ f) first last := by
  obtain ⟨wordA,sideA,oddA,frameA,extraA,indexA,columnA,keyA,stateA,prefixA,rowA⟩ := leading
  obtain ⟨wordB,sideB,oddB,frameB,extraB,indexB,columnB,keyB,stateB,prefixB,rowB⟩ := trailing
  refine ⟨?_,sideB.trans sideA,oddB.trans oddA,frameB.trans frameA,
    extraB.trans extraA,indexB.trans indexA,columnB.trans columnA,keyB.trans keyA,
    stateB.trans stateA,prefixB.trans prefixA,rowB.trans rowA⟩
  calc
    last.word = middle.word.reindex g := wordB
    _ = (first.word.reindex f).reindex g := congrArg (WordVersion.reindex g) wordA
    _ = first.word.reindex (g ∘ f) := (WordVersion.reindex_comp f g first.word).symm

/-- Physical lookup transport composes without any monotonicity assumption
on unrelated old birth ranks. -/
def historyIdentity {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) : history.Embedding history where
  rankMap := id
  lookup_preserved := by intro n position tile bound; exact bound

def historyComposition {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    (leading : before.Embedding intermediate) (trailing : intermediate.Embedding after) :
    before.Embedding after where
  rankMap := trailing.rankMap ∘ leading.rankMap
  lookup_preserved := by
    intro n position tile bound
    exact trailing.lookup_preserved (leading.rankMap n) position tile
      (leading.lookup_preserved n position tile bound)

theorem atom_id {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    (atom : history.EarlierAtom child) : CertificateTransport.Atom id atom atom := by
  exact ⟨(EntryRef.reindex_id atom.ref).symm,rfl,rfl⟩

theorem atom_comp {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
    {c : after.NonseedOccurrence}
    {oldAtom : before.EarlierAtom a} {midAtom : intermediate.EarlierAtom b}
    {newAtom : after.EarlierAtom c} (f g : Nat → Nat)
    (leading : CertificateTransport.Atom f oldAtom midAtom)
    (trailing : CertificateTransport.Atom g midAtom newAtom) :
    CertificateTransport.Atom (g ∘ f) oldAtom newAtom := by
  obtain ⟨refA,posA,tileA⟩ := leading
  obtain ⟨refB,posB,tileB⟩ := trailing
  refine ⟨?_,posB.trans posA,tileB.trans tileA⟩
  calc
    newAtom.ref = midAtom.ref.reindex g := refB
    _ = (oldAtom.ref.reindex f).reindex g := congrArg (EntryRef.reindex g) refA
    _ = oldAtom.ref.reindex (g ∘ f) := (EntryRef.reindex_comp f g oldAtom.ref).symm


theorem commit_id {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {owner : Position 2} (commit : DecoratedCommit history child owner) :
    CertificateTransport.Commit id commit commit := by
  unfold CertificateTransport.Commit
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro cell oldMember newMember
  exact atom_id (commitAtom commit cell oldMember)

theorem commit_comp {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
    {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}
    {oldCommit : DecoratedCommit before a ownerA}
    {midCommit : DecoratedCommit intermediate b ownerB}
    {newCommit : DecoratedCommit after c ownerC} (f g : Nat → Nat)
    (leading : CertificateTransport.Commit f oldCommit midCommit)
    (trailing : CertificateTransport.Commit g midCommit newCommit) :
    CertificateTransport.Commit (g ∘ f) oldCommit newCommit := by
  unfold CertificateTransport.Commit at leading trailing ⊢
  obtain ⟨ownerEqA,tileA,selectionA,cellsA,atomsA⟩ := leading
  obtain ⟨ownerEqB,tileB,selectionB,cellsB,atomsB⟩ := trailing
  refine ⟨ownerEqB.trans ownerEqA,tileB.trans tileA,selectionB.trans selectionA,
    cellsB.trans cellsA,?_⟩
  intro cell oldMember newMember
  have middleMember : midCommit.commit.witness.ContainsCell cell := by
    simpa only [ExactDecoderWitness.ContainsCell,cellsA] using oldMember
  exact atom_comp f g (atomsA cell oldMember middleMember) (atomsB cell middleMember newMember)

theorem decoration_id {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {parentOwner childOwner : Position 2}
    (decoration : ParentDecoration history child parentOwner childOwner) :
    CertificateTransport.Decoration id decoration decoration := by
  unfold CertificateTransport.Decoration
  refine ⟨rfl,rfl,?_⟩
  cases decoration with
  | same equal => trivial
  | represented commit => exact commit_id commit

theorem decoration_comp {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
    {c : after.NonseedOccurrence}
    {parentA childA parentB childB parentC childC : Position 2}
    {oldDecoration : ParentDecoration before a parentA childA}
    {midDecoration : ParentDecoration intermediate b parentB childB}
    {newDecoration : ParentDecoration after c parentC childC} (f g : Nat → Nat)
    (leading : CertificateTransport.Decoration f oldDecoration midDecoration)
    (trailing : CertificateTransport.Decoration g midDecoration newDecoration) :
    CertificateTransport.Decoration (g ∘ f) oldDecoration newDecoration := by
  unfold CertificateTransport.Decoration at leading trailing ⊢
  obtain ⟨parentEqA,childEqA,leading⟩ := leading
  obtain ⟨parentEqB,childEqB,trailing⟩ := trailing
  refine ⟨parentEqB.trans parentEqA,childEqB.trans childEqA,?_⟩
  cases oldDecoration with
  | same oldEqual =>
      cases midDecoration with
      | represented midCommit => exact False.elim leading
      | same midEqual =>
          cases newDecoration with
          | same newEqual => trivial
          | represented newCommit => exact False.elim trailing
  | represented oldCommit =>
      cases midDecoration with
      | same midEqual => exact False.elim leading
      | represented midCommit =>
          cases newDecoration with
          | same newEqual => exact False.elim trailing
          | represented newCommit => exact commit_comp f g leading trailing



/-- Identity reindexing changes no native source parameter. The cases are
only the declared source sum and the seed/birth anchor constructors. -/
theorem outgoingPiece_id (piece : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    SourceTransport.outgoingPiece id piece = piece := by
  cases piece <;> (try cases_type* DelayRun) <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem dispatchPiece_id (piece : Dispatch.SourcePiece) :
    SourceTransport.dispatchPiece id piece = piece := by
  cases piece <;> cases_type* Dispatch.Root <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem outgoing_id (occurrence : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) :
    SourceTransport.Outgoing id occurrence occurrence := by
  unfold SourceTransport.Outgoing
  refine ⟨(EntryRef.reindex_id occurrence.ref).symm,
    (EntryRef.reindex_id occurrence.parent).symm,rfl,rfl,
    Or.inl ⟨(outgoingPiece_id occurrence.source).symm,?_⟩⟩
  cases occurrence.choice <;> simp only [Option.map_none,Option.map_some,EntryRef.reindex_id]

theorem dispatching_id (occurrence : Dispatch.Occurrence) :
    SourceTransport.Dispatching id occurrence occurrence := by
  unfold SourceTransport.Dispatching
  refine ⟨(EntryRef.reindex_id occurrence.ref).symm,
    (EntryRef.reindex_id occurrence.parent).symm,rfl,
    Or.inl ⟨(dispatchPiece_id occurrence.source).symm,?_⟩⟩
  cases occurrence.choice <;> simp only [Option.map_none,Option.map_some,EntryRef.reindex_id]

theorem source_id (source : AuthSource code hcode hseed) :
    SourceTransport.Source id source source := by
  cases source with
  | receiver context role => exact ⟨(receiverContext_id context).symm,rfl⟩
  | selectStation role choice => exact selecting_id role choice
  | selectReturn role choice => exact ⟨returning_id role,(EntryRef.reindex_id choice).symm⟩
  | dispatch occurrence => exact dispatching_id occurrence
  | outgoing occurrence => exact outgoing_id occurrence


open Tile.Construction.Prefix.Source.SourceTransport

/-- Reindexing only changes the two rooted references, not native moves. -/
theorem dispatchRoot_comp (f g : Nat → Nat) (root : Dispatch.Root) :
    dispatchRoot (g ∘ f) root = dispatchRoot g (dispatchRoot f root) := by
  cases root <;> cases_type* WordVersion <;> cases_type* EntryRef <;> rfl

theorem outgoingPiece_comp (f g : Nat → Nat) (piece :
    Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outgoingPiece (g ∘ f) piece = outgoingPiece g (outgoingPiece f piece) := by
  cases piece <;> (try cases_type* DelayRun) <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem dispatchPiece_comp (f g : Nat → Nat) (piece : Dispatch.SourcePiece) :
    dispatchPiece (g ∘ f) piece = dispatchPiece g (dispatchPiece f piece) := by
  cases piece <;> cases_type* Dispatch.Root <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem outgoing_moves_reindex (f : Nat → Nat)
    (piece : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) (turn : Fin 4) :
    (outgoingPiece f piece).moves turn = piece.moves turn := by
  cases piece <;> rfl

theorem dispatch_moves_reindex (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (dispatchPiece f piece).moves = piece.moves := by
  cases piece <;> rfl

/-- The pending relation observes these exact fields, with no prospective
row commitment. These tuples are proof views of the existing source sum. -/
abbrev OutView := WordVersion × Fin 4 × Bool × Nat × Nat × List Bool
abbrev DispView := Dispatch.Root × Nat × Nat × Nat × List Bool

def outViewReindex (f : Nat → Nat) (view : OutView) : OutView :=
  ⟨view.1.reindex f,view.2⟩

def dispViewReindex (f : Nat → Nat) (view : DispView) : DispView :=
  ⟨dispatchRoot f view.1,view.2⟩

def outView : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece → Option OutView
  | .outStation word side odd column trace =>
      some ⟨word,side,odd,column.val,trace.state,trace.writtenPrefix⟩
  | _ => none

def dispView : Dispatch.SourcePiece → Option DispView
  | .cbpStation root phase column trace =>
      some ⟨root,phase.val,column.val,trace.state,trace.writtenPrefix⟩
  | _ => none

theorem pendingOut_iff (f : Nat → Nat)
    (a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) :
    PendingOutgoing f a b ↔
      (∃ v : OutView,
        outView a.source = some v ∧
        outView b.source = some (outViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      (a.source.moves a.frame.turn).take (a.index.val + 1) =
        (b.source.moves b.frame.turn).take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, fa, fca, nwa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, fb, fcb, nwb, ib, chb, ceb⟩
  -- Eliminate non-station sources before splitting the other source.
  -- Only the station/station leaf needs tuple injectivity.
  cases sa <;> try (solve | simp only [PendingOutgoing,outView,reduceCtorEq,
    false_and,and_false,exists_false])
  all_goals cases sb <;>
    simp [PendingOutgoing, outView, outViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem pendingDisp_iff (f : Nat → Nat)
    (a b : Dispatch.Occurrence) :
    PendingDispatch f a b ↔
      (∃ v : DispView,
        dispView a.source = some v ∧
        dispView b.source = some (dispViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      a.source.moves.take (a.index.val + 1) =
        b.source.moves.take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, ib, chb, ceb⟩
  cases sa <;> cases sb <;>
    simp [PendingDispatch, dispView, dispViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem outView_piece (f : Nat → Nat)
    (p : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outView (outgoingPiece f p) =
      (outView p).map (outViewReindex f) := by
  cases p <;> rfl

theorem dispView_piece (f : Nat → Nat) (p : Dispatch.SourcePiece) :
    dispView (dispatchPiece f p) =
      (dispView p).map (dispViewReindex f) := by
  cases p <;> rfl

theorem outViewReindex_comp (f g : Nat → Nat) (v : OutView) :
    outViewReindex (g ∘ f) v = outViewReindex g (outViewReindex f v) := by
  rcases v with ⟨word,rest⟩
  simp only [outViewReindex, WordVersion.reindex_comp]

theorem dispViewReindex_comp (f g : Nat → Nat) (v : DispView) :
    dispViewReindex (g ∘ f) v = dispViewReindex g (dispViewReindex f v) := by
  rcases v with ⟨root,rest⟩
  simp only [dispViewReindex, dispatchRoot_comp]

theorem outView_option_comp (f g : Nat → Nat) (o : Option OutView) :
    (o.map (outViewReindex f)).map (outViewReindex g) =
      o.map (outViewReindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some v => simp [outViewReindex_comp]

theorem dispView_option_comp (f g : Nat → Nat) (o : Option DispView) :
    (o.map (dispViewReindex f)).map (dispViewReindex g) =
      o.map (dispViewReindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some v => simp [dispViewReindex_comp]

theorem ref_option_comp (f g : Nat → Nat) (o : Option EntryRef) :
    (o.map (EntryRef.reindex f)).map (EntryRef.reindex g) =
      o.map (EntryRef.reindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some r => simp [EntryRef.reindex_comp]

theorem ref_option_map_none (f : Nat → Nat) (o : Option EntryRef) :
    o.map (EntryRef.reindex f) = none ↔ o = none := by
  cases o <;> simp


theorem out_step_view (f : Nat → Nat) {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    outView b.source = (outView a.source).map (outViewReindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact (by simpa [hs.1] using outView_piece f a.source)
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem out_step_choice (f : Nat → Nat)
    {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨_, ha, hb, _⟩
    simp [ha, hb]

theorem out_step_seen (f : Nat → Nat) {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    (a.source.moves a.frame.turn).take (a.index.val+1) =
      (b.source.moves b.frame.turn).take (b.index.val+1) := by
  rcases h with ⟨_, _, hframe, hidx, hs | hp⟩
  · calc
      (a.source.moves a.frame.turn).take (a.index.val+1) =
          ((outgoingPiece f a.source).moves a.frame.turn).take
            (a.index.val+1) := by rw [outgoing_moves_reindex]
      _ = (b.source.moves b.frame.turn).take (b.index.val+1) := by
          simp [hs.1, hframe, hidx]
  · exact ((pendingOut_iff f a b).mp hp).2.2.2

theorem disp_step_view (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    dispView b.source = (dispView a.source).map (dispViewReindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · simpa [hs.1] using dispView_piece f a.source
  · rcases (pendingDisp_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem disp_step_choice (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingDisp_iff f a b).mp hp with ⟨_, ha, hb, _⟩
    simp [ha, hb]

theorem disp_step_seen (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    a.source.moves.take (a.index.val+1) =
      b.source.moves.take (b.index.val+1) := by
  rcases h with ⟨_, _, hidx, hs | hp⟩
  · calc
      a.source.moves.take (a.index.val+1) =
          (dispatchPiece f a.source).moves.take (a.index.val+1) := by
            rw [dispatch_moves_reindex]
      _ = b.source.moves.take (b.index.val+1) := by
            simp [hs.1, hidx]
  · exact ((pendingDisp_iff f a b).mp hp).2.2.2

theorem out_pending_close (f g : Nat → Nat)
    (a b c : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hvAB : outView b.source =
      (outView a.source).map (outViewReindex f))
    (hvAC : outView c.source =
      (outView a.source).map (outViewReindex (g ∘ f)))
    (hcAC : c.choice =
      a.choice.map (EntryRef.reindex (g ∘ f)))
    (hseenAC :
      (a.source.moves a.frame.turn).take (a.index.val+1) =
        (c.source.moves c.frame.turn).take (c.index.val+1))
    (hbSome : (outView b.source).isSome = true)
    (hcNone : c.choice = none) :
    PendingOutgoing (g ∘ f) a c := by
  cases ha : outView a.source with
  | none =>
      have hbNone : outView b.source = none := by
        simpa [ha] using hvAB
      have bad : False := by simpa [hbNone] using hbSome
      exact False.elim bad
  | some v =>
      have hcView :
          outView c.source = some (outViewReindex (g ∘ f) v) := by
        simpa [ha] using hvAC
      have haNone : a.choice = none :=
        (ref_option_map_none (g ∘ f) a.choice).mp
          (hcAC.symm.trans hcNone)
      exact (pendingOut_iff (g ∘ f) a c).2
        ⟨⟨v, ha, hcView⟩, haNone, hcNone, hseenAC⟩

theorem disp_pending_close (f g : Nat → Nat)
    (a b c : Dispatch.Occurrence)
    (hvAB : dispView b.source =
      (dispView a.source).map (dispViewReindex f))
    (hvAC : dispView c.source =
      (dispView a.source).map (dispViewReindex (g ∘ f)))
    (hcAC : c.choice =
      a.choice.map (EntryRef.reindex (g ∘ f)))
    (hseenAC :
      a.source.moves.take (a.index.val+1) =
        c.source.moves.take (c.index.val+1))
    (hbSome : (dispView b.source).isSome = true)
    (hcNone : c.choice = none) :
    PendingDispatch (g ∘ f) a c := by
  cases ha : dispView a.source with
  | none =>
      have hbNone : dispView b.source = none := by
        simpa [ha] using hvAB
      have bad : False := by simpa [hbNone] using hbSome
      exact False.elim bad
  | some v =>
      have hcView :
          dispView c.source = some (dispViewReindex (g ∘ f) v) := by
        simpa [ha] using hvAC
      have haNone : a.choice = none :=
        (ref_option_map_none (g ∘ f) a.choice).mp
          (hcAC.symm.trans hcNone)
      exact (pendingDisp_iff (g ∘ f) a c).2
        ⟨⟨v, ha, hcView⟩, haNone, hcNone, hseenAC⟩

theorem outgoing_comp (f g : Nat → Nat)
    (a b c : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hab : Outgoing f a b) (hbc : Outgoing g b c) :
    Outgoing (g ∘ f) a c := by
  have hvAB := out_step_view f hab
  have hvBC := out_step_view g hbc
  have hchAB := out_step_choice f hab
  have hchBC := out_step_choice g hbc
  have hseenAC := (out_step_seen f hab).trans (out_step_seen g hbc)
  have hvAC :
      outView c.source =
        (outView a.source).map (outViewReindex (g ∘ f)) := by
    calc
      outView c.source =
          (outView b.source).map (outViewReindex g) := hvBC
      _ = ((outView a.source).map (outViewReindex f)).map
            (outViewReindex g) := by rw [hvAB]
      _ = (outView a.source).map (outViewReindex (g ∘ f)) :=
            outView_option_comp f g (outView a.source)
  have hchAC :
      c.choice = a.choice.map (EntryRef.reindex (g ∘ f)) := by
    calc
      c.choice = b.choice.map (EntryRef.reindex g) := hchBC
      _ = (a.choice.map (EntryRef.reindex f)).map
            (EntryRef.reindex g) := by rw [hchAB]
      _ = a.choice.map (EntryRef.reindex (g ∘ f)) :=
            ref_option_comp f g a.choice
  rcases hab with ⟨habR, habP, habF, habI, ab⟩
  rcases hbc with ⟨hbcR, hbcP, hbcF, hbcI, bc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      c.ref = b.ref.reindex g := hbcR
      _ = (a.ref.reindex f).reindex g := by rw [habR]
      _ = a.ref.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.ref).symm
  · calc
      c.parent = b.parent.reindex g := hbcP
      _ = (a.parent.reindex f).reindex g := by rw [habP]
      _ = a.parent.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.parent).symm
  · exact hbcF.trans habF
  · exact hbcI.trans habI
  · rcases ab with ⟨hsAB, _⟩ | hpAB
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · left
        constructor
        · calc
            c.source = outgoingPiece g b.source := hsBC
            _ = outgoingPiece g (outgoingPiece f a.source) := by rw [hsAB]
            _ = outgoingPiece (g ∘ f) a.source :=
                (outgoingPiece_comp f g a.source).symm
        · exact hchAC
      · right
        rcases (pendingOut_iff g b c).mp hpBC with
          ⟨⟨v, hbV, hcV⟩, hbNone, hcNone, hseenBC⟩
        have hbSome : (outView b.source).isSome = true := by
          simp [hbV]
        exact out_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · right
        rcases (pendingOut_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        have hbSome : (outView b.source).isSome = true := by
          simp [hbV]
        have hcNone : c.choice = none := by
          simpa [hbNone] using hchBC
        exact out_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
      · right
        rcases (pendingOut_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        rcases (pendingOut_iff g b c).mp hpBC with
          ⟨⟨v', hbV', hcV⟩, hbNone', hcNone, hseenBC⟩
        have hbSome : (outView b.source).isSome = true := by
          simp [hbV]
        exact out_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone

theorem dispatching_comp (f g : Nat → Nat)
    (a b c : Dispatch.Occurrence)
    (hab : Dispatching f a b) (hbc : Dispatching g b c) :
    Dispatching (g ∘ f) a c := by
  have hvAB := disp_step_view f hab
  have hvBC := disp_step_view g hbc
  have hchAB := disp_step_choice f hab
  have hchBC := disp_step_choice g hbc
  have hseenAC := (disp_step_seen f hab).trans (disp_step_seen g hbc)
  have hvAC :
      dispView c.source =
        (dispView a.source).map (dispViewReindex (g ∘ f)) := by
    calc
      dispView c.source =
          (dispView b.source).map (dispViewReindex g) := hvBC
      _ = ((dispView a.source).map (dispViewReindex f)).map
            (dispViewReindex g) := by rw [hvAB]
      _ = (dispView a.source).map (dispViewReindex (g ∘ f)) :=
            dispView_option_comp f g (dispView a.source)
  have hchAC :
      c.choice = a.choice.map (EntryRef.reindex (g ∘ f)) := by
    calc
      c.choice = b.choice.map (EntryRef.reindex g) := hchBC
      _ = (a.choice.map (EntryRef.reindex f)).map
            (EntryRef.reindex g) := by rw [hchAB]
      _ = a.choice.map (EntryRef.reindex (g ∘ f)) :=
            ref_option_comp f g a.choice
  rcases hab with ⟨habR, habP, habI, ab⟩
  rcases hbc with ⟨hbcR, hbcP, hbcI, bc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      c.ref = b.ref.reindex g := hbcR
      _ = (a.ref.reindex f).reindex g := by rw [habR]
      _ = a.ref.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.ref).symm
  · calc
      c.parent = b.parent.reindex g := hbcP
      _ = (a.parent.reindex f).reindex g := by rw [habP]
      _ = a.parent.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.parent).symm
  · exact hbcI.trans habI
  · rcases ab with ⟨hsAB, _⟩ | hpAB
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · left
        constructor
        · calc
            c.source = dispatchPiece g b.source := hsBC
            _ = dispatchPiece g (dispatchPiece f a.source) := by rw [hsAB]
            _ = dispatchPiece (g ∘ f) a.source :=
                (dispatchPiece_comp f g a.source).symm
        · exact hchAC
      · right
        rcases (pendingDisp_iff g b c).mp hpBC with
          ⟨⟨v, hbV, hcV⟩, hbNone, hcNone, hseenBC⟩
        have hbSome : (dispView b.source).isSome = true := by
          simp [hbV]
        exact disp_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · right
        rcases (pendingDisp_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        have hbSome : (dispView b.source).isSome = true := by
          simp [hbV]
        have hcNone : c.choice = none := by
          simpa [hbNone] using hchBC
        exact disp_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
      · right
        rcases (pendingDisp_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        rcases (pendingDisp_iff g b c).mp hpBC with
          ⟨⟨v', hbV', hcV⟩, hbNone', hcNone, hseenBC⟩
        have hbSome : (dispView b.source).isSome = true := by
          simp [hbV]
        exact disp_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone

/-- Composition for the fixed authenticated sum uses its actual five
constructors; the native source branches retain their pending refinements. -/
theorem source_comp (f g : Nat → Nat) (first middle last : AuthSource code hcode hseed)
    (leading : SourceTransport.Source f first middle)
    (trailing : SourceTransport.Source g middle last) :
    SourceTransport.Source (g ∘ f) first last := by
  cases first <;> cases middle
  all_goals simp only [SourceTransport.Source] at leading
  all_goals try contradiction
  all_goals cases last
  all_goals simp only [SourceTransport.Source] at trailing ⊢
  all_goals try contradiction
  case receiver.receiver.receiver contextA roleA contextB roleB contextC roleC =>
    refine ⟨?_,trailing.2.trans leading.2⟩
    calc
      contextC = SourceTransport.receiverContext g contextB := trailing.1
      _ = SourceTransport.receiverContext g (SourceTransport.receiverContext f contextA) :=
        congrArg (SourceTransport.receiverContext g) leading.1
      _ = SourceTransport.receiverContext (g ∘ f) contextA :=
        (receiverContext_comp f g contextA).symm
  case selectStation.selectStation.selectStation roleA choiceA roleB choiceB roleC choiceC =>
    exact selecting_comp f g roleA roleB roleC choiceA choiceB choiceC leading trailing
  case selectReturn.selectReturn.selectReturn roleA choiceA roleB choiceB roleC choiceC =>
    refine ⟨returning_comp f g roleA roleB roleC leading.1 trailing.1,?_⟩
    calc
      choiceC = choiceB.reindex g := trailing.2
      _ = (choiceA.reindex f).reindex g := congrArg (EntryRef.reindex g) leading.2
      _ = choiceA.reindex (g ∘ f) := (EntryRef.reindex_comp f g choiceA).symm
  case dispatch.dispatch.dispatch occurrenceA occurrenceB occurrenceC =>
    exact dispatching_comp f g occurrenceA occurrenceB occurrenceC leading trailing
  case outgoing.outgoing.outgoing occurrenceA occurrenceB occurrenceC =>
    exact outgoing_comp f g occurrenceA occurrenceB occurrenceC leading trailing

section RecordTransport
variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

theorem registered_id {source : AuthSource code hcode hseed}
    (registered : SourceMaterial.RegisteredEarlier ancestryA a ownerA source) :
    CertificateTransport.Registered id id registered registered := by
  exact ⟨rfl,source_id source,decoration_id registered.decoration⟩

theorem registered_comp {sourceA sourceB sourceC : AuthSource code hcode hseed}
    {oldRegistered : SourceMaterial.RegisteredEarlier ancestryA a ownerA sourceA}
    {midRegistered : SourceMaterial.RegisteredEarlier ancestryB b ownerB sourceB}
    {newRegistered : SourceMaterial.RegisteredEarlier ancestryC c ownerC sourceC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Registered f occA oldRegistered midRegistered)
    (trailing : CertificateTransport.Registered g occB midRegistered newRegistered) :
    CertificateTransport.Registered (g ∘ f) (occB ∘ occA) oldRegistered newRegistered := by
  obtain ⟨occEqA,sourceA,decorationA⟩ := leading
  obtain ⟨occEqB,sourceB,decorationB⟩ := trailing
  exact ⟨occEqB.trans (congrArg occB occEqA),source_comp f g _ _ _ sourceA sourceB,
    decoration_comp f g decorationA decorationB⟩

theorem realized_id {target : SourceMaterial.Stage code} {need : SourceMaterial.Need}
    {recipe : SourceMaterial.Recipe code hcode hseed target need}
    (realized : SourceMaterial.Realized ancestryA a ownerA recipe) :
    CertificateTransport.Realized id id realized realized := by
  unfold CertificateTransport.Realized
  refine ⟨?_,?_,?_,?_⟩
  · cases writer : recipe.writer <;> simp only [source_id]
  · induction recipe.auxiliary with
    | nil => exact .nil
    | cons source rest ih => exact .cons (source_id source) ih
  · intro oldSource oldWriter newSource newWriter
    have equal : oldSource = newSource := Option.some.inj (oldWriter.symm.trans newWriter)
    subst newSource
    exact registered_id (realized.writer oldSource oldWriter)
  · intro source member
    exact ⟨source,member,registered_id (realized.auxiliary source member)⟩

theorem realized_comp {targetA targetB targetC : SourceMaterial.Stage code}
    {needA needB needC : SourceMaterial.Need}
    {recipeA : SourceMaterial.Recipe code hcode hseed targetA needA}
    {recipeB : SourceMaterial.Recipe code hcode hseed targetB needB}
    {recipeC : SourceMaterial.Recipe code hcode hseed targetC needC}
    {oldRealized : SourceMaterial.Realized ancestryA a ownerA recipeA}
    {midRealized : SourceMaterial.Realized ancestryB b ownerB recipeB}
    {newRealized : SourceMaterial.Realized ancestryC c ownerC recipeC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Realized f occA oldRealized midRealized)
    (trailing : CertificateTransport.Realized g occB midRealized newRealized) :
    CertificateTransport.Realized (g ∘ f) (occB ∘ occA) oldRealized newRealized := by
  obtain ⟨writerA,auxiliaryA,registeredA,witnessA⟩ := leading
  obtain ⟨writerB,auxiliaryB,registeredB,witnessB⟩ := trailing
  refine ⟨?_,?_,?_,?_⟩
  · cases optionA : recipeA.writer <;> cases optionB : recipeB.writer <;>
      cases optionC : recipeC.writer
    all_goals simp only [optionA,optionB,optionC] at writerA writerB ⊢
    all_goals exact source_comp f g _ _ _ writerA writerB
  · have composeLists : ∀ (xs ys zs : List (AuthSource code hcode hseed)),
        List.Forall₂ (SourceTransport.Source f) xs ys →
        List.Forall₂ (SourceTransport.Source g) ys zs →
        List.Forall₂ (SourceTransport.Source (g ∘ f)) xs zs := by
      intro xs ys zs relatedA relatedB
      induction relatedA generalizing zs with
      | nil => cases relatedB; exact .nil
      | cons relation rest ih =>
          cases relatedB with
          | cons relationB restB =>
              exact .cons (source_comp f g _ _ _ relation relationB) (ih _ restB)
    exact composeLists _ _ _ auxiliaryA auxiliaryB
  · intro oldSource oldWriter newSource newWriter
    cases middleWriter : recipeB.writer with
    | none => simp only [oldWriter,middleWriter] at writerA
    | some middleSource =>
        exact registered_comp f g occA occB
          (registeredA oldSource oldWriter middleSource middleWriter)
          (registeredB middleSource middleWriter newSource newWriter)
  · intro source member
    obtain ⟨middleSource,middleMember,relatedA⟩ := witnessA source member
    obtain ⟨newSource,newMember,relatedB⟩ := witnessB middleSource middleMember
    exact ⟨newSource,newMember,registered_comp f g occA occB relatedA relatedB⟩

theorem material_id {target : SourceMaterial.Stage code}
    (material : SourceMaterial.EntryMaterial ancestryA a target) :
    CertificateTransport.Material id id material material := by
  unfold CertificateTransport.Material
  refine ⟨rfl,rfl,?_⟩
  intro oldIndex newIndex equal
  have same : newIndex = oldIndex := Fin.ext equal
  subst newIndex
  exact realized_id (material.realized oldIndex)

theorem material_comp {targetA targetB targetC : SourceMaterial.Stage code}
    {oldMaterial : SourceMaterial.EntryMaterial ancestryA a targetA}
    {midMaterial : SourceMaterial.EntryMaterial ancestryB b targetB}
    {newMaterial : SourceMaterial.EntryMaterial ancestryC c targetC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Material f occA oldMaterial midMaterial)
    (trailing : CertificateTransport.Material g occB midMaterial newMaterial) :
    CertificateTransport.Material (g ∘ f) (occB ∘ occA) oldMaterial newMaterial := by
  obtain ⟨entryA,needsA,realizedA⟩ := leading
  obtain ⟨entryB,needsB,realizedB⟩ := trailing
  refine ⟨entryB.trans (congrArg occB entryA),needsB.trans needsA,?_⟩
  intro oldIndex newIndex equal
  let middleIndex : Fin (SourceMaterial.needs hcode hseed targetB).length :=
    ⟨oldIndex.val,by rw [needsA]; exact oldIndex.isLt⟩
  exact realized_comp f g occA occB (realizedA oldIndex middleIndex rfl)
    (realizedB middleIndex newIndex equal)

end RecordTransport


/-- The identity keeps the actual history, every source presentation, and
all particular parent/material witnesses. -/
def sourceEmbeddingIdentity {finish : (simulator code hcode hseed).State}
    (certificate : SourceCertificate code hcode hseed finish) :
    SourceEmbedding certificate certificate where
  history := historyIdentity certificate.history
  occurrence := id
  rank_eq := by intro child; rfl
  node_eq := by intro child; rfl
  alias_eq := by intro child; rfl
  source := by intro child; exact source_id _
  parent := by intro child; exact atom_id _
  direction := by intro child; rfl
  parent_occurrence := by intro child parent bound; exact bound
  parent_decoration := by intro child parent oldParent newParent; exact decoration_id _
  material := by
    intro child target oldStage
    exact ⟨target,oldStage,material_id _⟩

/-- Compose the two actual occurrence maps and their chosen-record
transports. No order on unrelated birth ranks is introduced. -/
def sourceEmbeddingComposition {first middle last : (simulator code hcode hseed).State}
    {before : SourceCertificate code hcode hseed first}
    {intermediate : SourceCertificate code hcode hseed middle}
    {after : SourceCertificate code hcode hseed last}
    (leading : SourceEmbedding before intermediate) (trailing :
        SourceEmbedding intermediate after) :
    SourceEmbedding before after where
  history := historyComposition leading.history trailing.history
  occurrence := trailing.occurrence ∘ leading.occurrence
  rank_eq := by
    intro child
    exact (trailing.rank_eq (leading.occurrence child)).trans
      (congrArg trailing.history.rankMap (leading.rank_eq child))
  node_eq := by
    intro child
    exact (trailing.node_eq (leading.occurrence child)).trans (leading.node_eq child)
  alias_eq := by
    intro child
    exact (trailing.alias_eq (leading.occurrence child)).trans (leading.alias_eq child)
  source := by
    intro child
    exact source_comp leading.history.rankMap trailing.history.rankMap _ _ _
      (leading.source child) (trailing.source (leading.occurrence child))
  parent := by
    intro child
    exact atom_comp leading.history.rankMap trailing.history.rankMap
      (leading.parent child) (trailing.parent (leading.occurrence child))
  direction := by
    intro child
    exact (trailing.direction (leading.occurrence child)).trans (leading.direction child)
  parent_occurrence := by
    intro child parent oldParent
    exact trailing.parent_occurrence (leading.occurrence child) (leading.occurrence parent)
      (leading.parent_occurrence child parent oldParent)
  parent_decoration := by
    intro child parent oldParent newParent
    have middleParent := leading.parent_occurrence child parent oldParent
    exact decoration_comp leading.history.rankMap trailing.history.rankMap
      (leading.parent_decoration child parent oldParent middleParent)
      (trailing.parent_decoration (leading.occurrence child) (leading.occurrence parent)
        middleParent newParent)
  material := by
    intro child target oldStage
    obtain ⟨middleTarget,middleStage,leadingMaterial⟩ := leading.material child target oldStage
    obtain ⟨newTarget,newStage,trailingMaterial⟩ :=
      trailing.material (leading.occurrence child) middleTarget middleStage
    exact ⟨newTarget,newStage,material_comp leading.history.rankMap trailing.history.rankMap
      leading.occurrence trailing.occurrence leadingMaterial trailingMaterial⟩

end
end Tile.Construction.Tower.LineageTransport

#check Tile.Construction.Tower.LineageTransport.receiverContext_id
#print axioms Tile.Construction.Tower.LineageTransport.receiverContext_id
#check Tile.Construction.Tower.LineageTransport.receiverContext_comp
#print axioms Tile.Construction.Tower.LineageTransport.receiverContext_comp
#check Tile.Construction.Tower.LineageTransport.selecting_id
#print axioms Tile.Construction.Tower.LineageTransport.selecting_id
#check Tile.Construction.Tower.LineageTransport.selecting_comp
#print axioms Tile.Construction.Tower.LineageTransport.selecting_comp
#check Tile.Construction.Tower.LineageTransport.returning_id
#print axioms Tile.Construction.Tower.LineageTransport.returning_id
#check Tile.Construction.Tower.LineageTransport.returning_comp
#print axioms Tile.Construction.Tower.LineageTransport.returning_comp
#check Tile.Construction.Tower.LineageTransport.historyIdentity
#print axioms Tile.Construction.Tower.LineageTransport.historyIdentity
#check Tile.Construction.Tower.LineageTransport.historyComposition
#print axioms Tile.Construction.Tower.LineageTransport.historyComposition
#check Tile.Construction.Tower.LineageTransport.atom_id
#print axioms Tile.Construction.Tower.LineageTransport.atom_id
#check Tile.Construction.Tower.LineageTransport.atom_comp
#print axioms Tile.Construction.Tower.LineageTransport.atom_comp

#check Tile.Construction.Tower.LineageTransport.commit_id
#print axioms Tile.Construction.Tower.LineageTransport.commit_id

#check Tile.Construction.Tower.LineageTransport.commit_comp
#print axioms Tile.Construction.Tower.LineageTransport.commit_comp

#check Tile.Construction.Tower.LineageTransport.decoration_id
#print axioms Tile.Construction.Tower.LineageTransport.decoration_id

#check Tile.Construction.Tower.LineageTransport.decoration_comp
#print axioms Tile.Construction.Tower.LineageTransport.decoration_comp

#check Tile.Construction.Tower.LineageTransport.registered_id
#print axioms Tile.Construction.Tower.LineageTransport.registered_id

#check Tile.Construction.Tower.LineageTransport.registered_comp
#print axioms Tile.Construction.Tower.LineageTransport.registered_comp

#check Tile.Construction.Tower.LineageTransport.realized_id
#print axioms Tile.Construction.Tower.LineageTransport.realized_id

#check Tile.Construction.Tower.LineageTransport.realized_comp
#print axioms Tile.Construction.Tower.LineageTransport.realized_comp

#check Tile.Construction.Tower.LineageTransport.material_id
#print axioms Tile.Construction.Tower.LineageTransport.material_id

#check Tile.Construction.Tower.LineageTransport.material_comp
#print axioms Tile.Construction.Tower.LineageTransport.material_comp

#check Tile.Construction.Tower.LineageTransport.sourceEmbeddingIdentity
#print axioms Tile.Construction.Tower.LineageTransport.sourceEmbeddingIdentity

#check Tile.Construction.Tower.LineageTransport.sourceEmbeddingComposition
#print axioms Tile.Construction.Tower.LineageTransport.sourceEmbeddingComposition

#check Tile.Construction.Tower.LineageTransport.outgoingPiece_id
#print axioms Tile.Construction.Tower.LineageTransport.outgoingPiece_id

#check Tile.Construction.Tower.LineageTransport.dispatchPiece_id
#print axioms Tile.Construction.Tower.LineageTransport.dispatchPiece_id

#check Tile.Construction.Tower.LineageTransport.outgoing_id
#print axioms Tile.Construction.Tower.LineageTransport.outgoing_id

#check Tile.Construction.Tower.LineageTransport.dispatching_id
#print axioms Tile.Construction.Tower.LineageTransport.dispatching_id

#check Tile.Construction.Tower.LineageTransport.source_id
#print axioms Tile.Construction.Tower.LineageTransport.source_id

#check Tile.Construction.Tower.LineageTransport.source_comp
#print axioms Tile.Construction.Tower.LineageTransport.source_comp

#check Tile.Construction.Tower.LineageTransport.dispatchRoot_comp
#print axioms Tile.Construction.Tower.LineageTransport.dispatchRoot_comp

#check Tile.Construction.Tower.LineageTransport.outgoingPiece_comp
#print axioms Tile.Construction.Tower.LineageTransport.outgoingPiece_comp

#check Tile.Construction.Tower.LineageTransport.dispatchPiece_comp
#print axioms Tile.Construction.Tower.LineageTransport.dispatchPiece_comp

#check Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex
#print axioms Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex

#check Tile.Construction.Tower.LineageTransport.dispatch_moves_reindex
#print axioms Tile.Construction.Tower.LineageTransport.dispatch_moves_reindex

#check Tile.Construction.Tower.LineageTransport.OutView
#print axioms Tile.Construction.Tower.LineageTransport.OutView

#check Tile.Construction.Tower.LineageTransport.DispView
#print axioms Tile.Construction.Tower.LineageTransport.DispView

#check Tile.Construction.Tower.LineageTransport.outViewReindex
#print axioms Tile.Construction.Tower.LineageTransport.outViewReindex

#check Tile.Construction.Tower.LineageTransport.dispViewReindex
#print axioms Tile.Construction.Tower.LineageTransport.dispViewReindex

#check Tile.Construction.Tower.LineageTransport.outView
#print axioms Tile.Construction.Tower.LineageTransport.outView

#check Tile.Construction.Tower.LineageTransport.dispView
#print axioms Tile.Construction.Tower.LineageTransport.dispView

#check Tile.Construction.Tower.LineageTransport.pendingOut_iff
#print axioms Tile.Construction.Tower.LineageTransport.pendingOut_iff

#check Tile.Construction.Tower.LineageTransport.pendingDisp_iff
#print axioms Tile.Construction.Tower.LineageTransport.pendingDisp_iff

#check Tile.Construction.Tower.LineageTransport.outView_piece
#print axioms Tile.Construction.Tower.LineageTransport.outView_piece

#check Tile.Construction.Tower.LineageTransport.dispView_piece
#print axioms Tile.Construction.Tower.LineageTransport.dispView_piece

#check Tile.Construction.Tower.LineageTransport.outViewReindex_comp
#print axioms Tile.Construction.Tower.LineageTransport.outViewReindex_comp

#check Tile.Construction.Tower.LineageTransport.dispViewReindex_comp
#print axioms Tile.Construction.Tower.LineageTransport.dispViewReindex_comp

#check Tile.Construction.Tower.LineageTransport.outView_option_comp
#print axioms Tile.Construction.Tower.LineageTransport.outView_option_comp

#check Tile.Construction.Tower.LineageTransport.dispView_option_comp
#print axioms Tile.Construction.Tower.LineageTransport.dispView_option_comp

#check Tile.Construction.Tower.LineageTransport.ref_option_comp
#print axioms Tile.Construction.Tower.LineageTransport.ref_option_comp

#check Tile.Construction.Tower.LineageTransport.ref_option_map_none
#print axioms Tile.Construction.Tower.LineageTransport.ref_option_map_none

#check Tile.Construction.Tower.LineageTransport.out_step_view
#print axioms Tile.Construction.Tower.LineageTransport.out_step_view

#check Tile.Construction.Tower.LineageTransport.out_step_choice
#print axioms Tile.Construction.Tower.LineageTransport.out_step_choice

#check Tile.Construction.Tower.LineageTransport.out_step_seen
#print axioms Tile.Construction.Tower.LineageTransport.out_step_seen

#check Tile.Construction.Tower.LineageTransport.disp_step_view
#print axioms Tile.Construction.Tower.LineageTransport.disp_step_view

#check Tile.Construction.Tower.LineageTransport.disp_step_choice
#print axioms Tile.Construction.Tower.LineageTransport.disp_step_choice

#check Tile.Construction.Tower.LineageTransport.disp_step_seen
#print axioms Tile.Construction.Tower.LineageTransport.disp_step_seen

#check Tile.Construction.Tower.LineageTransport.out_pending_close
#print axioms Tile.Construction.Tower.LineageTransport.out_pending_close

#check Tile.Construction.Tower.LineageTransport.disp_pending_close
#print axioms Tile.Construction.Tower.LineageTransport.disp_pending_close

#check Tile.Construction.Tower.LineageTransport.outgoing_comp
#print axioms Tile.Construction.Tower.LineageTransport.outgoing_comp

#check Tile.Construction.Tower.LineageTransport.dispatching_comp
#print axioms Tile.Construction.Tower.LineageTransport.dispatching_comp
