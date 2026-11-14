/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarAdm0
import Tile.Section4.Round3.R5StarLineageTransport

/-! The literal installed CBP choice cut used by M3 §5's retained source
records. The raw read-one prefix has a choice at index 5; read-zero uses
the checked native commit facts at index 8. The odd elbow preserves slot
modes. Thus every last station atom is post-choice, without examining
control rows, option tables, or future source completions.

Source: PassDriverBF{,0o,1e,1o,2e,2o,3e,3o}Generated.slots10/slots11;
CBPElbow.elbowSlots; R5StarSource.SelectStationRole.ChoiceBinding.
No source record or transport relation is changed. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarChoiceCut
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open PassDriverSelect R5StarHistory R5StarSource R5StarOutgoingSource

/-- Actual slot mode, independent of its physical kind and source row. -/
def isChoice (slot : Slot) : Bool := decide (slot.2.2 = Mode.choice)

theorem any_of_take (xs : List Slot) (n : Nat)
    (hit : (xs.take n).any isChoice = true) : xs.any isChoice = true := by
  calc
    xs.any isChoice = ((xs.take n) ++ xs.drop n).any isChoice := by
      rw [List.take_append_drop]
    _ = true := by simp only [List.any_append,hit,Bool.true_or]

/-- Only six original slots are reduced: the read-one choice is index 5
for each original even/odd side and each written bit. -/
theorem read_one_short_prefix (side : Fin 4) (odd written : Bool) :
    (((if odd then FamilySelect.oddData side else FamilySelect.evenData side).slots
      true written).take 6).any isChoice = true := by
  fin_cases side <;> cases odd <;> cases written <;> rfl

/-- The geometric/kind elbow rewrite retains every slot's mode. -/
theorem elbow_any_choice (xs : List Slot) :
    (CBPElbow.elbowSlots xs).any isChoice = xs.any isChoice := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b tail₂ =>
          cases tail₂ with
          | nil => rfl
          | cons c rest =>
              by_cases hit : CBPElbow.storeMatch a b c = true
              · rw [CBPElbow.elbowSlots,if_pos hit]
                rfl
              · rw [CBPElbow.elbowSlots,if_neg hit]
                change (isChoice a ||
                  (CBPElbow.elbowSlots (b :: c :: rest)).any isChoice) =
                  (isChoice a || (b :: c :: rest).any isChoice)
                exact congrArg (fun q : Bool => isChoice a || q) ih

/-- Every actual installed shape contains a choice mode. Read-zero reuses
the existing installed commit facts; read-one uses only its short prefix. -/
theorem cbp_slots_any_choice (side : Fin 4) (odd read written : Bool) :
    ((cbpData side odd).slots read written).any isChoice = true := by
  cases read with
  | false =>
      apply List.any_eq_true.mpr
      cases odd with
      | false =>
          refine ⟨(PassDriverSelect.pos 0 (-1) 0,
            R5NativeSelectClassifier.commitKind side false written,Mode.choice),?_,rfl⟩
          exact List.mem_of_getElem?
            (R5NativeSelectClassifier.even_commit_getElem side written)
      | true =>
          exact ⟨_,R5NativeSelectClassifier.odd_commit_mem side written,rfl⟩
  | true =>
      cases odd with
      | false =>
          exact any_of_take _ 6 (read_one_short_prefix side false written)
      | true =>
          change (CBPElbow.elbowSlots ((FamilySelect.oddData side).slots true written)).any
            isChoice = true
          rw [elbow_any_choice]
          exact any_of_take _ 6 (read_one_short_prefix side true written)

theorem last_cut_choice (xs : List Slot) (i : Nat)
    (last : i+1 = xs.length) (hit : xs.any isChoice = true) :
    (xs.take (i+1)).any isChoice = true := by
  rw [last,List.take_length]
  exact hit

theorem select_last_choiceReached (role : SelectStationRole)
    (last : role.slot.val+1 =
      ((cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp).length) :
    role.choiceReached = true := by
  exact last_cut_choice _ _ last
    (cbp_slots_any_choice role.side role.odd role.trace.row.b role.trace.row.bp)

theorem select_last_choice_some
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    {finish : (simulator code hcode hseed).State}
    (role : SelectStationRole) (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) (choice : Option EntryRef)
    (last : role.slot.val+1 =
      ((cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp).length)
    (bound : role.ChoiceBinding history child choice) :
    ∃ ref, choice = some ref := by
  have cut := select_last_choiceReached role last
  cases choice with
  | none =>
      change role.choiceReached = false at bound
      rw [cut] at bound
      cases bound
  | some ref => exact ⟨ref,rfl⟩

/-- A last SELECT station retains its actual bound row under the existing
transport, with no additional premise on future native completion. -/
theorem selecting_last_row
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    {finish : (simulator code hcode hseed).State}
    (before after : SelectStationRole) (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) (oldChoice newChoice : Option EntryRef)
    (f : Nat → Nat)
    (last : before.slot.val+1 =
      ((cbpData before.side before.odd).slots before.trace.row.b before.trace.row.bp).length)
    (bound : before.ChoiceBinding history child oldChoice)
    (transport : SourceTransport.Selecting f before after oldChoice newChoice) :
    after.trace.row = before.trace.row := by
  obtain ⟨ref,equal⟩ := select_last_choice_some before history child oldChoice last bound
  rw [equal] at transport
  exact transport.2.2.2.2.2.2.2.2.2

theorem outStation_moves_length (word : WordVersion) (side : Fin 4) (odd : Bool)
    (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
    (turn : Fin 4) :
    ((SourcePiece.outStation word side odd column trace).moves turn).length =
      ((cbpData side odd).slots trace.row.b trace.row.bp).length := by
  simp only [SourcePiece.moves,List.length_map]

theorem outStation_last_cut (word : WordVersion) (side : Fin 4) (odd : Bool)
    (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
    (turn : Fin 4) (i : Nat)
    (last : i+1 = ((SourcePiece.outStation word side odd column trace).moves turn).length) :
    (SourcePiece.outStation word side odd column trace).choiceReached i = true := by
  exact last_cut_choice _ _ (last.trans (outStation_moves_length word side odd column trace turn))
    (cbp_slots_any_choice side odd trace.row.b trace.row.bp)

theorem outgoing_last_choice (r : R5StarOutgoingSource.Occurrence)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (column : Fin word.bits.length)
    (trace : OutColumn side odd word.bits column)
    (station : r.source = .outStation word side odd column trace)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.choice.isSome = true := by
  have cut := outStation_last_cut word side odd column trace r.frame.turn r.index.val
    (by simpa only [station] using last)
  exact r.choice_eq.trans (by simpa only [station] using cut)

theorem cbpStation_moves_length (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) :
    (Dispatch.SourcePiece.cbpStation root phase column trace).moves.length =
      ((cbpData root.side (root.phaseParity phase.val)).slots trace.row.b trace.row.bp).length := by
  simp only [Dispatch.SourcePiece.moves,List.length_map]

theorem cbpStation_last_cut (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) (i : Nat)
    (last : i+1 = (Dispatch.SourcePiece.cbpStation root phase column trace).moves.length) :
    (Dispatch.SourcePiece.cbpStation root phase column trace).choiceReached i = true := by
  exact last_cut_choice _ _ (last.trans (cbpStation_moves_length root phase column trace))
    (cbp_slots_any_choice root.side (root.phaseParity phase.val) trace.row.b trace.row.bp)

theorem dispatch_last_choice (r : Dispatch.Occurrence) (root : Dispatch.Root)
    (phase : Fin (root.content.n+1)) (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (station : r.source = .cbpStation root phase column trace)
    (last : r.index.val+1 = r.source.moves.length) : r.choice.isSome = true := by
  have cut := cbpStation_last_cut root phase column trace r.index.val
    (by simpa only [station] using last)
  exact r.choice_eq.trans (by simpa only [station] using cut)

/-- The existing pending disjunct is impossible at a last OUT station. -/
theorem outgoing_last_strict (before after : R5StarOutgoingSource.Occurrence)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (column : Fin word.bits.length)
    (trace : OutColumn side odd word.bits column) (f : Nat → Nat)
    (station : before.source = .outStation word side odd column trace)
    (last : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (transport : SourceTransport.Outgoing f before after) :
    after.source = SourceTransport.outgoingPiece f before.source ∧
      after.choice = before.choice.map (EntryRef.reindex f) := by
  obtain ⟨_,_,_,_,strict | pending⟩ := transport
  · exact strict
  · have bound := outgoing_last_choice before word side odd column trace station last
    have oldNone : before.choice = none :=
      ((R5StarLineageTransport.pendingOut_iff f before after).mp pending).2.1
    rw [oldNone] at bound
    cases bound

/-- The same fixed cut excludes pending transport at a last AL/PA station. -/
theorem dispatch_last_strict (before after : Dispatch.Occurrence) (root : Dispatch.Root)
    (phase : Fin (root.content.n+1)) (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) (f : Nat → Nat)
    (station : before.source = .cbpStation root phase column trace)
    (last : before.index.val+1 = before.source.moves.length)
    (transport : SourceTransport.Dispatching f before after) :
    after.source = SourceTransport.dispatchPiece f before.source ∧
      after.choice = before.choice.map (EntryRef.reindex f) := by
  obtain ⟨_,_,_,strict | pending⟩ := transport
  · exact strict
  · have bound := dispatch_last_choice before root phase column trace station last
    have oldNone : before.choice = none :=
      ((R5StarLineageTransport.pendingDisp_iff f before after).mp pending).2.1
    rw [oldNone] at bound
    cases bound

end Tile.Section4.Round3.R5StarChoiceCut

#check Tile.Section4.Round3.R5StarChoiceCut.isChoice
#print axioms Tile.Section4.Round3.R5StarChoiceCut.isChoice

#check Tile.Section4.Round3.R5StarChoiceCut.any_of_take
#print axioms Tile.Section4.Round3.R5StarChoiceCut.any_of_take

#check Tile.Section4.Round3.R5StarChoiceCut.read_one_short_prefix
#print axioms Tile.Section4.Round3.R5StarChoiceCut.read_one_short_prefix

#check Tile.Section4.Round3.R5StarChoiceCut.elbow_any_choice
#print axioms Tile.Section4.Round3.R5StarChoiceCut.elbow_any_choice

#check Tile.Section4.Round3.R5StarChoiceCut.cbp_slots_any_choice
#print axioms Tile.Section4.Round3.R5StarChoiceCut.cbp_slots_any_choice

#check Tile.Section4.Round3.R5StarChoiceCut.last_cut_choice
#print axioms Tile.Section4.Round3.R5StarChoiceCut.last_cut_choice

#check Tile.Section4.Round3.R5StarChoiceCut.select_last_choiceReached
#print axioms Tile.Section4.Round3.R5StarChoiceCut.select_last_choiceReached

#check Tile.Section4.Round3.R5StarChoiceCut.select_last_choice_some
#print axioms Tile.Section4.Round3.R5StarChoiceCut.select_last_choice_some

#check Tile.Section4.Round3.R5StarChoiceCut.selecting_last_row
#print axioms Tile.Section4.Round3.R5StarChoiceCut.selecting_last_row

#check Tile.Section4.Round3.R5StarChoiceCut.outStation_moves_length
#print axioms Tile.Section4.Round3.R5StarChoiceCut.outStation_moves_length

#check Tile.Section4.Round3.R5StarChoiceCut.outStation_last_cut
#print axioms Tile.Section4.Round3.R5StarChoiceCut.outStation_last_cut

#check Tile.Section4.Round3.R5StarChoiceCut.outgoing_last_choice
#print axioms Tile.Section4.Round3.R5StarChoiceCut.outgoing_last_choice

#check Tile.Section4.Round3.R5StarChoiceCut.cbpStation_moves_length
#print axioms Tile.Section4.Round3.R5StarChoiceCut.cbpStation_moves_length

#check Tile.Section4.Round3.R5StarChoiceCut.cbpStation_last_cut
#print axioms Tile.Section4.Round3.R5StarChoiceCut.cbpStation_last_cut

#check Tile.Section4.Round3.R5StarChoiceCut.dispatch_last_choice
#print axioms Tile.Section4.Round3.R5StarChoiceCut.dispatch_last_choice

#check Tile.Section4.Round3.R5StarChoiceCut.outgoing_last_strict
#print axioms Tile.Section4.Round3.R5StarChoiceCut.outgoing_last_strict

#check Tile.Section4.Round3.R5StarChoiceCut.dispatch_last_strict
#print axioms Tile.Section4.Round3.R5StarChoiceCut.dispatch_last_strict
