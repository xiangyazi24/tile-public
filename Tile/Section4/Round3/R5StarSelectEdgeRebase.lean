/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarChoiceCut

/-! The SELECT-only mixed-parent step of M3 §5. All references are already
in one common rank interpretation. A fixed child's exact existing edge is
rebased from a later parent presentation to its earlier presentation.
Unbound aliases retain the whole seen physical prefix; bound aliases retain
the full row. This module constructs no source history, material recipe,
native OUT/Dispatch edge, or tower. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSelectEdgeRebase
open R5StarSource R5StarOutgoingSource

/-- Restricting a longer mapped prefix recovers the same shorter prefix. -/
theorem mapped_take_prefix {α β : Type*} (xs : List α) (evaluate : α → β)
    (i j : Nat) (order : i ≤ j) :
    (xs.take i).map evaluate = ((xs.take j).map evaluate).take i := by
  rw [← List.map_take,List.take_take,Nat.min_eq_left order]

/-- These observations depend only on the existing row and local source
parameters. Proof fields of the dependent station records are immaterial. -/
theorem same_row_observations (before shown : SelectStationRole)
    (word : before.word = shown.word) (side : before.side = shown.side)
    (odd : before.odd = shown.odd) (frame : before.frame = shown.frame)
    (column : before.column.val = shown.column.val)
    (row : before.trace.row = shown.trace.row) (slot : before.slot.val = shown.slot.val) :
    before.sourcePrefix = shown.sourcePrefix ∧
      before.choiceReached = shown.choiceReached := by
  constructor
  · simp only [SelectStationRole.sourcePrefix,word,side,odd,frame,column,row,slot]
  · simp only [SelectStationRole.choiceReached,side,odd,row,slot]

/-- One row's serial child extends its complete positioned six-face
prefix. No installed slot, control row, or spelling table is evaluated. -/
theorem serial_sourcePrefix (shown child : SelectStationRole)
    (word : shown.word = child.word) (side : shown.side = child.side)
    (odd : shown.odd = child.odd) (frame : shown.frame = child.frame)
    (column : shown.column.val = child.column.val)
    (row : shown.trace.row = child.trace.row)
    (next : child.slot.val = shown.slot.val+1) :
    shown.sourcePrefix = child.sourcePrefix.take (shown.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix
  simp only [word,side,odd,frame,column,row]
  exact mapped_take_prefix _ _ (shown.slot.val+1) (child.slot.val+1) (by omega)

/-- Keep the same actual child and original choice-step guard. Before
choice, serial may become the existing pending edge. At a last station,
the later cut and the checked choice-cut theorem force a bound full row.
Both cut facts are supplied later by the existing ChoiceBinding records. -/
theorem selectStationEdge_rebase_id
    (before shown child : SelectStationRole)
    (oldChoice shownChoice childChoice : Option EntryRef) (childRef : EntryRef)
    (transport : SourceTransport.Selecting id before shown oldChoice shownChoice)
    (earlyCut : oldChoice = none → before.choiceReached = false)
    (lateCut : shownChoice = none → shown.choiceReached = false)
    (edge : SelectStationEdge shown child)
    (choice : SelectChoiceStep shownChoice childChoice childRef
      (decide (shown.column.val ≠ child.column.val))) :
    SelectStationEdge before child ∧
      SelectChoiceStep oldChoice childChoice childRef
        (decide (before.column.val ≠ child.column.val)) := by
  obtain ⟨tw,ts,todd,tf,tc,ti,tstate,tout,tchoice⟩ := transport
  have word : before.word = shown.word := by
    simpa only [WordVersion.reindex_id] using tw.symm
  have sameChoice : shownChoice = oldChoice := by
    cases oldChoice with
    | none => exact tchoice.1
    | some ref => simpa only [EntryRef.reindex_id] using tchoice.1
  have choiceStep : SelectChoiceStep oldChoice childChoice childRef
      (decide (before.column.val ≠ child.column.val)) := by
    simpa only [sameChoice,tc] using choice
  refine ⟨?_,choiceStep⟩
  cases oldChoice with
  | none =>
      obtain ⟨shownNone,seen⟩ := tchoice
      have cut : before.choiceReached = false := earlyCut rfl
      cases edge with
      | serial ew es eo ef ec er estate eprefix en =>
          apply SelectStationEdge.pending before child
          · refine ⟨word.trans ew,ts.symm.trans es,todd.symm.trans eo,tf.symm.trans ef,
              tc.symm.trans ec,tstate.symm.trans estate,tout.symm.trans eprefix,cut,?_⟩
            simpa only [ti] using
              (seen.trans (serial_sourcePrefix shown child ew es eo ef ec er en))
          · simpa only [ti] using en
      | pending refinement en =>
          obtain ⟨ew,es,eo,ef,ec,estate,eprefix,_,eseen⟩ := refinement
          apply SelectStationEdge.pending before child
          · refine ⟨word.trans ew,ts.symm.trans es,todd.symm.trans eo,tf.symm.trans ef,
              tc.symm.trans ec,tstate.symm.trans estate,tout.symm.trans eprefix,cut,?_⟩
            simpa only [ti] using seen.trans eseen
          · simpa only [ti] using en
      | nextColumn ew es eo ef last first column control written =>
          have absent : shown.choiceReached = false := lateCut shownNone
          have present := R5StarChoiceCut.select_last_choiceReached shown last
          rw [present] at absent
          cases absent
  | some ref =>
      obtain ⟨_,row⟩ := tchoice
      have observations := same_row_observations before shown word ts.symm todd.symm tf.symm
        tc.symm row.symm ti.symm
      cases edge with
      | serial ew es eo ef ec er estate eprefix en =>
          refine SelectStationEdge.serial before child
            (word.trans ew) (ts.symm.trans es) (todd.symm.trans eo) (tf.symm.trans ef)
            (tc.symm.trans ec) (row.symm.trans er)
            (tstate.symm.trans estate) (tout.symm.trans eprefix) ?_
          simpa only [ti] using en
      | pending refinement en =>
          obtain ⟨ew,es,eo,ef,ec,estate,eprefix,ecut,eseen⟩ := refinement
          apply SelectStationEdge.pending before child
          · refine ⟨word.trans ew,ts.symm.trans es,todd.symm.trans eo,tf.symm.trans ef,
              tc.symm.trans ec,tstate.symm.trans estate,tout.symm.trans eprefix,
              observations.2.trans ecut,?_⟩
            simpa only [ti] using observations.1.trans eseen
          · simpa only [ti] using en
      | nextColumn ew es eo ef last first column control written =>
          refine SelectStationEdge.nextColumn before child
            (word.trans ew) (ts.symm.trans es) (todd.symm.trans eo) (tf.symm.trans ef)
            ?_ first ?_ ?_ ?_
          · simpa only [ti,ts,todd,row] using last
          · simpa only [tc] using column
          · simpa only [row] using control
          · simpa only [tout,row] using written

end Tile.Section4.Round3.R5StarSelectEdgeRebase

#check Tile.Section4.Round3.R5StarSelectEdgeRebase.mapped_take_prefix
#print axioms Tile.Section4.Round3.R5StarSelectEdgeRebase.mapped_take_prefix

#check Tile.Section4.Round3.R5StarSelectEdgeRebase.same_row_observations
#print axioms Tile.Section4.Round3.R5StarSelectEdgeRebase.same_row_observations

#check Tile.Section4.Round3.R5StarSelectEdgeRebase.serial_sourcePrefix
#print axioms Tile.Section4.Round3.R5StarSelectEdgeRebase.serial_sourcePrefix

#check Tile.Section4.Round3.R5StarSelectEdgeRebase.selectStationEdge_rebase_id
#print axioms Tile.Section4.Round3.R5StarSelectEdgeRebase.selectStationEdge_rebase_id
