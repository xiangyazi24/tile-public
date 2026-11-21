/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.ChoiceCut

/-! The SELECT-only mixed-parent step of M3 §5. All references are already
in one common rank interpretation. A fixed child's exact existing edge is
rebased from a later parent presentation to its earlier presentation.
Unbound aliases retain the whole seen physical prefix; bound aliases retain
the full row. This module constructs no source history, material recipe,
native OUT/Dispatch edge, or tower. -/
set_option autoImplicit false
namespace Tile.Construction.Select.EdgeRebase
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

/-- Restricting a longer mapped prefix recovers the same shorter prefix. -/
theorem mapped_take_prefix {α β : Type*} (xs : List α) (evaluate : α → β)
    (i j : Nat) (order : i ≤ j) :
    (xs.take i).map evaluate = ((xs.take j).map evaluate).take i := by
  rw [← List.map_take,List.take_take,Nat.min_eq_left order]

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

end Tile.Construction.Select.EdgeRebase

#check Tile.Construction.Select.EdgeRebase.mapped_take_prefix
#print axioms Tile.Construction.Select.EdgeRebase.mapped_take_prefix

#check Tile.Construction.Select.EdgeRebase.serial_sourcePrefix
#print axioms Tile.Construction.Select.EdgeRebase.serial_sourcePrefix
