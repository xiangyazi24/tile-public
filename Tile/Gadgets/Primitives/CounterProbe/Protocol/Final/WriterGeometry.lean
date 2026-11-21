/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.Arithmetic
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.TailSelectorRoutes

/-!
# Final-owned geometry of one writer column

This module replaces the legacy writer atlas by one route expressed entirely
in the final coordinate language.  The route carries the full protocol
controller, derives its written bit from the verified arithmetic layer, visits
the ordinary receipt selector, and serially installs the sparse tail selector
before returning to the next-column handoff.

Only cell geometry is fixed here.  In particular, nonconsecutive contacts are
not silently treated as bonds: a later edge-indexed inventory must classify
every such contact and assign blank faces away from the consecutive route
edges.  Attachment order, selector occupancy, and whole-lattice candidate
uniqueness are dynamics obligations of that inventory.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Controller and mode projections -/

/-- Geometric mode of a protocol controller.  Boolean scan state and the two
decrement flags remain in `PassCtl`; only the mode-private return lane is
erased here. -/
def FinalTailMode.ofPassCtl : PassCtl → FinalTailMode
  | .scan _ => .scanCopy
  | .dec _ _ => .decrement

/-- The next pass uses the opposite private return lane. -/
def FinalTailMode.next : FinalTailMode → FinalTailMode
  | .scanCopy => .decrement
  | .decrement => .scanCopy

/-- Reading a digit never changes a pass from scan to decrement or conversely. -/
@[simp]
theorem FinalTailMode.ofPassCtl_read (ctl : PassCtl) (input : Bool) :
    FinalTailMode.ofPassCtl (ctl.read input) = FinalTailMode.ofPassCtl ctl := by
  cases ctl with
  | scan seenOne => cases input <;> rfl
  | dec borrow seenOneOut => cases borrow <;> cases input <;> rfl

/-- A typed return swaps the geometric mode used by the following pass. -/
@[simp]
theorem FinalTailMode.next_scanCopy :
    FinalTailMode.scanCopy.next = .decrement := rfl

/-- A completed decrement returns to the scan-copy geometry. -/
@[simp]
theorem FinalTailMode.next_decrement :
    FinalTailMode.decrement.next = .scanCopy := rfl

/-! ## 2. Fixed route segments -/

/-- Scan-copy returns through local lane twelve at height four; decrement uses
lane thirteen at height five. -/
def finalWriterReturnLaneHeight : FinalTailMode → ℕ × ℕ
  | .scanCopy => (12, 4)
  | .decrement => (13, 5)

/-- Direction from the written digit band toward the blocker height. -/
def finalWriterTowardBlocker : Bool → Tile.Geometry.Direction 3
  | false => finalUp
  | true => finalDown

/-- Direction from the sentinel band back toward the axis. -/
def finalWriterLeaveSentinel : Bool → Tile.Geometry.Direction 3
  | false => finalUp
  | true => finalDown

/-- Entry from the reader elbow to the start of the receipt-selector detour. -/
def finalWriterEntryDirections : List (Tile.Geometry.Direction 3) :=
  List.replicate 2 finalEast ++ List.replicate 6 finalOutward

/-- Route from the output end of the receipt detour to the sparse tail-selector
cell `C=(22,8,1)`. -/
def finalWriterToTailSelectorDirections (mode : FinalTailMode)
    (output : Bool) : List (Tile.Geometry.Direction 3) :=
  let returnLaneHeight := finalWriterReturnLaneHeight mode
  List.replicate 3 finalWest ++
  List.replicate 2 (finalWriterTowardBlocker output) ++
  [finalOutward] ++
  List.replicate 2 (finalWriterLeaveSentinel output) ++
  [finalWest] ++
  List.replicate (if output then 3 else 1) finalUp ++
  [finalOutward, finalEast, finalDown, finalEast] ++
  List.replicate (returnLaneHeight.2 - 1) finalUp ++
  List.replicate (returnLaneHeight.1 - 5) finalEast ++
  List.replicate (returnLaneHeight.2 - 1) finalDown ++
  [finalInward] ++
  List.replicate (22 - returnLaneHeight.1) finalEast

/-- Suffix after the mast returns to the old writer successor `(22,8,2)`.
The first upward edge of the legacy suffix is supplied by the mast itself. -/
def finalWriterAfterTailSelectorDirections (mode : FinalTailMode) :
    List (Tile.Geometry.Direction 3) :=
  let returnLaneHeight := finalWriterReturnLaneHeight mode
  List.replicate (returnLaneHeight.2 - 2) finalUp ++
  List.replicate (22 - returnLaneHeight.1) finalWest ++
  List.replicate 8 finalInward ++
  List.replicate returnLaneHeight.2 finalDown ++
  List.replicate (23 - returnLaneHeight.1) finalEast

/-- Complete unit-step program of one final-owned writer column.  The selector
mast is indexed by the following pass's private tail mode. -/
def finalOwnedWriterDirections (mode : FinalTailMode) (input output : Bool) :
    List (Tile.Geometry.Direction 3) :=
  finalWriterEntryDirections ++
  finalReceiptSelectorDetourDirections input output ++
  finalWriterToTailSelectorDirections mode output ++
  finalTailSelectorMastDirections mode.next ++
  finalWriterAfterTailSelectorDirections mode

/-- Complete direction program for one controller-labelled writer. -/
def finalCtlWriterDirections (ctl : PassCtl) (input : Bool) :
    List (Tile.Geometry.Direction 3) :=
  finalOwnedWriterDirections (FinalTailMode.ofPassCtl ctl) input
    (writtenBit ctl input)

/-! ## 3. Segment endpoints -/

/-- The fixed entry reaches the input-dependent receipt-detour start. -/
theorem finalWriterEntryEnd (input : Bool) :
    finalWalkEnd (finalPt 5 0 (finalWriterInputHeight input))
        finalWriterEntryDirections =
      finalPt 7 6 (finalWriterInputHeight input) := by
  cases input <;> decide

/-- The post-detour route reaches the mode-independent selector cell `C`. -/
theorem finalWriterToTailSelectorEnd (mode : FinalTailMode) (output : Bool) :
    finalWalkEnd (finalPt 7 7 (finalWriterOutputHeight output))
        (finalWriterToTailSelectorDirections mode output) =
      finalPt 22 8 1 := by
  cases mode <;> cases output <;> decide

/-- The suffix after the mast reaches the next-column handoff. -/
theorem finalWriterAfterTailSelectorEnd (mode : FinalTailMode) :
    finalWalkEnd (finalPt 22 8 2)
        (finalWriterAfterTailSelectorDirections mode) =
      finalPt 23 0 0 := by
  cases mode <;> decide

/-- Every final-owned writer program has the common handoff endpoint. -/
theorem finalOwnedWriterDirections_endpoint (mode : FinalTailMode)
    (input output : Bool) :
    finalWalkEnd (finalPt 5 0 (finalWriterInputHeight input))
        (finalOwnedWriterDirections mode input output) =
      finalPt 23 0 0 := by
  simp only [finalOwnedWriterDirections, finalWalkEnd_append,
    finalWriterEntryEnd, finalReceiptSelectorDetourEnd,
    finalWriterToTailSelectorEnd, finalTailSelectorMastEnd,
    finalWriterAfterTailSelectorEnd]

/-! ## 4. Local and placed writer paths -/

/-- Normalized path of one final-owned writer column. -/
def finalOwnedWriterLocalPath (mode : FinalTailMode) (input output : Bool) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalPt 5 0 (finalWriterInputHeight input))
    (finalOwnedWriterDirections mode input output)

/-- Normalized path of a controller-labelled writer column. -/
def finalCtlWriterLocalPath (ctl : PassCtl) (input : Bool) :
    List (Tile.Geometry.Position 3) :=
  finalOwnedWriterLocalPath (FinalTailMode.ofPassCtl ctl) input
    (writtenBit ctl input)

/-- Place a normalized writer cell in pass `plane` and column `column`. -/
def finalPlaceWriterCell (plane : ℤ) (column : ℕ)
    (p : Tile.Geometry.Position 3) : Tile.Geometry.Position 3 :=
  finalPlaceSelectorRouteCell plane column p

/-- Place a normalized final-owned writer path. -/
def finalOwnedWriterPath (mode : FinalTailMode) (plane : ℤ) (column : ℕ)
    (input output : Bool) : List (Tile.Geometry.Position 3) :=
  (finalOwnedWriterLocalPath mode input output).map
    (finalPlaceWriterCell plane column)

/-- Place the writer selected by a full controller and input digit. -/
def finalCtlWriterPath (ctl : PassCtl) (plane : ℤ) (column : ℕ)
    (input : Bool) : List (Tile.Geometry.Position 3) :=
  finalOwnedWriterPath (FinalTailMode.ofPassCtl ctl) plane column input
    (writtenBit ctl input)

/-- Every normalized writer path is a unit-step cubic-grid chain. -/
theorem finalOwnedWriterLocalPath_isChain (mode : FinalTailMode)
    (input output : Bool) :
    List.IsChain Tile.Geometry.Adjacent
      (finalOwnedWriterLocalPath mode input output) :=
  finalWalkCells_isChain _ _

/-- Placement preserves the writer's unit-step chain. -/
theorem finalOwnedWriterPath_isChain (mode : FinalTailMode) (plane : ℤ)
    (column : ℕ) (input output : Bool) :
    List.IsChain Tile.Geometry.Adjacent
      (finalOwnedWriterPath mode plane column input output) := by
  apply finalPlaceSelectorRoute_isChain
  exact finalOwnedWriterLocalPath_isChain mode input output

/-- Every normalized writer starts immediately beyond its reader elbow. -/
theorem finalOwnedWriterLocalPath_head (mode : FinalTailMode)
    (input output : Bool) :
    (finalOwnedWriterLocalPath mode input output).head? =
      some (finalPt 5 0 (finalWriterInputHeight input)) :=
  finalWalkCells_head _ _

/-- Every normalized writer ends at the common next-column handoff. -/
theorem finalOwnedWriterLocalPath_last (mode : FinalTailMode)
    (input output : Bool) :
    (finalOwnedWriterLocalPath mode input output).getLast? =
      some (finalPt 23 0 0) := by
  rw [finalOwnedWriterLocalPath, finalWalkCells_getLast,
    finalOwnedWriterDirections_endpoint]

/-! ## 5. Selector ownership

Simplicity and cross-pass separation of the complete path are intentionally
not discharged by one large finite reduction here.  The inventory layer will
consume segmentwise coordinate classifiers, which provide the same facts in a
form that scales to arbitrary words and also exposes every face contact.
-/

/-- Every writer visits the ordinary receipt-turn selector assigned to its
column. -/
theorem finalReceiptSelectorCell_mem_ownedWriter (mode : FinalTailMode)
    (plane : ℤ) (column : ℕ) (input output : Bool) :
    finalPt (20 * (column : ℤ) + 3) (plane + 6) (-1) ∈
      finalOwnedWriterPath mode plane column input output := by
  rw [finalOwnedWriterPath, List.mem_map]
  refine ⟨finalPt 3 6 (-1), ?_, ?_⟩
  · cases mode <;> cases input <;> cases output <;> decide
  · simp [finalPlaceWriterCell]

/-- A suffix trace is contained in the complete walk, including its first
cell, which is also the prefix endpoint. -/
private theorem walk_mem_append_right
    {p q : Tile.Geometry.Position 3}
    {as bs : List (Tile.Geometry.Direction 3)}
    (h : q ∈ finalWalkCells (finalWalkEnd p as) bs) :
    q ∈ finalWalkCells p (as ++ bs) := by
  induction as generalizing p with
  | nil => exact h
  | cons d ds ih =>
      exact List.mem_cons_of_mem _ (ih h)

/-- Every writer visits the sparse tail-turn selector required by the following
pass, whose private tail mode is opposite the current writer's mode. -/
theorem finalSparseTailTurnSelectorCell_mem_ownedWriter
    (mode : FinalTailMode) (plane : ℤ) (column : ℕ) (input output : Bool) :
    finalSparseTailTurnSelectorCell mode.next (plane + 7) column ∈
      finalOwnedWriterPath mode plane column input output := by
  have hm := finalSparseTailTurnSelectorCell_mem_mast mode.next plane column
  rw [finalTailSelectorMast, finalPlaceSelectorRoute, List.mem_map] at hm
  obtain ⟨cell, hcell, hplaced⟩ := hm
  rw [finalOwnedWriterPath, List.mem_map]
  refine ⟨cell, ?_, hplaced⟩
  change cell ∈ finalWalkCells
    (finalPt 5 0 (finalWriterInputHeight input))
    (finalOwnedWriterDirections mode input output)
  simp only [finalOwnedWriterDirections, List.append_assoc]
  apply walk_mem_append_right (as := finalWriterEntryDirections)
  rw [finalWriterEntryEnd]
  apply walk_mem_append_right (as := finalReceiptSelectorDetourDirections input output)
  rw [finalReceiptSelectorDetourEnd]
  apply walk_mem_append_right (as := finalWriterToTailSelectorDirections mode output)
  rw [finalWriterToTailSelectorEnd]
  exact finalWalkCells_mem_append_left (finalWriterAfterTailSelectorDirections mode) hcell

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
