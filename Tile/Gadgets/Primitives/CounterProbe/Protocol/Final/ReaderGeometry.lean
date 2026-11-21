/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.Layout

/-!
# Final-owned reader-door geometry

The repaired writer and return platform must hand off to the real reader hub,
not to a one-port proxy.  This module migrates the reader's five named cells
into the Final coordinate firewall.  It fixes only geometry: no role, glue,
inventory membership, blocker occupancy, or attachment claim is made here.

The stored bit occupies the door at `finalBitSign bit`; the reader grows
through the opposite door.  The writer stride is twenty, so these definitions
do not reuse the legacy pitch-two pass atlas.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Bit sides and directions -/

/-- Signed height of the door occupied by a stored bit. -/
def finalBitSign : Bool → ℤ
  | false => -1
  | true => 1

@[simp] theorem finalBitSign_false : finalBitSign false = -1 := rfl
@[simp] theorem finalBitSign_true : finalBitSign true = 1 := rfl

/-- Direction from the hub to the door left vacant by the stored bit. -/
def finalReaderDirection : Bool → Tile.Geometry.Direction 3
  | false => finalUp
  | true => finalDown

/-- Direction from the hub to the door occupied by the stored bit. -/
def finalBlockerDirection : Bool → Tile.Geometry.Direction 3
  | false => finalDown
  | true => finalUp

/-- The free and occupied doors are on opposite faces of the hub. -/
@[simp]
theorem finalReaderDirection_opposite (bit : Bool) :
    (finalReaderDirection bit).opposite = finalBlockerDirection bit := by
  cases bit <;> rfl

/-- Reversing the occupied-door direction gives the free-door direction. -/
@[simp]
theorem finalBlockerDirection_opposite (bit : Bool) :
    (finalBlockerDirection bit).opposite = finalReaderDirection bit := by
  cases bit <;> rfl

/-! ## 2. Cells of one reader column -/

/-- The door through which the reader of `bit` grows. -/
def finalReaderBranchCell (plane : ℤ) (column : ℕ) (bit : Bool) :
    Tile.Geometry.Position 3 :=
  finalPt (finalWriterStride * (column : ℤ) + finalHubOffset) plane
    (-finalBitSign bit)

/-- The reader elbow one lane east of the selected door. -/
def finalReaderElbowCell (plane : ℤ) (column : ℕ) (bit : Bool) :
    Tile.Geometry.Position 3 :=
  finalPt (finalWriterStride * (column : ℤ) + finalHubOffset + 1) plane
    (-finalBitSign bit)

/-- The height-zero axis cell east of the two reader elbows. -/
def finalReaderAxisCell (plane : ℤ) (column : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (finalWriterStride * (column : ℤ) + finalHubOffset + 1) plane 0

/-- The door occupied by the stored-bit blocker. -/
def finalReaderBlockerCell (plane : ℤ) (column : ℕ) (bit : Bool) :
    Tile.Geometry.Position 3 :=
  finalPt (finalWriterStride * (column : ℤ) + finalHubOffset) plane
    (finalBitSign bit)

/-- The permanent outward sentinel adjacent to a reader hub. -/
def finalReaderSentinelCell (plane : ℤ) (column : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (finalWriterStride * (column : ℤ) + finalHubOffset) (plane + 1) 0

/-! ## 3. Oriented geometry -/

/-- The free door is one bit-selected micro-step from the hub. -/
theorem finalReaderBranch_step (plane : ℤ) (column : ℕ) (bit : Bool) :
    finalReaderBranchCell plane column bit =
      Tile.Geometry.Position.translate (finalReaderDirection bit).step
        (finalHubCell plane column) := by
  cases bit <;>
    simp [finalReaderBranchCell, finalReaderDirection, finalHubCell,
      finalBitSign]

/-- The reader elbow is one east step from its selected door. -/
theorem finalReaderElbow_step (plane : ℤ) (column : ℕ) (bit : Bool) :
    finalReaderElbowCell plane column bit =
      Tile.Geometry.Position.translate finalEast.step
        (finalReaderBranchCell plane column bit) := by
  simp [finalReaderElbowCell, finalReaderBranchCell]

/-- The elbow returns to the height-zero axis across the opposite micro face. -/
theorem finalReaderAxis_step (plane : ℤ) (column : ℕ) (bit : Bool) :
    finalReaderAxisCell plane column =
      Tile.Geometry.Position.translate (finalReaderDirection bit).opposite.step
        (finalReaderElbowCell plane column bit) := by
  rw [finalReaderDirection_opposite]
  cases bit <;>
    simp [finalReaderAxisCell, finalReaderElbowCell, finalBlockerDirection,
      finalBitSign]

/-- The stored-bit blocker is one step from the hub on the other door. -/
theorem finalReaderBlocker_step (plane : ℤ) (column : ℕ) (bit : Bool) :
    finalReaderBlockerCell plane column bit =
      Tile.Geometry.Position.translate (finalBlockerDirection bit).step
        (finalHubCell plane column) := by
  cases bit <;>
    simp [finalReaderBlockerCell, finalBlockerDirection, finalHubCell,
      finalBitSign]

/-- Reading `bit` uses exactly the door that would be blocked by `!bit`. -/
theorem finalReaderBranch_eq_blocker_not (plane : ℤ) (column : ℕ)
    (bit : Bool) :
    finalReaderBranchCell plane column bit =
      finalReaderBlockerCell plane column (!bit) := by
  cases bit <;>
    simp [finalReaderBranchCell, finalReaderBlockerCell, finalBitSign]

/-- The selected and occupied doors are different lattice cells. -/
theorem finalReaderBranch_ne_blocker (plane : ℤ) (column : ℕ) (bit : Bool) :
    finalReaderBranchCell plane column bit ≠
      finalReaderBlockerCell plane column bit := by
  cases bit <;> intro equality
  all_goals
    have height := congrFun equality 2
    simp [finalReaderBranchCell, finalReaderBlockerCell, finalBitSign,
      finalPt] at height

/-- The hub's outward neighbour is its permanent sentinel cell. -/
theorem finalReaderHub_outward_sentinel (plane : ℤ) (column : ℕ) :
    finalReaderSentinelCell plane column =
      Tile.Geometry.Position.translate finalOutward.step
        (finalHubCell plane column) := by
  simp [finalReaderSentinelCell, finalHubCell]

/-! ## 4. Positive and negative door normal forms -/

/-- The positive-height door is selected when the stored bit is zero. -/
@[simp]
theorem finalReaderBranch_false (plane : ℤ) (column : ℕ) :
    finalReaderBranchCell plane column false =
      finalPt (finalWriterStride * (column : ℤ) + finalHubOffset) plane 1 := by
  simp [finalReaderBranchCell]

/-- The positive-height door is occupied when the stored bit is one. -/
@[simp]
theorem finalReaderBlocker_true (plane : ℤ) (column : ℕ) :
    finalReaderBlockerCell plane column true =
      finalPt (finalWriterStride * (column : ℤ) + finalHubOffset) plane 1 := by
  simp [finalReaderBlockerCell]

/-- The negative-height door is selected when the stored bit is one. -/
@[simp]
theorem finalReaderBranch_true (plane : ℤ) (column : ℕ) :
    finalReaderBranchCell plane column true =
      finalPt (finalWriterStride * (column : ℤ) + finalHubOffset) plane (-1) := by
  simp [finalReaderBranchCell]

/-- The negative-height door is occupied when the stored bit is zero. -/
@[simp]
theorem finalReaderBlocker_false (plane : ℤ) (column : ℕ) :
    finalReaderBlockerCell plane column false =
      finalPt (finalWriterStride * (column : ℤ) + finalHubOffset) plane (-1) := by
  simp [finalReaderBlockerCell]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
