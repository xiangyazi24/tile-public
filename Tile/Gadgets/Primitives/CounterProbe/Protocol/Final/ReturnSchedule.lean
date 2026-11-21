/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnInventory

/-!
# Kind-indexed owned schedule for the final return

This module aligns the fixed physical roles of `ReturnInventory` with the
three geometric paths certified by `ReturnGeometry`.  Every scheduled role is
owned by the return fragment and carries one `ReturnKind`.  The last writer-hub
cell is not paired with a return role: it is an explicit open boundary that a
later composed writer inventory must inhabit.

The schedule is geometric data, not a dynamics theorem.  It says neither that
these roles attach in order nor that the open hub accepts the landing seam.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Kind-indexed role words -/

/-- The six typed roles on the fixed inward receipt segment. -/
def finalReceiptInRoles (kind : ReturnKind) : List ReturnRole :=
  [.receiptIn kind .s0, .receiptIn kind .s1, .receiptIn kind .s2,
    .receiptIn kind .s3, .receiptIn kind .s4, .receiptIn kind .s5]

/-- The role word on the complete receipt path.  Horizontal offset `k`
occupies phase `k+1`, so its final phase is two. -/
def finalReceiptRoles (kind : ReturnKind) (width : ℕ) : List ReturnRole :=
  [.receiptStart kind, .receiptWest kind] ++ finalReceiptInRoles kind ++
    ((List.range (20 * width + 2)).map fun k =>
      .receiptEast kind (finalReceiptTransitPhase (k + 1))) ++
    [.receiptTurn kind, .receiptExit kind .first, .receiptExit kind .second]

/-- The role word on the phased rail, including its distinct launch head but
not the stop tile above the endpoint. -/
def finalTypedRailRoles (kind : ReturnKind) (width : ℕ) : List ReturnRole :=
  [.railHead kind] ++
    ((List.range (finalTypedRailEndpoint width)).map fun k =>
      .rail kind (finalTypedRailPhase (k + 1)))

/-- The thirteen owned roles from the endpoint stop through the landing.  The
next writer hub is intentionally excluded from this word. -/
def finalEndpointReturnRoles (kind : ReturnKind) : List ReturnRole :=
  [.railStop kind,
    .returnWest kind .first, .returnWest kind .second,
    .returnClimb kind .s0, .returnClimb kind .s1, .returnClimb kind .s2,
    .returnClimb kind .s3, .returnClimb kind .s4, .returnClimb kind .s5,
    .returnEast kind .s0, .returnEast kind .s1, .returnEast kind .s2,
    .landing kind]

/-- Complete owned role word of one kind-indexed return fragment. -/
def finalReturnFragmentRoles (kind : ReturnKind) (width : ℕ) : List ReturnRole :=
  finalReceiptRoles kind width ++ finalTypedRailRoles kind width ++
    finalEndpointReturnRoles kind

/-! ## 2. Owned geometric path and open writer boundary -/

/-- The owned endpoint return path is the canonical endpoint-to-hub path with
its final, externally owned writer-hub cell removed. -/
def finalOwnedTypedReturnPath (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  (finalTypedReturnPath plane width).dropLast

/-- The open handoff cell is the next pass's first writer hub. -/
def finalOpenHandoffCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalHubCell (finalNextPlane plane) 0

/-- The complete geometric endpoint return still ends at the explicit open
handoff cell. -/
theorem finalTypedReturnPath_last_openHandoff (plane : ℤ) (width : ℕ) :
    (finalTypedReturnPath plane width).getLast? =
      some (finalOpenHandoffCell plane) := by
  simpa [finalOpenHandoffCell] using finalTypedReturnPath_last plane width

/-- The canonical endpoint-to-hub geometry has fourteen cells before its
externally owned last cell is removed. -/
theorem length_finalTypedReturnPath (plane : ℤ) (width : ℕ) :
    (finalTypedReturnPath plane width).length = 14 := by
  rw [finalTypedReturnPath, finalWalkCells_length]
  norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six]

/-- Removing the open handoff leaves exactly the thirteen owned cells. -/
theorem length_finalOwnedTypedReturnPath (plane : ℤ) (width : ℕ) :
    (finalOwnedTypedReturnPath plane width).length = 13 := by
  rw [finalOwnedTypedReturnPath, List.length_dropLast,
    length_finalTypedReturnPath]

/-- The last owned cell is exactly the landing, rather than a silently zipped
writer-hub proxy. -/
theorem finalOwnedTypedReturnPath_last (plane : ℤ) (width : ℕ) :
    (finalOwnedTypedReturnPath plane width).getLast? =
      some (finalTypedLandingCell plane) := by
  rw [finalOwnedTypedReturnPath, finalTypedReturnPath,
    finalTypedRailTerminus, finalTypedRailStopCell_endpoint]
  norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six,
    List.replicate, finalWalkCells, final_translate_west,
    final_translate_outward, final_translate_east, final_translate_down,
    finalTypedLandingCell, finalNextPlane, finalRowPitch, finalPt_eq_iff]
  omega

/-- The owned landing is face-adjacent to the open next-writer hub. -/
theorem finalOwnedLanding_adjacent_openHandoff (plane : ℤ) :
    Tile.Geometry.Adjacent (finalTypedLandingCell plane)
      (finalOpenHandoffCell plane) := by
  simpa [finalOpenHandoffCell] using
    finalTypedLanding_adjacent_nextHub plane

/-! ## 3. Exact schedule lengths -/

/-- The receipt uses exactly `20*width+13` cells and roles. -/
theorem length_finalReceiptRoles (kind : ReturnKind) (width : ℕ) :
    (finalReceiptRoles kind width).length = 20 * width + 13 := by
  simp [finalReceiptRoles, finalReceiptInRoles]

/-- The certified receipt path has the same exact length as its role word. -/
theorem length_finalReceiptPath (plane : ℤ) (width : ℕ) :
    (finalReceiptPath plane width).length = 20 * width + 13 := by
  rw [finalReceiptPath, finalWalkCells_length]
  simp [finalReceiptDirections]

/-- The phased rail uses exactly `20*width+2` cells and roles. -/
theorem length_finalTypedRailRoles (kind : ReturnKind) (width : ℕ) :
    (finalTypedRailRoles kind width).length = 20 * width + 2 := by
  simp [finalTypedRailRoles, finalTypedRailEndpoint]

/-- The certified phased rail has the same exact length as its role word. -/
theorem length_finalTypedRailPath (plane : ℤ) (width : ℕ) :
    (finalTypedRailPath plane width).length = 20 * width + 2 := by
  rw [finalTypedRailPath, finalWalkCells_length]
  simp [finalTypedRailEndpoint]

/-- The endpoint-to-landing owned return uses thirteen roles. -/
theorem length_finalEndpointReturnRoles (kind : ReturnKind) :
    (finalEndpointReturnRoles kind).length = 13 := by rfl

/-- The complete owned fragment schedule has exactly `40*width+28` roles. -/
theorem length_finalReturnFragmentRoles (kind : ReturnKind) (width : ℕ) :
    (finalReturnFragmentRoles kind width).length = 40 * width + 28 := by
  simp [finalReturnFragmentRoles, length_finalReceiptRoles,
    length_finalTypedRailRoles, length_finalEndpointReturnRoles]
  omega

/-! ## 4. Cell--role schedules -/

/-- Cell--role schedule on the receipt path. -/
def finalReceiptSchedule (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3 × ReturnRole) :=
  (finalReceiptPath plane width).zip (finalReceiptRoles kind width)

/-- Cell--role schedule on the phased rail. -/
def finalTypedRailSchedule (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3 × ReturnRole) :=
  (finalTypedRailPath plane width).zip (finalTypedRailRoles kind width)

/-- Cell--role schedule from the endpoint stop through the owned landing. -/
def finalEndpointReturnSchedule (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3 × ReturnRole) :=
  (finalOwnedTypedReturnPath plane width).zip (finalEndpointReturnRoles kind)

/-- Complete owned cell--role schedule of the return fragment. -/
def finalReturnFragmentSchedule (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3 × ReturnRole) :=
  finalReceiptSchedule kind plane width ++
    finalTypedRailSchedule kind plane width ++
    finalEndpointReturnSchedule kind plane width

/-- The endpoint schedule pairs equal-length cell and role lists, so its
omission of the open hub is explicit rather than `List.zip` truncation. -/
theorem finalEndpointReturnSchedule_length_exact (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (finalOwnedTypedReturnPath plane width).length =
      (finalEndpointReturnRoles kind).length := by
  rw [length_finalOwnedTypedReturnPath, length_finalEndpointReturnRoles]

/-- The complete owned cell--role schedule has exactly `40*width+28` entries. -/
theorem length_finalReturnFragmentSchedule (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (finalReturnFragmentSchedule kind plane width).length =
      40 * width + 28 := by
  simp [finalReturnFragmentSchedule, finalReceiptSchedule,
    finalTypedRailSchedule, finalEndpointReturnSchedule,
    List.length_zip, length_finalReceiptPath, length_finalReceiptRoles,
    length_finalTypedRailPath, length_finalTypedRailRoles,
    length_finalOwnedTypedReturnPath, length_finalEndpointReturnRoles]
  omega

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
