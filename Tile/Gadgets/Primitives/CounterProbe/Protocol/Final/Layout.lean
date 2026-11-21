/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.GeometryCore

/-!
# Coordinate layout of the final typed return

This module fixes the arithmetic constants and named cells shared by the
receipt, fresh phased rail, endpoint return, and the width-dependent EOW-tail
selector interface.  It is intentionally independent of every legacy protocol
inventory and atlas.  The numbers therefore form a self-contained coordinate
contract for later tile and dynamics layers.

The row pitch is seven and the writer stride is twenty.  A rail stop occurs in
phase one, not phase zero: ordinary writer columns place their stop selectors
in local lane 22, while the genuine endpoint has index `20*width+1` in lane 2.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Pass and writer arithmetic -/

/-- Consecutive pass planes are seven lattice rows apart. -/
def finalRowPitch : ℤ := 7

/-- Adjacent writer columns are separated by twenty lattice lanes. -/
def finalWriterStride : ℤ := 20

/-- The hub of a writer column lies in local lane four. -/
def finalHubOffset : ℤ := 4

/-- The pass plane following `plane`. -/
def finalNextPlane (plane : ℤ) : ℤ := plane + finalRowPitch

/-- The height-zero hub of writer column `i` in a pass plane. -/
def finalHubCell (plane : ℤ) (i : ℕ) : Tile.Geometry.Position 3 :=
  finalPt (finalWriterStride * (i : ℤ) + finalHubOffset) plane 0

/-! ## 2. EOW tail endpoint-selection interface -/

/-- The two final-tail modes have separate transit heights and selector rows.
This type records only geometry; no control or glue semantics is attached. -/
inductive FinalTailMode
  | scanCopy
  | decrement
  deriving DecidableEq, Repr

/-- Numeric separation of the two tail modes in lanes and micro-height. -/
def FinalTailMode.index : FinalTailMode → ℕ
  | .scanCopy => 0
  | .decrement => 1

/-- First lane east of all width-many writer columns. -/
def finalEowLane (width : ℕ) : ℕ := 20 * width + 4

/-- Lane from which a mode-specific tail begins its westward transit. -/
def finalTailTransitLane (mode : FinalTailMode) (width : ℕ) : ℕ :=
  finalEowLane width + 5 + mode.index

/-- The two tail modes use micro-heights `-6` and `-8`. -/
def finalTailLowerHeight (mode : FinalTailMode) : ℤ :=
  -6 - 2 * (mode.index : ℤ)

/-- Number of westward transit edges from the mode-specific starting lane to
the genuine turn in lane two. -/
def finalTailTransitLength (mode : FinalTailMode) (width : ℕ) : ℕ :=
  finalTailTransitLane mode width - 2

/-- Transit cell at westward distance `j` from the tail-transit head. -/
def finalTailTransitCell (mode : FinalTailMode) (plane : ℤ)
    (width j : ℕ) : Tile.Geometry.Position 3 :=
  finalPt ((finalTailTransitLane mode width : ℤ) - (j : ℤ))
    (plane + 6) (finalTailLowerHeight mode)

/-- Occupied upper neighbour suppressing a premature turn at transit index
`j`.  Later dynamics must show that these cells are preoccupied. -/
def finalTailTurnSelectorCell (mode : FinalTailMode) (plane : ℤ)
    (width j : ℕ) : Tile.Geometry.Position 3 :=
  finalPt ((finalTailTransitLane mode width : ℤ) - (j : ℤ))
    (plane + 6) (finalTailLowerHeight mode + 1)

/-- Occupied lane-one cell that blocks forward transit past the genuine
lane-two tail endpoint. -/
def finalTailForwardSelectorCell (mode : FinalTailMode) (plane : ℤ) :
    Tile.Geometry.Position 3 :=
  finalPt 1 (plane + 6) (finalTailLowerHeight mode)

/-- The superseded dense selector footprint, retained only as a geometric
reference.  The final frame contract uses the sparse period-twenty footprint
from `TailPhaseSelectors`. -/
def finalDenseTailSelectorFootprint (mode : FinalTailMode) (plane : ℤ)
    (width : ℕ) : List (Tile.Geometry.Position 3) :=
  (List.range (finalTailTransitLength mode width)).map
      (finalTailTurnSelectorCell mode plane width) ++
    [finalTailForwardSelectorCell mode plane]

/-! ## 3. EOW-to-receipt seam -/

/-- The final tail terminal immediately before the receipt's forward blocker. -/
def finalEowTailTerminalCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 2 (plane + 6) 0

/-- The receipt begins at this forward blocker after the EOW tail terminal. -/
def finalEowForwardBlocker (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 2 (plane + 5) 0

/-- The tail terminal and receipt blocker form one inward unit edge. -/
theorem finalEowTerminal_adjacent_forwardBlocker (plane : ℤ) :
    Tile.Geometry.Adjacent (finalEowTailTerminalCell plane)
      (finalEowForwardBlocker plane) := by
  refine ⟨finalInward, ?_⟩
  rw [finalEowTailTerminalCell, finalEowForwardBlocker,
    final_translate_inward]
  apply finalPt_eq_iff.mpr
  omega

/-! ## 4. Receipt, rail, and endpoint names -/

/-- East coordinate of the fresh rail head. -/
def finalRailHeadLane (width : ℕ) : ℤ :=
  20 * (width : ℤ) + 3

/-- Closed arithmetic form of the fresh rail-head lane. -/
@[simp]
theorem finalRailHeadLane_formula (width : ℕ) :
    finalRailHeadLane width = 20 * (width : ℤ) + 3 := rfl

/-- The receipt-owned lane-one blocker immediately beyond the rail endpoint. -/
def finalRailForwardSelectorCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 1 (plane + 1) 0

/-- The receipt ends one micro-level below the rail head. -/
def finalReceiptHeadCell (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (finalRailHeadLane width) (plane + 1) (-1)

/-- The fresh rail endpoint index.  Index zero is the head and index
`20*width+1` is lane two. -/
def finalTypedRailEndpoint (width : ℕ) : ℕ := 20 * width + 1

/-- Rail cell at westward index `j`. -/
def finalTypedRailCell (plane : ℤ) (width j : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (finalRailHeadLane width - (j : ℤ)) (plane + 1) 0

/-- Candidate stop-selector cell above rail index `j`. -/
def finalTypedRailStopCell (plane : ℤ) (width j : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (finalRailHeadLane width - (j : ℤ)) (plane + 1) 1

/-- Period-twenty phase of a rail index. -/
def finalTypedRailPhase (j : ℕ) : Fin 20 :=
  ⟨j % 20, Nat.mod_lt _ (by omega)⟩

/-- Phase one is the unique stop-selector phase of the fresh rail. -/
def finalTypedRailStopPhase : Fin 20 := ⟨1, by omega⟩

/-- Reversed rail index corresponding to ordinary writer column `i`. -/
def finalTypedRailSelectorIndex (width i : ℕ) : ℕ :=
  20 * (width - i - 1) + 1

/-! ## 5. Endpoint return landmarks -/

/-- The stop cell above the lane-two endpoint is the return terminus. -/
def finalTypedRailTerminus (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Position 3 :=
  finalTypedRailStopCell plane width (finalTypedRailEndpoint width)

/-- Private lane-zero entry of the outward climb. -/
def finalTypedClimbEntryCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 0 (plane + 1) 1

/-- First return cell after leaving the endpoint terminus to the west. -/
def finalTypedReturnFirstWestCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 1 (plane + 1) 1

/-- Six outward edges carry the private climb from `plane+1` to the next pass. -/
def finalTypedClimbLength : ℕ := (finalRowPitch - 1).toNat

/-- Cell `k` of the private lane-zero climb. -/
def finalTypedClimbCell (plane : ℤ) (k : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt 0 (plane + 1 + (k : ℤ)) 1

/-- Height-one arrival at the next pass plane. -/
def finalTypedArrivalCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 0 (finalNextPlane plane) 1

/-- Height-one cell above the landing, three lanes east of the arrival. -/
def finalTypedLandingUpperCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 3 (finalNextPlane plane) 1

/-- Height-zero landing immediately west of the next pass's first hub. -/
def finalTypedLandingCell (plane : ℤ) : Tile.Geometry.Position 3 :=
  finalPt 3 (finalNextPlane plane) 0

/-- The fixed row pitch makes the private climb exactly six edges long. -/
@[simp]
theorem finalTypedClimbLength_eq_six : finalTypedClimbLength = 6 := by
  rfl

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
