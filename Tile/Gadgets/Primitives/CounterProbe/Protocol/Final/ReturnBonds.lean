/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnSchedule

/-!
# Physical bonds along a kind-indexed final return schedule

The geometry modules prove that successive route cells are face-adjacent.  This
module proves the independent physical half: every adjacent pair of owned roles
on a route of kind `kind` carries one matching nonblank glue on opposite faces.
Because every internal glue is kind-indexed, these facts cannot splice a
decrement return into a scan return.

The final landing theorem exposes only the east-facing boundary glue.  There is
no return-owned hub role and no assertion that an actual writer hub supplies
the opposite face; that obligation belongs to the composed writer inventory.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

attribute [local simp] Geometry.Direction.opposite Geometry.AxisSign.opposite

/-- Two owned final-return roles form a positive directed physical bond. -/
def ReturnBonded (first second : ReturnRole)
    (direction : Geometry.Direction 3) : Prop :=
  0 < bondStrength returnPhysics.interactionLaw
    (returnTile first) (returnTile second) direction

private theorem returnBonded_of_faces {first second : ReturnRole}
    {direction : Geometry.Direction 3} {glue : ReturnGlue}
    (firstFace : returnTile first direction = some glue)
    (secondFace : returnTile second direction.opposite = some glue) :
    ReturnBonded first second direction := by
  rw [ReturnBonded, return_positive_bond_iff_declared]
  exact ⟨glue, firstFace, secondFace⟩

/-! ## 1. Receipt bonds -/

/-- The EOW handoff starts the kind-indexed receipt's westward step. -/
theorem receiptStart_receiptWest_bond (kind : ReturnKind) :
    ReturnBonded (.receiptStart kind) (.receiptWest kind) finalWest := by
  apply returnBonded_of_faces (glue := .receiptWest kind) <;>
    simp [returnTile, returnTwoPorts, finalEast, finalWest, finalOutward]

/-- The westward corner enters the first typed inward receipt cell. -/
theorem receiptWest_receiptIn0_bond (kind : ReturnKind) :
    ReturnBonded (.receiptWest kind) (.receiptIn kind .s0) finalInward := by
  apply returnBonded_of_faces (glue := .receiptIn kind .s0) <;>
    simp [returnTile, returnTwoPorts, receiptInInput, finalEast, finalInward,
      finalOutward]

/-- Each of the first five inward cells publishes the same-kind seam consumed
by its successor. -/
theorem receiptIn_successor_bond (kind : ReturnKind) :
    (ReturnBonded (.receiptIn kind .s0) (.receiptIn kind .s1) finalInward ∧
      ReturnBonded (.receiptIn kind .s1) (.receiptIn kind .s2) finalInward ∧
      ReturnBonded (.receiptIn kind .s2) (.receiptIn kind .s3) finalInward ∧
      ReturnBonded (.receiptIn kind .s3) (.receiptIn kind .s4) finalInward ∧
      ReturnBonded (.receiptIn kind .s4) (.receiptIn kind .s5) finalInward) := by
  constructor
  · apply returnBonded_of_faces (glue := .receiptIn kind .s1) <;>
      simp [returnTile, returnTwoPorts, receiptInInput, receiptInOutput,
        finalInward, finalOutward]
  constructor
  · apply returnBonded_of_faces (glue := .receiptIn kind .s2) <;>
      simp [returnTile, returnTwoPorts, receiptInInput, receiptInOutput,
        finalInward, finalOutward]
  constructor
  · apply returnBonded_of_faces (glue := .receiptIn kind .s3) <;>
      simp [returnTile, returnTwoPorts, receiptInInput, receiptInOutput,
        finalInward, finalOutward]
  constructor
  · apply returnBonded_of_faces (glue := .receiptIn kind .s4) <;>
      simp [returnTile, returnTwoPorts, receiptInInput, receiptInOutput,
        finalInward, finalOutward]
  · apply returnBonded_of_faces (glue := .receiptIn kind .s5) <;>
      simp [returnTile, returnTwoPorts, receiptInInput, receiptInOutput,
        finalInward, finalOutward]

/-- The last inward receipt cell turns east into same-kind phase one. -/
theorem receiptIn5_receiptEast1_bond (kind : ReturnKind) :
    ReturnBonded (.receiptIn kind .s5)
      (.receiptEast kind ⟨1, by omega⟩) finalEast := by
  apply returnBonded_of_faces (glue := .receiptEast kind ⟨1, by omega⟩)
  · exact receiptIn_s5_east_output kind
  · simpa [finalEast, finalWest] using
      receiptEast_input kind (⟨1, by omega⟩ : Fin 20)

/-- Every horizontal receipt phase bonds to its same-kind successor phase. -/
theorem receiptEast_successor_bond (kind : ReturnKind) (phase : Fin 20) :
    ReturnBonded (.receiptEast kind phase)
      (.receiptEast kind (nextPhase20 phase)) finalEast := by
  apply returnBonded_of_faces
      (glue := .receiptEast kind (nextPhase20 phase))
  · exact receiptEast_output kind phase
  · simpa [finalEast, finalWest] using
      receiptEast_input kind (nextPhase20 phase)

/-- Phase two can turn downward into the same-kind receipt-turn role. -/
theorem receiptEast_turn_bond (kind : ReturnKind) :
    ReturnBonded (.receiptEast kind finalReceiptTurnPhase)
      (.receiptTurn kind) finalDown := by
  apply returnBonded_of_faces (glue := .receiptTurn kind)
  · exact (receiptEast_turn_iff kind finalReceiptTurnPhase).2 rfl
  · simp [returnTile, returnTwoPorts, finalDown, finalUp]

/-- The receipt turn enters the first outward exit cell. -/
theorem receiptTurn_exitFirst_bond (kind : ReturnKind) :
    ReturnBonded (.receiptTurn kind) (.receiptExit kind .first)
      finalOutward := by
  apply returnBonded_of_faces (glue := .receiptExit kind .first) <;>
    simp [returnTile, returnTwoPorts, finalInward, finalOutward, finalUp]

/-- The first outward exit cell enters the second one. -/
theorem receiptExit_successor_bond (kind : ReturnKind) :
    ReturnBonded (.receiptExit kind .first) (.receiptExit kind .second)
      finalOutward := by
  apply returnBonded_of_faces (glue := .receiptExit kind .second) <;>
    simp [returnTile, returnTwoPorts, finalInward, finalOutward]

/-- The second outward exit cell launches the same-kind rail head above it. -/
theorem receiptExitSecond_railHead_bond (kind : ReturnKind) :
    ReturnBonded (.receiptExit kind .second) (.railHead kind) finalUp := by
  apply returnBonded_of_faces (glue := .railLaunch kind) <;>
    simp [returnTile, returnTwoPorts, finalDown, finalInward, finalUp]

/-! ## 2. Rail and endpoint bonds -/

/-- The distinct rail head launches same-kind phase one to its west. -/
theorem railHead_phaseOne_bond (kind : ReturnKind) :
    ReturnBonded (.railHead kind) (.rail kind ⟨1, by omega⟩) finalWest := by
  apply returnBonded_of_faces (glue := .railStep kind ⟨1, by omega⟩)
  · simp [returnTile, returnTwoPorts, finalDown, finalWest]
  · simpa [finalEast, finalWest] using
      rail_input kind (⟨1, by omega⟩ : Fin 20)

/-- Every phased rail role bonds westward to its same-kind successor phase. -/
theorem rail_successor_bond (kind : ReturnKind) (phase : Fin 20) :
    ReturnBonded (.rail kind phase) (.rail kind (nextPhase20 phase))
      finalWest := by
  apply returnBonded_of_faces
      (glue := .railStep kind (nextPhase20 phase))
  · exact rail_output kind phase
  · simpa [finalEast, finalWest] using
      rail_input kind (nextPhase20 phase)

/-- The distinguished rail phase can stop upward at the selected endpoint. -/
theorem rail_endpoint_stop_bond (kind : ReturnKind) :
    ReturnBonded (.rail kind finalTypedRailStopPhase) (.railStop kind)
      finalUp := by
  apply returnBonded_of_faces (glue := .railStop kind)
  · exact (rail_stop_iff kind finalTypedRailStopPhase).2 rfl
  · simp [returnTile, returnTwoPorts, finalDown, finalUp]

/-- The endpoint stop turns west into the first private return cell. -/
theorem railStop_returnWestFirst_bond (kind : ReturnKind) :
    ReturnBonded (.railStop kind) (.returnWest kind .first) finalWest := by
  apply returnBonded_of_faces (glue := .returnWest kind .first) <;>
    simp [returnTile, returnTwoPorts, finalDown, finalEast, finalWest]

/-- The two private westward return cells are connected. -/
theorem returnWest_successor_bond (kind : ReturnKind) :
    ReturnBonded (.returnWest kind .first) (.returnWest kind .second)
      finalWest := by
  apply returnBonded_of_faces (glue := .returnWest kind .second) <;>
    simp [returnTile, returnTwoPorts, finalEast, finalWest]

/-- The second westward cell enters the first outward climb cell. -/
theorem returnWestSecond_climb0_bond (kind : ReturnKind) :
    ReturnBonded (.returnWest kind .second) (.returnClimb kind .s0)
      finalOutward := by
  apply returnBonded_of_faces (glue := .returnClimb kind .s0) <;>
    simp [returnTile, returnTwoPorts, returnClimbInput, finalEast,
      finalInward, finalOutward]

/-! ## 3. Climb, upper return, and open landing boundary -/

/-- The first five climb roles publish the same-kind seam consumed by their
outward successor. -/
theorem returnClimb_successor_bond (kind : ReturnKind) :
    (ReturnBonded (.returnClimb kind .s0) (.returnClimb kind .s1) finalOutward ∧
      ReturnBonded (.returnClimb kind .s1) (.returnClimb kind .s2) finalOutward ∧
      ReturnBonded (.returnClimb kind .s2) (.returnClimb kind .s3) finalOutward ∧
      ReturnBonded (.returnClimb kind .s3) (.returnClimb kind .s4) finalOutward ∧
      ReturnBonded (.returnClimb kind .s4) (.returnClimb kind .s5) finalOutward) := by
  constructor
  · apply returnBonded_of_faces (glue := .returnClimb kind .s1) <;>
      simp [returnTile, returnTwoPorts, returnClimbInput, returnClimbOutput,
        finalInward, finalOutward]
  constructor
  · apply returnBonded_of_faces (glue := .returnClimb kind .s2) <;>
      simp [returnTile, returnTwoPorts, returnClimbInput, returnClimbOutput,
        finalInward, finalOutward]
  constructor
  · apply returnBonded_of_faces (glue := .returnClimb kind .s3) <;>
      simp [returnTile, returnTwoPorts, returnClimbInput, returnClimbOutput,
        finalInward, finalOutward]
  constructor
  · apply returnBonded_of_faces (glue := .returnClimb kind .s4) <;>
      simp [returnTile, returnTwoPorts, returnClimbInput, returnClimbOutput,
        finalInward, finalOutward]
  · apply returnBonded_of_faces (glue := .returnClimb kind .s5) <;>
      simp [returnTile, returnTwoPorts, returnClimbInput, returnClimbOutput,
        finalInward, finalOutward]

/-- The last climb role turns east into the first same-kind upper-return role. -/
theorem returnClimb5_returnEast0_bond (kind : ReturnKind) :
    ReturnBonded (.returnClimb kind .s5) (.returnEast kind .s0)
      finalEast := by
  apply returnBonded_of_faces (glue := .returnEast kind .s0)
  · exact returnClimb_s5_east_output kind
  · simp [returnTile, returnTwoPorts, returnEastInput, finalEast, finalWest]

/-- The first two upper-return roles advance eastward without changing kind. -/
theorem returnEast_successor_bond (kind : ReturnKind) :
    (ReturnBonded (.returnEast kind .s0) (.returnEast kind .s1) finalEast ∧
      ReturnBonded (.returnEast kind .s1) (.returnEast kind .s2) finalEast) := by
  constructor
  · apply returnBonded_of_faces (glue := .returnEast kind .s1) <;>
      simp [returnTile, returnTwoPorts, returnEastInput, returnEastOutput,
        finalEast, finalWest]
  · apply returnBonded_of_faces (glue := .returnEast kind .s2) <;>
      simp [returnTile, returnTwoPorts, returnEastInput, returnEastOutput,
        finalEast, finalWest]

/-- The final upper-return role drops onto the same-kind landing. -/
theorem returnEast2_landing_bond (kind : ReturnKind) :
    ReturnBonded (.returnEast kind .s2) (.landing kind) finalDown := by
  apply returnBonded_of_faces (glue := .returnLanding kind)
  · exact returnEast_s2_down_output kind
  · simp [returnTile, returnTwoPorts, finalDown, finalUp]

/-- The landing publishes the typed seam toward the open next-writer hub.
This face equation does not assert that any writer tile consumes it. -/
theorem landing_nextHub_boundary_face (kind : ReturnKind) :
    returnTile (.landing kind) finalEast = some (.nextHub kind) :=
  returnLanding_nextHub_face kind

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
