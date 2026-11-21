/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptBridgeInventory

/-!
# Cell--origin schedule for the tail-safe receipt bridge

This module aligns the patched physical origins with every cell of
`finalDetouredReceiptPath`.  The four bridge roles replace the old phase-one
and phase-two receipt cells; the last bridge role then either continues east
through complete period-twenty cycles or turns downward when the width is
zero.  Exact length and both zip projections rule out silent truncation.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

attribute [local simp] Geometry.Direction.opposite Geometry.AxisSign.opposite

/-! ## 1. Exact origin word -/

/-- Six unchanged inward receipt origins before the private bridge. -/
def receiptBridgeInOrigins (kind : ReturnKind) :
    List ReceiptBridgeOrigin :=
  [.base (.receiptIn kind .s0), .base (.receiptIn kind .s1),
    .base (.receiptIn kind .s2), .base (.receiptIn kind .s3),
    .base (.receiptIn kind .s4), .base (.receiptIn kind .s5)]

/-- Four fresh origins on the `up, east, east, down` bridge. -/
def receiptBridgeFreshOrigins (kind : ReturnKind) :
    List ReceiptBridgeOrigin :=
  [.bridge (.up kind), .bridge (.eastFirst kind),
    .bridge (.eastSecond kind), .bridge (.downTurn kind)]

/-- Fixed prefix through the phase-two bridge turn. -/
def receiptBridgePrefixOrigins (kind : ReturnKind) :
    List ReceiptBridgeOrigin :=
  [.base (.receiptStart kind), .base (.receiptWest kind)] ++
    receiptBridgeInOrigins kind ++ receiptBridgeFreshOrigins kind

/-- Fixed suffix from the selected downward turn through the rail launcher. -/
def receiptBridgeSuffixOrigins (kind : ReturnKind) :
    List ReceiptBridgeOrigin :=
  [.base (.receiptTurn kind), .base (.receiptExit kind .first),
    .base (.receiptExit kind .second)]

/-- A recursively exposed run of horizontal receipt origins beginning at one
semantic phase index. -/
def receiptBridgeTransitOriginsFrom (kind : ReturnKind) (start : ℕ) :
    ℕ → List ReceiptBridgeOrigin
  | 0 => []
  | count + 1 =>
      .base (.receiptEast kind (finalReceiptTransitPhase start)) ::
        receiptBridgeTransitOriginsFrom kind (start + 1) count

/-- The remaining eastward cells start at phase three. -/
def receiptBridgeTransitOrigins (kind : ReturnKind) (width : ℕ) :
    List ReceiptBridgeOrigin :=
  receiptBridgeTransitOriginsFrom kind 3 (20 * width)

/-- The recursive horizontal word has exactly its requested number of cells. -/
@[simp]
theorem length_receiptBridgeTransitOriginsFrom (kind : ReturnKind)
    (start count : ℕ) :
    (receiptBridgeTransitOriginsFrom kind start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp [receiptBridgeTransitOriginsFrom, ih]

/-- Complete physical-origin word on the detoured receipt path. -/
def receiptBridgeOrigins (kind : ReturnKind) (width : ℕ) :
    List ReceiptBridgeOrigin :=
  receiptBridgePrefixOrigins kind ++
    receiptBridgeTransitOrigins kind width ++
    receiptBridgeSuffixOrigins kind

/-- The detoured receipt owns exactly `20*width+15` physical origins. -/
theorem length_receiptBridgeOrigins (kind : ReturnKind) (width : ℕ) :
    (receiptBridgeOrigins kind width).length = 20 * width + 15 := by
  simp [receiptBridgeOrigins, receiptBridgePrefixOrigins,
    receiptBridgeSuffixOrigins, receiptBridgeInOrigins,
    receiptBridgeFreshOrigins, receiptBridgeTransitOrigins]

/-- Cell--origin schedule on the complete tail-safe receipt. -/
def receiptBridgeSchedule (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3 × ReceiptBridgeOrigin) :=
  (finalDetouredReceiptPath plane width).zip
    (receiptBridgeOrigins kind width)

/-- The cell and origin words have exactly equal length before zipping. -/
theorem receiptBridgeSchedule_length_exact (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (finalDetouredReceiptPath plane width).length =
      (receiptBridgeOrigins kind width).length := by
  rw [length_finalDetouredReceiptPath, length_receiptBridgeOrigins]

/-- Projecting scheduled cells recovers the complete detoured receipt path. -/
theorem receiptBridgeSchedule_cells (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (receiptBridgeSchedule kind plane width).map Prod.fst =
      finalDetouredReceiptPath plane width := by
  rw [receiptBridgeSchedule]
  apply List.map_fst_zip
  exact (receiptBridgeSchedule_length_exact kind plane width).le

/-- Projecting scheduled origins recovers the complete physical-origin word. -/
theorem receiptBridgeSchedule_origins (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (receiptBridgeSchedule kind plane width).map Prod.snd =
      receiptBridgeOrigins kind width := by
  rw [receiptBridgeSchedule]
  apply List.map_snd_zip
  exact (receiptBridgeSchedule_length_exact kind plane width).ge

/-- The schedule has the full path length, with no `List.zip` truncation. -/
theorem length_receiptBridgeSchedule (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (receiptBridgeSchedule kind plane width).length = 20 * width + 15 := by
  rw [receiptBridgeSchedule, List.length_zip,
    length_finalDetouredReceiptPath, length_receiptBridgeOrigins]
  exact Nat.min_self _

/-! ## 2. Named physical bonds -/

/-- Two patched receipt origins have a positive directed physical bond. -/
def ReceiptBridgeBonded (left right : ReceiptBridgeOrigin)
    (direction : Geometry.Direction 3) : Prop :=
  0 < bondStrength receiptBridgePhysics.interactionLaw
    (receiptBridgeTile left) (receiptBridgeTile right) direction

private theorem receiptBridgeBonded_of_faces
    {left right : ReceiptBridgeOrigin}
    {direction : Geometry.Direction 3} {glue : ReceiptBridgeLabel}
    (leftFace : receiptBridgeTile left direction = some glue)
    (rightFace : receiptBridgeTile right direction.opposite = some glue) :
    ReceiptBridgeBonded left right direction := by
  rw [ReceiptBridgeBonded, receiptBridge_positive_bond_iff_declared]
  exact ⟨glue, leftFace, rightFace⟩

/-- The unchanged receipt source turns west into its unchanged corner role. -/
theorem receiptBridge_start_west_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.base (.receiptStart kind))
      (.base (.receiptWest kind)) finalWest := by
  apply receiptBridgeBonded_of_faces
      (glue := .inl (.receiptWest kind)) <;>
    simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, returnTile, returnTwoPorts, finalEast, finalWest,
      finalOutward]

/-- The unchanged westward corner enters the first inward role. -/
theorem receiptBridge_west_inZero_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.base (.receiptWest kind))
      (.base (.receiptIn kind .s0)) finalInward := by
  apply receiptBridgeBonded_of_faces
      (glue := .inl (.receiptIn kind .s0)) <;>
    simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, returnTile, returnTwoPorts, receiptInInput,
      finalEast, finalInward, finalOutward]

/-- The first five unchanged inward roles retain their serial bonds. -/
theorem receiptBridge_inward_successor_bonds (kind : ReturnKind) :
    ReceiptBridgeBonded (.base (.receiptIn kind .s0))
        (.base (.receiptIn kind .s1)) finalInward ∧
      ReceiptBridgeBonded (.base (.receiptIn kind .s1))
        (.base (.receiptIn kind .s2)) finalInward ∧
      ReceiptBridgeBonded (.base (.receiptIn kind .s2))
        (.base (.receiptIn kind .s3)) finalInward ∧
      ReceiptBridgeBonded (.base (.receiptIn kind .s3))
        (.base (.receiptIn kind .s4)) finalInward ∧
      ReceiptBridgeBonded (.base (.receiptIn kind .s4))
        (.base (.receiptIn kind .s5)) finalInward := by
  constructor
  · apply receiptBridgeBonded_of_faces
        (glue := .inl (.receiptIn kind .s1)) <;>
      simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
        liftReturnPort, returnTile, returnTwoPorts, receiptInInput,
        receiptInOutput, finalInward, finalOutward]
  constructor
  · apply receiptBridgeBonded_of_faces
        (glue := .inl (.receiptIn kind .s2)) <;>
      simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
        liftReturnPort, returnTile, returnTwoPorts, receiptInInput,
        receiptInOutput, finalInward, finalOutward]
  constructor
  · apply receiptBridgeBonded_of_faces
        (glue := .inl (.receiptIn kind .s3)) <;>
      simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
        liftReturnPort, returnTile, returnTwoPorts, receiptInInput,
        receiptInOutput, finalInward, finalOutward]
  constructor
  · apply receiptBridgeBonded_of_faces
        (glue := .inl (.receiptIn kind .s4)) <;>
      simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
        liftReturnPort, returnTile, returnTwoPorts, receiptInInput,
        receiptInOutput, finalInward, finalOutward]
  · apply receiptBridgeBonded_of_faces
        (glue := .inl (.receiptIn kind .s5))
    · simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
        liftReturnPort, returnTile, returnTwoPorts,
        receiptInOutput, finalInward, finalOutward]
    · simp [receiptBridgeTile, patchedReturnTile, receiptBridgeTwoPorts,
        finalInward, finalOutward]

/-- The patched last inward tile enters the fresh upper bridge cell. -/
theorem receiptBridge_source_up_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.base (.receiptIn kind .s5))
      (.bridge (.up kind)) finalUp := by
  apply receiptBridgeBonded_of_faces (glue := .inr (.sourceUp kind)) <;>
    simp [receiptBridgeTile, patchedReturnTile, freshReceiptBridgeTile,
      receiptBridgeTwoPorts, finalOutward, finalUp, finalDown]

/-- The upper bridge cell turns east into the first private eastward cell. -/
theorem receiptBridge_up_eastFirst_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.bridge (.up kind))
      (.bridge (.eastFirst kind)) finalEast := by
  apply receiptBridgeBonded_of_faces
      (glue := .inr (.upperEastFirst kind)) <;>
    simp [receiptBridgeTile, freshReceiptBridgeTile,
      receiptBridgeTwoPorts, finalEast, finalWest, finalDown]

/-- The two upper eastward bridge cells share their private seam. -/
theorem receiptBridge_east_successor_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.bridge (.eastFirst kind))
      (.bridge (.eastSecond kind)) finalEast := by
  apply receiptBridgeBonded_of_faces
      (glue := .inr (.upperEastSecond kind)) <;>
    simp [receiptBridgeTile, freshReceiptBridgeTile,
      receiptBridgeTwoPorts, finalEast, finalWest]

/-- The second upper cell descends into the phase-two bridge turn. -/
theorem receiptBridge_eastSecond_downTurn_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.bridge (.eastSecond kind))
      (.bridge (.downTurn kind)) finalDown := by
  apply receiptBridgeBonded_of_faces (glue := .inr (.upperDown kind)) <;>
    simp [receiptBridgeTile, freshReceiptBridgeTile,
      receiptBridgeTwoPorts, receiptBridgeThreePorts,
      finalWest, finalUp, finalDown]

/-- At positive width the bridge turn continues east into phase three. -/
theorem receiptBridge_downTurn_transit_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.bridge (.downTurn kind))
      (.base (.receiptEast kind (finalReceiptTransitPhase 3)))
      finalEast := by
  apply receiptBridgeBonded_of_faces
      (glue := .inl (.receiptEast kind (finalReceiptTransitPhase 3)))
  · simp [receiptBridgeTile, freshReceiptBridgeTile,
      receiptBridgeThreePorts, finalEast, finalUp]
  · change liftReturnPort
      (returnTile (.receiptEast kind (finalReceiptTransitPhase 3))
        finalWest) = _
    rw [receiptEast_input]
    rfl

/-- At width zero the same bridge turn descends immediately into the existing
same-kind receipt-turn role. -/
theorem receiptBridge_downTurn_turn_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.bridge (.downTurn kind))
      (.base (.receiptTurn kind)) finalDown := by
  apply receiptBridgeBonded_of_faces (glue := .inl (.receiptTurn kind))
  · simp [receiptBridgeTile, freshReceiptBridgeTile,
      receiptBridgeThreePorts, finalEast, finalUp, finalDown]
  · simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, returnTile, returnTwoPorts, finalDown, finalUp]

/-- Consecutive period-twenty receipt phases remain positively bonded after
lifting into the patched carrier. -/
theorem receiptBridge_transit_successor_bond (kind : ReturnKind)
    (phase : Fin 20) :
    ReceiptBridgeBonded (.base (.receiptEast kind phase))
      (.base (.receiptEast kind (nextPhase20 phase))) finalEast := by
  apply receiptBridgeBonded_of_faces
      (glue := .inl (.receiptEast kind (nextPhase20 phase)))
  · simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, receiptEast_output]
  · change liftReturnPort
      (returnTile (.receiptEast kind (nextPhase20 phase)) finalWest) = _
    rw [receiptEast_input]
    rfl

/-- Phase arithmetic of consecutive horizontal cells agrees with the physical
successor operation. -/
theorem nextPhase20_finalReceiptTransitPhase (index : ℕ) :
    nextPhase20 (finalReceiptTransitPhase index) =
      finalReceiptTransitPhase (index + 1) := by
  apply Fin.ext
  simp [nextPhase20, finalReceiptTransitPhase]

/-- The final transit phase at every positive width is the distinguished
phase two that exposes the downward turn. -/
theorem finalReceiptTransitPhase_last (width : ℕ) :
    finalReceiptTransitPhase (20 * width + 2) = finalReceiptTurnPhase := by
  simp [finalReceiptTransitPhase, finalReceiptTurnPhase]

/-- The last horizontal phase of a positive-width bridge can enter the
existing receipt-turn role. -/
theorem receiptBridge_transitLast_turn_bond (kind : ReturnKind)
    (width : ℕ) :
    ReceiptBridgeBonded
      (.base (.receiptEast kind (finalReceiptTransitPhase (20 * width + 2))))
      (.base (.receiptTurn kind)) finalDown := by
  rw [finalReceiptTransitPhase_last]
  apply receiptBridgeBonded_of_faces (glue := .inl (.receiptTurn kind))
  · change liftReturnPort
      (returnTile (.receiptEast kind finalReceiptTurnPhase) finalDown) = _
    rw [(receiptEast_turn_iff kind finalReceiptTurnPhase).2 rfl]
    rfl
  · simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, returnTile, returnTwoPorts, finalDown, finalUp]

/-- The selected turn enters the first unchanged outward exit role. -/
theorem receiptBridge_turn_exitFirst_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.base (.receiptTurn kind))
      (.base (.receiptExit kind .first)) finalOutward := by
  apply receiptBridgeBonded_of_faces
      (glue := .inl (.receiptExit kind .first)) <;>
    simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, returnTile, returnTwoPorts, finalInward,
      finalOutward, finalUp]

/-- The first unchanged exit enters the second one. -/
theorem receiptBridge_exit_successor_bond (kind : ReturnKind) :
    ReceiptBridgeBonded (.base (.receiptExit kind .first))
      (.base (.receiptExit kind .second)) finalOutward := by
  apply receiptBridgeBonded_of_faces
      (glue := .inl (.receiptExit kind .second)) <;>
    simp [receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, returnTile, returnTwoPorts, finalInward,
      finalOutward]

/-! ## 3. Complete positive-bond chain -/

/-- Two origins follow when they share a positive physical bond in some
oriented direction. -/
def ReceiptBridgeFollows (left right : ReceiptBridgeOrigin) : Prop :=
  ∃ direction : Geometry.Direction 3,
    ReceiptBridgeBonded left right direction

private theorem receiptBridgeTransitOriginsFrom_isChain
    (kind : ReturnKind) (start count : ℕ) :
    List.IsChain ReceiptBridgeFollows
      (receiptBridgeTransitOriginsFrom kind start count) := by
  induction count generalizing start with
  | zero => simp [receiptBridgeTransitOriginsFrom]
  | succ count ih =>
      cases count with
      | zero => simp [receiptBridgeTransitOriginsFrom]
      | succ count =>
          change List.IsChain ReceiptBridgeFollows
            (.base (.receiptEast kind (finalReceiptTransitPhase start)) ::
              .base (.receiptEast kind
                (finalReceiptTransitPhase (start + 1))) ::
              receiptBridgeTransitOriginsFrom kind (start + 2) count)
          rw [List.isChain_cons_cons]
          constructor
          · refine ⟨finalEast, ?_⟩
            simpa [nextPhase20_finalReceiptTransitPhase] using
              receiptBridge_transit_successor_bond kind
                (finalReceiptTransitPhase start)
          · have tailChain := ih (start + 1)
            rw [receiptBridgeTransitOriginsFrom] at tailChain
            have indexEq : start + 1 + 1 = start + 2 := by omega
            simpa only [indexEq] using tailChain

private theorem receiptBridgeTransitOriginsFrom_last
    (kind : ReturnKind) (start count : ℕ) :
    (receiptBridgeTransitOriginsFrom kind start (count + 1)).getLast? =
      some (.base (.receiptEast kind
        (finalReceiptTransitPhase (start + count)))) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      rw [receiptBridgeTransitOriginsFrom]
      simpa [receiptBridgeTransitOriginsFrom, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih (start + 1)

private theorem receiptBridgePrefixOrigins_isChain (kind : ReturnKind) :
    List.IsChain ReceiptBridgeFollows
      (receiptBridgePrefixOrigins kind) := by
  simp [receiptBridgePrefixOrigins, receiptBridgeInOrigins,
    receiptBridgeFreshOrigins, ReceiptBridgeFollows]
  exact ⟨⟨finalWest, receiptBridge_start_west_bond kind⟩,
    ⟨finalInward, receiptBridge_west_inZero_bond kind⟩,
    ⟨finalInward, (receiptBridge_inward_successor_bonds kind).1⟩,
    ⟨finalInward, (receiptBridge_inward_successor_bonds kind).2.1⟩,
    ⟨finalInward, (receiptBridge_inward_successor_bonds kind).2.2.1⟩,
    ⟨finalInward, (receiptBridge_inward_successor_bonds kind).2.2.2.1⟩,
    ⟨finalInward, (receiptBridge_inward_successor_bonds kind).2.2.2.2⟩,
    ⟨finalUp, receiptBridge_source_up_bond kind⟩,
    ⟨finalEast, receiptBridge_up_eastFirst_bond kind⟩,
    ⟨finalEast, receiptBridge_east_successor_bond kind⟩,
    ⟨finalDown, receiptBridge_eastSecond_downTurn_bond kind⟩⟩

private theorem receiptBridgeSuffixOrigins_isChain (kind : ReturnKind) :
    List.IsChain ReceiptBridgeFollows
      (receiptBridgeSuffixOrigins kind) := by
  simp [receiptBridgeSuffixOrigins, ReceiptBridgeFollows]
  exact ⟨⟨finalOutward, receiptBridge_turn_exitFirst_bond kind⟩,
    ⟨finalOutward, receiptBridge_exit_successor_bond kind⟩⟩

/-- The complete origin word is one positive-bond chain for every width,
including the zero-width direct turn. -/
theorem receiptBridgeOrigins_isChain (kind : ReturnKind) (width : ℕ) :
    List.IsChain ReceiptBridgeFollows
      (receiptBridgeOrigins kind width) := by
  cases width with
  | zero =>
      simp [receiptBridgeOrigins, receiptBridgeTransitOrigins,
        receiptBridgeTransitOriginsFrom]
      apply (receiptBridgePrefixOrigins_isChain kind).append
        (receiptBridgeSuffixOrigins_isChain kind)
      intro lastRole lastMem firstRole firstMem
      simp [receiptBridgePrefixOrigins, receiptBridgeInOrigins,
        receiptBridgeFreshOrigins,
        receiptBridgeSuffixOrigins] at lastMem firstMem
      subst lastRole
      subst firstRole
      exact ⟨finalDown, receiptBridge_downTurn_turn_bond kind⟩
  | succ width =>
      have countPositive : 20 * (width + 1) = (20 * width + 19) + 1 := by
        omega
      have transitChain :
          List.IsChain ReceiptBridgeFollows
            (receiptBridgeTransitOrigins kind (width + 1)) := by
        exact receiptBridgeTransitOriginsFrom_isChain kind 3 _
      have prefixTransit :
          List.IsChain ReceiptBridgeFollows
            (receiptBridgePrefixOrigins kind ++
              receiptBridgeTransitOrigins kind (width + 1)) := by
        apply (receiptBridgePrefixOrigins_isChain kind).append transitChain
        intro lastRole lastMem firstRole firstMem
        simp [receiptBridgePrefixOrigins, receiptBridgeInOrigins,
          receiptBridgeFreshOrigins] at lastMem
        rw [receiptBridgeTransitOrigins, countPositive,
          receiptBridgeTransitOriginsFrom] at firstMem
        subst lastRole
        have firstRole_eq : firstRole =
            .base (.receiptEast kind (finalReceiptTransitPhase 3)) :=
          (Option.some.inj firstMem).symm
        subst firstRole
        exact ⟨finalEast, receiptBridge_downTurn_transit_bond kind⟩
      rw [receiptBridgeOrigins]
      apply prefixTransit.append (receiptBridgeSuffixOrigins_isChain kind)
      intro lastRole lastMem firstRole firstMem
      have lastTransit :
          (receiptBridgeTransitOrigins kind (width + 1)).getLast? =
            some (.base (.receiptEast kind
              (finalReceiptTransitPhase (20 * (width + 1) + 2)))) := by
        rw [receiptBridgeTransitOrigins]
        conv_lhs => rw [countPositive]
        have result := receiptBridgeTransitOriginsFrom_last kind 3
          (20 * width + 19)
        have phaseEq : finalReceiptTransitPhase (3 + (20 * width + 19)) =
            finalReceiptTransitPhase (20 * (width + 1) + 2) := by
          congr 1
          omega
        rw [phaseEq] at result
        exact result
      rw [List.getLast?_append_of_ne_nil] at lastMem
      · rw [lastTransit] at lastMem
        simp [receiptBridgeSuffixOrigins] at firstMem
        have lastRole_eq : lastRole =
            .base (.receiptEast kind
              (finalReceiptTransitPhase (20 * (width + 1) + 2))) := by
          simpa using lastMem.symm
        have firstRole_eq : firstRole = .base (.receiptTurn kind) :=
          firstMem.symm
        subst lastRole
        subst firstRole
        exact ⟨finalDown,
          receiptBridge_transitLast_turn_bond kind (width + 1)⟩
      · simp [receiptBridgeTransitOrigins, receiptBridgeTransitOriginsFrom,
          countPositive]

private theorem receiptBridge_zip_isChain
    {α β : Type*} {firstRelation : α → α → Prop}
    {secondRelation : β → β → Prop}
    {first : List α} {second : List β}
    (sameLength : first.length = second.length)
    (firstChain : List.IsChain firstRelation first)
    (secondChain : List.IsChain secondRelation second) :
    List.IsChain
      (fun left right =>
        firstRelation left.1 right.1 ∧ secondRelation left.2 right.2)
      (first.zip second) := by
  induction firstChain generalizing second with
  | nil =>
      cases second <;> simp_all
  | singleton firstValue =>
      cases second with
      | nil => simp_all
      | cons secondValue rest =>
          cases rest with
          | nil => exact List.IsChain.singleton (firstValue, secondValue)
          | cons nextValue tail => simp_all
  | @cons_cons firstValue nextFirst tail firstRel tailChain ih =>
      cases second with
      | nil => simp_all
      | cons secondValue rest =>
          cases rest with
          | nil => simp_all
          | cons nextSecond secondTail =>
              rw [List.isChain_cons_cons] at secondChain
              apply List.IsChain.cons_cons
              · exact ⟨firstRel, secondChain.1⟩
              · change List.IsChain
                  (fun left right => firstRelation left.1 right.1 ∧
                    secondRelation left.2 right.2)
                  ((nextFirst :: tail).zip (nextSecond :: secondTail))
                apply ih
                · simp_all
                · exact secondChain.2

/-- Every pair of consecutive schedule entries is geometrically adjacent and
also carries a positive physical bond in some named orientation. -/
theorem receiptBridgeSchedule_geometryAndBondChain (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    List.IsChain
      (fun left right =>
        Tile.Geometry.Adjacent left.1 right.1 ∧
          ReceiptBridgeFollows left.2 right.2)
      (receiptBridgeSchedule kind plane width) := by
  exact receiptBridge_zip_isChain
    (receiptBridgeSchedule_length_exact kind plane width)
    (finalDetouredReceiptPath_isChain plane width)
    (receiptBridgeOrigins_isChain kind width)

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
