/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.FrameInterface
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Ctl
import Tile.ATAM.InventoryFiber
import Mathlib.Tactic.DeriveFintype

/-!
# Fixed inventory for the final receipt, phased rail, and endpoint return

This is a Final-owned finite alphabet.  It does not reuse the legacy counter
roles or glues.  Width enters only through the occupancy selectors proved in
`ReceiptSelectors`; neither the glue nor role carrier contains a width,
coordinate, target tile, or program symbol.

The receipt and rail each use a period-twenty grammar.  Only the distinguished
receipt phase exposes a downward turn, and only the distinguished rail phase
exposes an upward stop.  A later frame construction must preoccupy alternative
cells to select the genuine width-dependent endpoints at temperature one.  The
six-cell climb and three-cell landing traverse use finite typed seams.

This module certifies the tile table and its local seam identities.  It does
not yet claim that a frame occupies the selectors or that the dynamic routes
are the only attachments in a composed system.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

/-! ## 1. Fixed phases and physical glue identities -/

set_option backward.isDefEq.respectTransparency false in
/-- Six typed steps in the receipt's inward entry. -/
inductive ReceiptInStep
  | s0 | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Two typed outward exit steps after the receipt turns down. -/
inductive ReceiptExitStep
  | first | second
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Two typed westward steps from the rail terminus to the private climb. -/
inductive ReturnWestStep
  | first | second
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Six typed outward climb steps. -/
inductive ReturnClimbStep
  | s0 | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Three typed eastward steps above the landing. -/
inductive ReturnEastStep
  | s0 | s1 | s2
  deriving DecidableEq, Fintype, Repr

/-- Fixed physical glue identities of the final return fragment.  Every seam
remembers whether the return continues into the decrement or scan writer, so
no physical bond can silently change the return kind. -/
inductive ReturnGlue where
  | receiptEntry : ReturnKind → ReturnGlue
  | receiptWest : ReturnKind → ReturnGlue
  | receiptIn : ReturnKind → ReceiptInStep → ReturnGlue
  | receiptEast : ReturnKind → Fin 20 → ReturnGlue
  | receiptTurn : ReturnKind → ReturnGlue
  | receiptExit : ReturnKind → ReceiptExitStep → ReturnGlue
  | railLaunch : ReturnKind → ReturnGlue
  | railStep : ReturnKind → Fin 20 → ReturnGlue
  | railStop : ReturnKind → ReturnGlue
  | returnWest : ReturnKind → ReturnWestStep → ReturnGlue
  | returnClimb : ReturnKind → ReturnClimbStep → ReturnGlue
  | returnEast : ReturnKind → ReturnEastStep → ReturnGlue
  | returnLanding : ReturnKind → ReturnGlue
  | nextHub : ReturnKind → ReturnGlue
  deriving DecidableEq, Fintype, Repr

/-- Every final return glue has unit strength. -/
def returnPhysics : GluePhysics ReturnGlue where
  strength := fun _ => 1

/-- Successor phase of a period-twenty receipt or rail seam. -/
def nextPhase20 (phase : Fin 20) : Fin 20 :=
  ⟨(phase.1 + 1) % 20, Nat.mod_lt _ (by omega)⟩

/-! ## 2. Fixed physical roles -/

/-- Owned physical roles of the final return fragment.  The kind parameter is
carried by every role, while the actual next-writer hub is deliberately absent:
it belongs to the writer inventory on the far side of the open boundary. -/
inductive ReturnRole where
  | receiptStart : ReturnKind → ReturnRole
  | receiptWest : ReturnKind → ReturnRole
  | receiptIn : ReturnKind → ReceiptInStep → ReturnRole
  | receiptEast : ReturnKind → Fin 20 → ReturnRole
  | receiptTurn : ReturnKind → ReturnRole
  | receiptExit : ReturnKind → ReceiptExitStep → ReturnRole
  | railHead : ReturnKind → ReturnRole
  | rail : ReturnKind → Fin 20 → ReturnRole
  | railStop : ReturnKind → ReturnRole
  | returnWest : ReturnKind → ReturnWestStep → ReturnRole
  | returnClimb : ReturnKind → ReturnClimbStep → ReturnRole
  | returnEast : ReturnKind → ReturnEastStep → ReturnRole
  | landing : ReturnKind → ReturnRole
  deriving DecidableEq, Fintype, Repr

/-- Return-kind projection from a physical glue identity. -/
def returnGlueKind : ReturnGlue → ReturnKind
  | .receiptEntry kind | .receiptWest kind | .receiptTurn kind
  | .railLaunch kind | .railStop kind | .returnLanding kind
  | .nextHub kind => kind
  | .receiptIn kind _ | .receiptEast kind _ | .receiptExit kind _
  | .railStep kind _ | .returnWest kind _ | .returnClimb kind _
  | .returnEast kind _ => kind

/-- Return-kind projection from an owned physical role. -/
def returnRoleKind : ReturnRole → ReturnKind
  | .receiptStart kind | .receiptWest kind | .receiptTurn kind
  | .railHead kind | .railStop kind | .landing kind => kind
  | .receiptIn kind _ | .receiptEast kind _ | .receiptExit kind _
  | .rail kind _ | .returnWest kind _ | .returnClimb kind _
  | .returnEast kind _ => kind

/-- A tile with one nonblank face. -/
def returnOnePort (direction : Geometry.Direction 3) (glue : ReturnGlue) :
    TileType 3 (GluePort ReturnGlue) := fun candidate =>
  if candidate = direction then some glue else none

/-- A tile with two named nonblank faces. -/
def returnTwoPorts (firstDirection : Geometry.Direction 3)
    (firstGlue : ReturnGlue) (secondDirection : Geometry.Direction 3)
    (secondGlue : ReturnGlue) : TileType 3 (GluePort ReturnGlue) :=
  fun candidate =>
    if candidate = firstDirection then some firstGlue
    else if candidate = secondDirection then some secondGlue
    else none

/-- A tile with three named nonblank faces. -/
def returnThreePorts (firstDirection : Geometry.Direction 3)
    (firstGlue : ReturnGlue) (secondDirection : Geometry.Direction 3)
    (secondGlue : ReturnGlue) (thirdDirection : Geometry.Direction 3)
    (thirdGlue : ReturnGlue) : TileType 3 (GluePort ReturnGlue) :=
  fun candidate =>
    if candidate = firstDirection then some firstGlue
    else if candidate = secondDirection then some secondGlue
    else if candidate = thirdDirection then some thirdGlue
    else none

/-- Glue consumed on the input face of a receipt-inward step. -/
def receiptInInput (kind : ReturnKind) : ReceiptInStep → ReturnGlue
  | .s0 => .receiptIn kind .s0
  | .s1 => .receiptIn kind .s1
  | .s2 => .receiptIn kind .s2
  | .s3 => .receiptIn kind .s3
  | .s4 => .receiptIn kind .s4
  | .s5 => .receiptIn kind .s5

/-- Glue published after a receipt-inward step. -/
def receiptInOutput (kind : ReturnKind) : ReceiptInStep → ReturnGlue
  | .s0 => .receiptIn kind .s1
  | .s1 => .receiptIn kind .s2
  | .s2 => .receiptIn kind .s3
  | .s3 => .receiptIn kind .s4
  | .s4 => .receiptIn kind .s5
  | .s5 => .receiptEast kind ⟨1, by omega⟩

/-- Glue consumed on one return-climb step. -/
def returnClimbInput (kind : ReturnKind) : ReturnClimbStep → ReturnGlue
  | .s0 => .returnClimb kind .s0
  | .s1 => .returnClimb kind .s1
  | .s2 => .returnClimb kind .s2
  | .s3 => .returnClimb kind .s3
  | .s4 => .returnClimb kind .s4
  | .s5 => .returnClimb kind .s5

/-- Glue published after one return-climb step. -/
def returnClimbOutput (kind : ReturnKind) : ReturnClimbStep → ReturnGlue
  | .s0 => .returnClimb kind .s1
  | .s1 => .returnClimb kind .s2
  | .s2 => .returnClimb kind .s3
  | .s3 => .returnClimb kind .s4
  | .s4 => .returnClimb kind .s5
  | .s5 => .returnEast kind .s0

/-- Glue consumed on one upper eastward return step. -/
def returnEastInput (kind : ReturnKind) : ReturnEastStep → ReturnGlue
  | .s0 => .returnEast kind .s0
  | .s1 => .returnEast kind .s1
  | .s2 => .returnEast kind .s2

/-- Glue published after one upper eastward return step. -/
def returnEastOutput (kind : ReturnKind) : ReturnEastStep → ReturnGlue
  | .s0 => .returnEast kind .s1
  | .s1 => .returnEast kind .s2
  | .s2 => .returnLanding kind

/-- Exact face function of a final return role. -/
def returnTile : ReturnRole → TileType 3 (GluePort ReturnGlue)
  | .receiptStart kind => returnTwoPorts finalOutward (.receiptEntry kind)
      finalWest (.receiptWest kind)
  | .receiptWest kind => returnTwoPorts finalEast (.receiptWest kind)
      finalInward (.receiptIn kind .s0)
  | .receiptIn kind .s5 => returnTwoPorts finalOutward (receiptInInput kind .s5)
      finalEast (receiptInOutput kind .s5)
  | .receiptIn kind step => returnTwoPorts finalOutward (receiptInInput kind step)
      finalInward (receiptInOutput kind step)
  | .receiptEast kind phase =>
      if phase = finalReceiptTurnPhase then
        returnThreePorts finalWest (.receiptEast kind phase) finalEast
          (.receiptEast kind (nextPhase20 phase)) finalDown (.receiptTurn kind)
      else
        returnTwoPorts finalWest (.receiptEast kind phase) finalEast
          (.receiptEast kind (nextPhase20 phase))
  | .receiptTurn kind => returnTwoPorts finalUp (.receiptTurn kind) finalOutward
      (.receiptExit kind .first)
  | .receiptExit kind .first =>
      returnTwoPorts finalInward (.receiptExit kind .first)
        finalOutward (.receiptExit kind .second)
  | .receiptExit kind .second =>
      returnTwoPorts finalInward (.receiptExit kind .second)
        finalUp (.railLaunch kind)
  | .railHead kind => returnTwoPorts finalDown (.railLaunch kind) finalWest
      (.railStep kind ⟨1, by omega⟩)
  | .rail kind phase =>
      if phase = finalTypedRailStopPhase then
        returnThreePorts finalEast (.railStep kind phase) finalWest
          (.railStep kind (nextPhase20 phase)) finalUp (.railStop kind)
      else
        returnTwoPorts finalEast (.railStep kind phase) finalWest
          (.railStep kind (nextPhase20 phase))
  | .railStop kind => returnTwoPorts finalDown (.railStop kind) finalWest
      (.returnWest kind .first)
  | .returnWest kind .first =>
      returnTwoPorts finalEast (.returnWest kind .first)
        finalWest (.returnWest kind .second)
  | .returnWest kind .second =>
      returnTwoPorts finalEast (.returnWest kind .second)
        finalOutward (.returnClimb kind .s0)
  | .returnClimb kind .s5 =>
      returnTwoPorts finalInward (returnClimbInput kind .s5)
        finalEast (returnClimbOutput kind .s5)
  | .returnClimb kind step =>
      returnTwoPorts finalInward (returnClimbInput kind step)
        finalOutward (returnClimbOutput kind step)
  | .returnEast kind .s2 =>
      returnTwoPorts finalWest (returnEastInput kind .s2)
        finalDown (returnEastOutput kind .s2)
  | .returnEast kind step =>
      returnTwoPorts finalWest (returnEastInput kind step)
        finalEast (returnEastOutput kind step)
  | .landing kind => returnTwoPorts finalUp (.returnLanding kind)
      finalEast (.nextHub kind)

/-- Direction of the canonical input face that identifies a return role. -/
def returnInputDirection : ReturnRole → Geometry.Direction 3
  | .receiptStart _ => finalOutward
  | .receiptWest _ => finalEast
  | .receiptIn _ _ => finalOutward
  | .receiptEast _ _ => finalWest
  | .receiptTurn _ => finalUp
  | .receiptExit _ _ => finalInward
  | .railHead _ => finalDown
  | .rail _ _ => finalEast
  | .railStop _ => finalDown
  | .returnWest _ _ => finalEast
  | .returnClimb _ _ => finalInward
  | .returnEast _ _ => finalWest
  | .landing _ => finalUp

/-- Glue on the canonical input face that identifies a return role. -/
def returnInputGlue : ReturnRole → ReturnGlue
  | .receiptStart kind => .receiptEntry kind
  | .receiptWest kind => .receiptWest kind
  | .receiptIn kind step => receiptInInput kind step
  | .receiptEast kind phase => .receiptEast kind phase
  | .receiptTurn kind => .receiptTurn kind
  | .receiptExit kind step => .receiptExit kind step
  | .railHead kind => .railLaunch kind
  | .rail kind phase => .railStep kind phase
  | .railStop kind => .railStop kind
  | .returnWest kind step => .returnWest kind step
  | .returnClimb kind step => returnClimbInput kind step
  | .returnEast kind step => returnEastInput kind step
  | .landing kind => .returnLanding kind

/-- The identifying input seam has the same return kind as its role. -/
@[simp]
theorem returnInputGlue_kind (role : ReturnRole) :
    returnGlueKind (returnInputGlue role) = returnRoleKind role := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals rfl

/-- Every role carries its identifying input glue on its canonical input face. -/
theorem returnTile_input (role : ReturnRole) :
    returnTile role (returnInputDirection role) = some (returnInputGlue role) := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try by_cases ‹Fin 20› = finalReceiptTurnPhase
  all_goals try by_cases ‹Fin 20› = finalTypedRailStopPhase
  all_goals
    simp_all [returnTile, returnInputDirection, returnInputGlue, receiptInInput,
      returnClimbInput, returnEastInput, returnTwoPorts,
      returnThreePorts]

/-- Decode a role from its direction-sensitive input-glue family.  Arbitrary
tiles outside this fragment may fail to decode. -/
def decodeReturnTile (tile : TileType 3 (GluePort ReturnGlue)) :
    Option ReturnRole :=
  match tile finalOutward with
  | some (.receiptEntry kind) => some (.receiptStart kind)
  | some (.receiptIn kind step) => some (.receiptIn kind step)
  | _ =>
    match tile finalWest with
    | some (.receiptEast kind phase) => some (.receiptEast kind phase)
    | some (.returnEast kind step) => some (.returnEast kind step)
    | _ =>
      match tile finalEast with
      | some (.receiptWest kind) => some (.receiptWest kind)
      | some (.railStep kind phase) => some (.rail kind phase)
      | some (.returnWest kind step) => some (.returnWest kind step)
      | _ =>
        match tile finalUp with
        | some (.receiptTurn kind) => some (.receiptTurn kind)
        | some (.returnLanding kind) => some (.landing kind)
        | _ =>
          match tile finalDown with
          | some (.railLaunch kind) => some (.railHead kind)
          | some (.railStop kind) => some (.railStop kind)
          | _ =>
            match tile finalInward with
            | some (.receiptExit kind step) => some (.receiptExit kind step)
            | some (.returnClimb kind step) => some (.returnClimb kind step)
            | _ => none

/-- Decoding the physical tile of a role recovers that role. -/
theorem decodeReturnTile_returnTile (role : ReturnRole) :
    decodeReturnTile (returnTile role) = some role := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try by_cases ‹Fin 20› = finalReceiptTurnPhase
  all_goals try by_cases ‹Fin 20› = finalTypedRailStopPhase
  all_goals
    simp_all [decodeReturnTile, returnTile, receiptInInput,
      returnClimbInput, returnClimbOutput, returnEastInput,
      returnTwoPorts, returnThreePorts, finalEast, finalWest,
      finalInward, finalOutward, finalUp, finalDown]

/-- Distinct nominal roles define distinct physical face functions. -/
theorem returnTile_injective : Function.Injective returnTile := by
  intro first second equality
  have decoded := congrArg decodeReturnTile equality
  rw [decodeReturnTile_returnTile, decodeReturnTile_returnTile] at decoded
  exact Option.some.inj decoded

/-- The physical tile inventory is the image of the fixed role carrier. -/
def returnTileSet : Finset (TileType 3 (GluePort ReturnGlue)) :=
  Finset.univ.image returnTile

/-- Physical membership is exactly existence of a role origin. -/
theorem mem_returnTileSet_iff (candidate : TileType 3 (GluePort ReturnGlue)) :
    candidate ∈ returnTileSet ↔ ∃ role, returnTile role = candidate := by
  simp [returnTileSet]

/-! ## 3. Exact face-incidence and positive-bond ledgers

The occurrence ledger below is defined from the frozen face table, not from a
candidate schedule.  Consequently its bond classifier covers every pair of
physical role origins and every orientation, including reverse contacts and
contacts that a later occupancy invariant must rule out geometrically.
-/

/-- One role origin carries one named nonblank glue on one named face. -/
def ReturnFaceUse (role : ReturnRole) (direction : Geometry.Direction 3)
    (glue : ReturnGlue) : Prop :=
  returnTile role direction = some glue

/-- The complete declared positive-contact ledger consists of matching
nonblank occurrences on opposite faces. -/
def DeclaredReturnPositiveBond (first second : ReturnRole)
    (direction : Geometry.Direction 3) : Prop :=
  ∃ glue, ReturnFaceUse first direction glue ∧
    ReturnFaceUse second direction.opposite glue

/-- Membership in the finite positive-contact ledger is decidable. -/
instance declaredReturnPositiveBondDecidable (first second : ReturnRole)
    (direction : Geometry.Direction 3) :
    Decidable (DeclaredReturnPositiveBond first second direction) := by
  unfold DeclaredReturnPositiveBond ReturnFaceUse
  infer_instance

/-- Concrete strength is positive exactly for a matching pair in the complete
face-occurrence ledger. -/
theorem return_positive_bond_iff_declared (first second : ReturnRole)
    (direction : Geometry.Direction 3) :
    0 < bondStrength returnPhysics.interactionLaw
        (returnTile first) (returnTile second) direction ↔
      DeclaredReturnPositiveBond first second direction := by
  change 0 < returnPhysics.bond (returnTile first direction)
      (returnTile second direction.opposite) ↔
    DeclaredReturnPositiveBond first second direction
  rw [GluePhysics.bond_pos_iff]
  simp [DeclaredReturnPositiveBond, ReturnFaceUse, returnPhysics]

/-- Every nonblank face of a role carries that role's return kind.  This is
the local invariant that prevents a decrement route from bonding into a scan
route even when their geometric shapes coincide. -/
theorem returnTile_face_kind {role : ReturnRole}
    {direction : Geometry.Direction 3} {glue : ReturnGlue}
    (face : returnTile role direction = some glue) :
    returnGlueKind glue = returnRoleKind role := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try by_cases ‹Fin 20› = finalReceiptTurnPhase
  all_goals try by_cases ‹Fin 20› = finalTypedRailStopPhase
  all_goals
    simp_all [returnTile, receiptInInput, receiptInOutput, returnClimbInput,
      returnClimbOutput, returnEastInput, returnEastOutput,
      returnTwoPorts, returnThreePorts]
  all_goals split_ifs at face <;> simp_all
  all_goals rcases face with rfl
  all_goals rfl

/-- A positive physical bond can only join roles of the same return kind. -/
theorem return_positive_bond_kind_eq {first second : ReturnRole}
    {direction : Geometry.Direction 3}
    (positive : 0 < bondStrength returnPhysics.interactionLaw
      (returnTile first) (returnTile second) direction) :
    returnRoleKind first = returnRoleKind second := by
  rw [return_positive_bond_iff_declared] at positive
  rcases positive with ⟨glue, firstFace, secondFace⟩
  rw [← returnTile_face_kind firstFace, ← returnTile_face_kind secondFace]

/-- Roles of different return kinds have no positive physical bond in any
orientation. -/
theorem no_return_positive_bond_of_kind_ne {first second : ReturnRole}
    (different : returnRoleKind first ≠ returnRoleKind second)
    (direction : Geometry.Direction 3) :
    ¬ 0 < bondStrength returnPhysics.interactionLaw
      (returnTile first) (returnTile second) direction :=
  fun positive => different (return_positive_bond_kind_eq positive)

/-! ## 4. Exact local seam equations -/

/-- Every receipt-transit tile consumes its phase seam on the west face. -/
@[simp]
theorem receiptEast_input (kind : ReturnKind) (phase : Fin 20) :
    returnTile (.receiptEast kind phase) finalWest =
      some (.receiptEast kind phase) := by
  by_cases h : phase = finalReceiptTurnPhase <;>
    simp [returnTile, h, returnTwoPorts, returnThreePorts, finalWest]

/-- Every receipt-transit tile publishes the successor phase to the east. -/
@[simp]
theorem receiptEast_output (kind : ReturnKind) (phase : Fin 20) :
    returnTile (.receiptEast kind phase) finalEast =
      some (.receiptEast kind (nextPhase20 phase)) := by
  by_cases h : phase = finalReceiptTurnPhase <;>
    simp [returnTile, h, returnTwoPorts, returnThreePorts, finalEast,
      finalWest]

/-- Exactly the distinguished receipt phase exposes the downward turn seam. -/
theorem receiptEast_turn_iff (kind : ReturnKind) (phase : Fin 20) :
    returnTile (.receiptEast kind phase) finalDown =
      some (.receiptTurn kind) ↔
      phase = finalReceiptTurnPhase := by
  by_cases h : phase = finalReceiptTurnPhase
  · simp [returnTile, h, returnThreePorts, finalEast, finalWest, finalDown]
  · simp [returnTile, h, returnTwoPorts, finalEast, finalWest, finalDown]

/-- Every rail phase consumes its phase seam from the east. -/
@[simp]
theorem rail_input (kind : ReturnKind) (phase : Fin 20) :
    returnTile (.rail kind phase) finalEast = some (.railStep kind phase) := by
  by_cases h : phase = finalTypedRailStopPhase <;>
    simp [returnTile, h, returnTwoPorts, returnThreePorts, finalEast]

/-- Every rail phase publishes the successor phase to the west. -/
@[simp]
theorem rail_output (kind : ReturnKind) (phase : Fin 20) :
    returnTile (.rail kind phase) finalWest =
      some (.railStep kind (nextPhase20 phase)) := by
  by_cases h : phase = finalTypedRailStopPhase <;>
    simp [returnTile, h, returnTwoPorts, returnThreePorts, finalEast,
      finalWest]

/-- Exactly the distinguished rail phase exposes the upward stop seam. -/
theorem rail_stop_iff (kind : ReturnKind) (phase : Fin 20) :
    returnTile (.rail kind phase) finalUp = some (.railStop kind) ↔
      phase = finalTypedRailStopPhase := by
  by_cases h : phase = finalTypedRailStopPhase
  · simp [returnTile, h, returnThreePorts, finalEast, finalWest, finalUp]
  · simp [returnTile, h, returnTwoPorts, finalEast, finalWest, finalUp]

/-- The receipt-to-return chord is physically blank on the return tile's
downward face. -/
@[simp]
theorem returnFirstWest_down_blank (kind : ReturnKind) :
    returnTile (.returnWest kind .first) finalDown = none := by
  simp [returnTile, returnTwoPorts, finalEast, finalWest, finalDown]

/-- The receipt forward-selector tile family has no upward face, so the other
side of the receipt-to-return chord is also blank. -/
theorem receiptIn_up_blank (kind : ReturnKind) (step : ReceiptInStep) :
    returnTile (.receiptIn kind step) finalUp = none := by
  cases step <;>
    simp [returnTile, returnTwoPorts, finalEast, finalInward, finalOutward,
      finalUp]

/-- The fourth inward receipt tile occupies the rail's forward-selector cell;
its east face is blank toward the endpoint continuation. -/
@[simp]
theorem receiptIn_s3_east_blank (kind : ReturnKind) :
    returnTile (.receiptIn kind .s3) finalEast = none := by
  simp [returnTile, returnTwoPorts, finalEast, finalInward, finalOutward]

/-- The last inward receipt tile turns east and publishes the first horizontal
phase seam. -/
@[simp]
theorem receiptIn_s5_east_output (kind : ReturnKind) :
    returnTile (.receiptIn kind .s5) finalEast =
      some (.receiptEast kind ⟨1, by omega⟩) := by
  simp [returnTile, returnTwoPorts, receiptInOutput, finalEast,
    finalOutward]

/-- The final upper-return tile turns downward and publishes the landing seam. -/
@[simp]
theorem returnEast_s2_down_output (kind : ReturnKind) :
    returnTile (.returnEast kind .s2) finalDown =
      some (.returnLanding kind) := by
  simp [returnTile, returnTwoPorts, returnEastOutput,
    finalWest, finalDown]

/-- The final climb tile turns east and publishes the first upper-return seam. -/
@[simp]
theorem returnClimb_s5_east_output (kind : ReturnKind) :
    returnTile (.returnClimb kind .s5) finalEast =
      some (.returnEast kind .s0) := by
  simp [returnTile, returnTwoPorts, returnClimbOutput,
    finalInward, finalEast]

/-- The landing exposes the typed next-writer boundary seam.  This is a face
equation only: the return inventory deliberately contains no proxy hub tile. -/
@[simp]
theorem returnLanding_nextHub_face (kind : ReturnKind) :
    returnTile (.landing kind) finalEast = some (.nextHub kind) := by
  simp [returnTile, returnTwoPorts, finalEast, finalUp]

private def returnRoleEquiv : ReturnRole ≃ (ReturnKind ×
    (Unit ⊕ Unit ⊕ ReceiptInStep ⊕ Fin 20 ⊕ Unit ⊕ ReceiptExitStep ⊕ Unit ⊕ Fin 20 ⊕ Unit ⊕
    ReturnWestStep ⊕ ReturnClimbStep ⊕ ReturnEastStep ⊕ Unit)) where
  toFun
    | .receiptStart k => (k, .inl ())
    | .receiptWest k => (k, .inr (.inl ()))
    | .receiptIn k a => (k, .inr (.inr (.inl a)))
    | .receiptEast k a => (k, .inr (.inr (.inr (.inl a))))
    | .receiptTurn k => (k, .inr (.inr (.inr (.inr (.inl ())))))
    | .receiptExit k a => (k, .inr (.inr (.inr (.inr (.inr (.inl a))))))
    | .railHead k => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .rail k a => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
    | .railStop k => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))
    | .returnWest k a => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))))
    | .returnClimb k a => (k, .inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (.inl a)))))))))))
    | .returnEast k a => (k, .inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))))))
    | .landing k => (k, .inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (.inr (())))))))))))))
  invFun
    | (k, .inl ⟨⟩) => .receiptStart k
    | (k, .inr (.inl ⟨⟩)) => .receiptWest k
    | (k, .inr (.inr (.inl a))) => .receiptIn k a
    | (k, .inr (.inr (.inr (.inl a)))) => .receiptEast k a
    | (k, .inr (.inr (.inr (.inr (.inl ⟨⟩))))) => .receiptTurn k
    | (k, .inr (.inr (.inr (.inr (.inr (.inl a)))))) => .receiptExit k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟩))))))) => .railHead k
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => .rail k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟩))))))))) => .railStop k
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))))) => .returnWest k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inl a))))))))))) => .returnClimb k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inl a)))))))))))) => .returnEast k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (⟨⟩))))))))))))) => .landing k
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro
        ⟨k, (⟨⟩ | (⟨⟩ | (a | (a | (⟨⟩ | (a | (⟨⟩ | (a | (⟨⟩ | (a | (a | (a | ⟨⟩))))))))))))⟩ <;> rfl

/-- The fixed return inventory has sixty-five owned roles for each of the two
return kinds, hence one hundred thirty nominal roles. -/
theorem card_returnRole : Fintype.card ReturnRole = 130 := by
  have hkind : Fintype.card ReturnKind = 2 := by decide
  have hin : Fintype.card ReceiptInStep = 6 := by decide
  have hexit : Fintype.card ReceiptExitStep = 2 := by decide
  have hwest : Fintype.card ReturnWestStep = 2 := by decide
  have hclimb : Fintype.card ReturnClimbStep = 6 := by decide
  have heast : Fintype.card ReturnEastStep = 3 := by decide
  rw [Fintype.card_congr returnRoleEquiv]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unique, hkind, hin, hexit, hwest, hclimb, heast]

/-- Injectivity makes the physical tile inventory contain exactly one hundred thirty
tiles. -/
theorem card_returnTileSet : returnTileSet.card = 130 := by
  rw [returnTileSet, Finset.card_image_iff.mpr returnTile_injective.injOn]
  exact card_returnRole

private def returnGlueEquiv : ReturnGlue ≃ (ReturnKind ×
    (Unit ⊕ Unit ⊕ ReceiptInStep ⊕ Fin 20 ⊕ Unit ⊕ ReceiptExitStep ⊕ Unit ⊕ Fin 20 ⊕ Unit ⊕
    ReturnWestStep ⊕ ReturnClimbStep ⊕ ReturnEastStep ⊕ Unit ⊕ Unit)) where
  toFun
    | .receiptEntry k => (k, .inl ())
    | .receiptWest k => (k, .inr (.inl ()))
    | .receiptIn k a => (k, .inr (.inr (.inl a)))
    | .receiptEast k a => (k, .inr (.inr (.inr (.inl a))))
    | .receiptTurn k => (k, .inr (.inr (.inr (.inr (.inl ())))))
    | .receiptExit k a => (k, .inr (.inr (.inr (.inr (.inr (.inl a))))))
    | .railLaunch k => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .railStep k a => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
    | .railStop k => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))
    | .returnWest k a => (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))))
    | .returnClimb k a => (k, .inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (.inl a)))))))))))
    | .returnEast k a => (k, .inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))))))
    | .returnLanding k => (k, .inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))
    | .nextHub k => (k, .inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (()))))))))))))))
  invFun
    | (k, .inl ⟨⟩) => .receiptEntry k
    | (k, .inr (.inl ⟨⟩)) => .receiptWest k
    | (k, .inr (.inr (.inl a))) => .receiptIn k a
    | (k, .inr (.inr (.inr (.inl a)))) => .receiptEast k a
    | (k, .inr (.inr (.inr (.inr (.inl ⟨⟩))))) => .receiptTurn k
    | (k, .inr (.inr (.inr (.inr (.inr (.inl a)))))) => .receiptExit k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟩))))))) => .railLaunch k
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => .railStep k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟩))))))))) => .railStop k
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))))) => .returnWest k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inl a))))))))))) => .returnClimb k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inl a)))))))))))) => .returnEast k a
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inl ⟨⟩))))))))))))) => .returnLanding k
    | (k, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr (.inr (.inr (.inr (⟨⟩)))))))))))))) => .nextHub k
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro ⟨k, (⟨⟩ | (⟨⟩ | (a | (a | (⟨⟩ | (a | (⟨⟩ | (a | (⟨⟩ | (a | (a | (a | (⟨⟩ | ⟨⟩)))))))))))))⟩ <;> rfl

/-- The sixty-six route seams are duplicated across the two return kinds, so
the fixed glue carrier has one hundred thirty-two physical identities. -/
theorem card_returnGlue : Fintype.card ReturnGlue = 132 := by
  have hkind : Fintype.card ReturnKind = 2 := by decide
  have hin : Fintype.card ReceiptInStep = 6 := by decide
  have hexit : Fintype.card ReceiptExitStep = 2 := by decide
  have hwest : Fintype.card ReturnWestStep = 2 := by decide
  have hclimb : Fintype.card ReturnClimbStep = 6 := by decide
  have heast : Fintype.card ReturnEastStep = 3 := by decide
  rw [Fintype.card_congr returnGlueEquiv]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unique, hkind, hin, hexit, hwest, hclimb, heast]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
