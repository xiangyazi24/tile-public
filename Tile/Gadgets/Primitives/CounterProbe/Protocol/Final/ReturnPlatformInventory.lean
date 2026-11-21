/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptBridgeSchedule
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.UnderpassRailPortInversion

/-!
# Composed physical inventory for the repaired return platform

The canonical return subsystem must not retain the obsolete straight-rail
roles.  This module therefore defines a fresh role carrier containing only the
tail-safe receipt, its private bridge, the underpass rail, and the endpoint
return.  Two boundary tiles are patched at composition time:

* the second receipt exit publishes the underpass entry seam;
* the selected underpass stop publishes the typed return-west seam.

All other faces are injected without defaults into a disjoint sum carrier.
The physical decoder proves that nominal role counting does not hide aliases.
This remains a return-subsystem inventory; the actual next-writer hub is an
open typed boundary and is not included here.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

/-! ## 1. Fresh carrier and safe role set -/

/-- Glue carrier of the composed return subsystem. -/
abbrev ReturnPlatformGlue := ReceiptBridgeLabel ⊕ UnderpassRailGlue

/-- Exactly the roles retained by the repaired return subsystem.  The three
obsolete straight-rail families from `ReturnRole` are absent. -/
inductive ReturnPlatformRole where
  | receiptStart : ReturnKind → ReturnPlatformRole
  | receiptWest : ReturnKind → ReturnPlatformRole
  | receiptIn : ReturnKind → ReceiptInStep → ReturnPlatformRole
  | receiptEast : ReturnKind → Fin 20 → ReturnPlatformRole
  | receiptTurn : ReturnKind → ReturnPlatformRole
  | receiptExit : ReturnKind → ReceiptExitStep → ReturnPlatformRole
  | returnWest : ReturnKind → ReturnWestStep → ReturnPlatformRole
  | returnClimb : ReturnKind → ReturnClimbStep → ReturnPlatformRole
  | returnEast : ReturnKind → ReturnEastStep → ReturnPlatformRole
  | landing : ReturnKind → ReturnPlatformRole
  | bridge : ReceiptBridgeRole → ReturnPlatformRole
  | rail : UnderpassRailRole → ReturnPlatformRole
  deriving DecidableEq, Fintype, Repr

/-- Every platform glue has unit strength. -/
def returnPlatformPhysics : GluePhysics ReturnPlatformGlue where
  strength := fun _ => 1

/-- Return-kind projection from the composed glue carrier. -/
def returnPlatformGlueKind : ReturnPlatformGlue → ReturnKind
  | .inl receiptGlue => receiptBridgeLabelKind receiptGlue
  | .inr railGlue => underpassRailGlueKind railGlue

/-- Return-kind projection from the fresh platform role carrier. -/
def returnPlatformRoleKind : ReturnPlatformRole → ReturnKind
  | .receiptStart kind | .receiptWest kind | .receiptTurn kind
  | .landing kind => kind
  | .receiptIn kind _ | .receiptEast kind _ | .receiptExit kind _
  | .returnWest kind _ | .returnClimb kind _ | .returnEast kind _ => kind
  | .bridge role => receiptBridgeRoleKind role
  | .rail role => underpassRailRoleKind role

/-! ## 2. Facewise injections and the two composition patches -/

/-- Inject one receipt-carrier port into the left platform summand. -/
def liftReceiptBridgePort :
    GluePort ReceiptBridgeLabel → GluePort ReturnPlatformGlue
  | none => none
  | some glue => some (.inl glue)

/-- Inject one underpass-rail port into the right platform summand. -/
def liftUnderpassRailPort :
    GluePort UnderpassRailGlue → GluePort ReturnPlatformGlue
  | none => none
  | some glue => some (.inr glue)

/-- Facewise injection of one patched receipt tile. -/
def liftReceiptBridgeTile (origin : ReceiptBridgeOrigin) :
    TileType 3 (GluePort ReturnPlatformGlue) := fun direction =>
  liftReceiptBridgePort (receiptBridgeTile origin direction)

/-- Facewise injection of one standalone underpass tile. -/
def liftUnderpassRailTile (role : UnderpassRailRole) :
    TileType 3 (GluePort ReturnPlatformGlue) := fun direction =>
  liftUnderpassRailPort (underpassRailTile role direction)

/-- Two-port tile over the composed return carrier. -/
def returnPlatformTwoPorts (firstDirection : Geometry.Direction 3)
    (firstGlue : ReturnPlatformGlue)
    (secondDirection : Geometry.Direction 3)
    (secondGlue : ReturnPlatformGlue) :
    TileType 3 (GluePort ReturnPlatformGlue) := fun direction =>
  if direction = firstDirection then some firstGlue
  else if direction = secondDirection then some secondGlue
  else none

/-- Exact physical tile table of the repaired return platform. -/
def returnPlatformTile :
    ReturnPlatformRole → TileType 3 (GluePort ReturnPlatformGlue)
  | .receiptStart kind =>
      liftReceiptBridgeTile (.base (.receiptStart kind))
  | .receiptWest kind =>
      liftReceiptBridgeTile (.base (.receiptWest kind))
  | .receiptIn kind step =>
      liftReceiptBridgeTile (.base (.receiptIn kind step))
  | .receiptEast kind phase =>
      liftReceiptBridgeTile (.base (.receiptEast kind phase))
  | .receiptTurn kind =>
      liftReceiptBridgeTile (.base (.receiptTurn kind))
  | .receiptExit kind .first =>
      liftReceiptBridgeTile (.base (.receiptExit kind .first))
  | .receiptExit kind .second =>
      returnPlatformTwoPorts finalInward
        (.inl (.inl (.receiptExit kind .second))) finalUp
        (.inr (.entry kind))
  | .returnWest kind step =>
      liftReceiptBridgeTile (.base (.returnWest kind step))
  | .returnClimb kind step =>
      liftReceiptBridgeTile (.base (.returnClimb kind step))
  | .returnEast kind step =>
      liftReceiptBridgeTile (.base (.returnEast kind step))
  | .landing kind =>
      liftReceiptBridgeTile (.base (.landing kind))
  | .bridge role => liftReceiptBridgeTile (.bridge role)
  | .rail (.stop kind) =>
      returnPlatformTwoPorts finalDown (.inr (.stopIn kind)) finalWest
        (.inl (.inl (.returnWest kind .first)))
  | .rail role => liftUnderpassRailTile role

/-! ## 3. Kind and positive-contact ledgers -/

/-- Injecting a receipt face preserves its kind. -/
theorem liftReceiptBridgeTile_face_kind {origin : ReceiptBridgeOrigin}
    {direction : Geometry.Direction 3} {glue : ReturnPlatformGlue}
    (face : liftReceiptBridgeTile origin direction = some glue) :
    returnPlatformGlueKind glue = receiptBridgeOriginKind origin := by
  unfold liftReceiptBridgeTile at face
  cases hface : receiptBridgeTile origin direction with
  | none => simp [hface, liftReceiptBridgePort] at face
  | some receiptGlue =>
      simp [hface, liftReceiptBridgePort] at face
      subst glue
      exact receiptBridgeTile_face_kind hface

/-- Injecting an underpass face preserves its kind. -/
theorem liftUnderpassRailTile_face_kind {role : UnderpassRailRole}
    {direction : Geometry.Direction 3} {glue : ReturnPlatformGlue}
    (face : liftUnderpassRailTile role direction = some glue) :
    returnPlatformGlueKind glue = underpassRailRoleKind role := by
  unfold liftUnderpassRailTile at face
  cases hface : underpassRailTile role direction with
  | none => simp [hface, liftUnderpassRailPort] at face
  | some railGlue =>
      simp [hface, liftUnderpassRailPort] at face
      subst glue
      exact underpassRailTile_face_kind role direction railGlue hface

/-- Every nonblank platform face carries its role's return kind. -/
theorem returnPlatformTile_face_kind {role : ReturnPlatformRole}
    {direction : Geometry.Direction 3} {glue : ReturnPlatformGlue}
    (face : returnPlatformTile role direction = some glue) :
    returnPlatformGlueKind glue = returnPlatformRoleKind role := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try cases_type ReceiptBridgeRole
  all_goals try cases_type UnderpassRailRole
  all_goals try cases_type FinalRailDipStage
  all_goals try
    (change liftReceiptBridgeTile _ direction = some glue at face
     exact liftReceiptBridgeTile_face_kind face)
  all_goals try
    (change liftUnderpassRailTile _ direction = some glue at face
     exact liftUnderpassRailTile_face_kind face)
  all_goals
    simp only [returnPlatformTile, returnPlatformTwoPorts] at face
  all_goals split_ifs at face
  all_goals have glue_eq := Option.some.inj face
  all_goals subst glue
  all_goals rfl

/-- One named nonblank face occurrence in the platform inventory. -/
def ReturnPlatformFaceUse (role : ReturnPlatformRole)
    (direction : Geometry.Direction 3) (glue : ReturnPlatformGlue) : Prop :=
  returnPlatformTile role direction = some glue

/-- Complete matching-face positive-contact ledger of the platform. -/
def DeclaredReturnPlatformPositiveBond (left right : ReturnPlatformRole)
    (direction : Geometry.Direction 3) : Prop :=
  ∃ glue, ReturnPlatformFaceUse left direction glue ∧
    ReturnPlatformFaceUse right direction.opposite glue

/-- Concrete positive strength is exactly membership in the complete
platform face ledger. -/
theorem returnPlatform_positive_bond_iff_declared
    (left right : ReturnPlatformRole) (direction : Geometry.Direction 3) :
    0 < bondStrength returnPlatformPhysics.interactionLaw
        (returnPlatformTile left) (returnPlatformTile right) direction ↔
      DeclaredReturnPlatformPositiveBond left right direction := by
  change 0 < returnPlatformPhysics.bond (returnPlatformTile left direction)
      (returnPlatformTile right direction.opposite) ↔ _
  rw [GluePhysics.bond_pos_iff]
  simp [DeclaredReturnPlatformPositiveBond, ReturnPlatformFaceUse,
    returnPlatformPhysics]

/-- A positive platform bond cannot change return kind. -/
theorem returnPlatform_positive_bond_kind_eq
    {left right : ReturnPlatformRole} {direction : Geometry.Direction 3}
    (positive : 0 < bondStrength returnPlatformPhysics.interactionLaw
      (returnPlatformTile left) (returnPlatformTile right) direction) :
    returnPlatformRoleKind left = returnPlatformRoleKind right := by
  rw [returnPlatform_positive_bond_iff_declared] at positive
  rcases positive with ⟨glue, leftFace, rightFace⟩
  rw [← returnPlatformTile_face_kind leftFace,
    ← returnPlatformTile_face_kind rightFace]

/-! ## 4. Physical decoder and finite tile set -/

/-- Project a platform port to the receipt carrier. -/
def projectReceiptBridgePort :
    GluePort ReturnPlatformGlue → GluePort ReceiptBridgeLabel
  | some (.inl glue) => some glue
  | _ => none

/-- Project a platform port to the underpass carrier. -/
def projectUnderpassRailPort :
    GluePort ReturnPlatformGlue → GluePort UnderpassRailGlue
  | some (.inr glue) => some glue
  | _ => none

/-- Facewise receipt projection of a platform tile. -/
def projectReceiptBridgeTile
    (tile : TileType 3 (GluePort ReturnPlatformGlue)) :
    TileType 3 (GluePort ReceiptBridgeLabel) := fun direction =>
  projectReceiptBridgePort (tile direction)

/-- Facewise rail projection of a platform tile. -/
def projectUnderpassRailTile
    (tile : TileType 3 (GluePort ReturnPlatformGlue)) :
    TileType 3 (GluePort UnderpassRailGlue) := fun direction =>
  projectUnderpassRailPort (tile direction)

/-- Convert a decoded safe receipt origin to its platform role; obsolete
straight-rail roles deliberately fail. -/
def returnPlatformRoleOfReceiptOrigin :
    ReceiptBridgeOrigin → Option ReturnPlatformRole
  | .base (.receiptStart kind) => some (.receiptStart kind)
  | .base (.receiptWest kind) => some (.receiptWest kind)
  | .base (.receiptIn kind step) => some (.receiptIn kind step)
  | .base (.receiptEast kind phase) => some (.receiptEast kind phase)
  | .base (.receiptTurn kind) => some (.receiptTurn kind)
  | .base (.receiptExit kind step) => some (.receiptExit kind step)
  | .base (.returnWest kind step) => some (.returnWest kind step)
  | .base (.returnClimb kind step) => some (.returnClimb kind step)
  | .base (.returnEast kind step) => some (.returnEast kind step)
  | .base (.landing kind) => some (.landing kind)
  | .base (.railHead _) | .base (.rail _ _) | .base (.railStop _) => none
  | .bridge role => some (.bridge role)

/-- Decode one physical platform tile without choosing a default role. -/
def decodeReturnPlatformTile
    (tile : TileType 3 (GluePort ReturnPlatformGlue)) :
    Option ReturnPlatformRole :=
  match returnPlatformRoleOfReceiptOrigin
      =<< decodeReceiptBridgeOrigin (projectReceiptBridgeTile tile) with
  | some role => some role
  | none =>
      (decodeUnderpassRailTile (projectUnderpassRailTile tile)).map
        ReturnPlatformRole.rail

/-- Decoding the physical tile of every platform role recovers that role. -/
theorem decodeReturnPlatformTile_roleTile (role : ReturnPlatformRole) :
    decodeReturnPlatformTile (returnPlatformTile role) = some role := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try cases_type ReceiptBridgeRole
  all_goals try cases_type UnderpassRailRole
  all_goals try cases_type FinalRailDipStage
  all_goals try by_cases (‹Fin 17›).1 = 16
  all_goals try by_cases (‹Fin 20›) = finalReceiptTurnPhase
  all_goals try by_cases (‹Fin 20›) = finalTypedRailStopPhase
  all_goals
    simp_all [decodeReturnPlatformTile, returnPlatformTile,
      projectReceiptBridgeTile, projectReceiptBridgePort,
      projectUnderpassRailTile, projectUnderpassRailPort,
      liftReceiptBridgeTile, liftReceiptBridgePort,
      liftUnderpassRailTile, liftUnderpassRailPort,
      decodeReceiptBridgeOrigin,
      decodeUnderpassRailTile, receiptBridgeTile, patchedReturnTile,
      liftReturnTile, liftReturnPort, freshReceiptBridgeTile,
      returnPlatformTwoPorts, receiptBridgeTwoPorts,
      receiptBridgeThreePorts, underpassRailTile,
      underpassRailTwoPorts, underpassRailThreePorts,
      underpassRailFlatOutput, underpassRailDipInputDirection,
      underpassRailDipOutputDirection, underpassRailDipOutput,
      projectReturnTile, projectReturnPort, decodeReturnTile,
      returnTile, receiptInInput, returnClimbInput,
      returnClimbOutput, returnEastInput, returnEastOutput,
      returnTwoPorts, returnThreePorts, finalEast, finalWest,
      finalInward, finalOutward, finalUp, finalDown]
  all_goals rfl

/-- Distinct platform roles define distinct physical face functions. -/
theorem returnPlatformTile_injective : Function.Injective returnPlatformTile := by
  intro left right equality
  have decoded := congrArg decodeReturnPlatformTile equality
  rw [decodeReturnPlatformTile_roleTile,
    decodeReturnPlatformTile_roleTile] at decoded
  exact Option.some.inj decoded

/-- Finite physical tile inventory of the repaired return platform. -/
def returnPlatformTileSet :
    Finset (TileType 3 (GluePort ReturnPlatformGlue)) :=
  Finset.univ.image returnPlatformTile

/-- Physical platform membership is exactly existence of a fresh role origin. -/
theorem mem_returnPlatformTileSet_iff
    (candidate : TileType 3 (GluePort ReturnPlatformGlue)) :
    candidate ∈ returnPlatformTileSet ↔
      ∃ role, returnPlatformTile role = candidate := by
  simp [returnPlatformTileSet]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
