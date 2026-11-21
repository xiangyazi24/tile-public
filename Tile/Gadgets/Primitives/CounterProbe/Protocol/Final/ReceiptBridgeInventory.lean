/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptDetour
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnInventory

/-!
# Patched inventory for the tail-safe receipt bridge

The geometric bridge replaces the direct eastward continuation of the last
inward receipt tile by `up, east, east, down`.  Merely adding four new tiles is
not sufficient: the old last inward tile would still expose the obsolete east
face.  This module therefore presents an explicit physical-origin table in
which that one role is patched and every other return role is relabeled
unchanged into a sum carrier.

This is still a local inventory layer.  The complete platform later combines
it with the underpass rail and writer inventories and must repeat the physical
fiber audit over that final carrier.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

/-! ## 1. Fresh bridge identities and origins -/

/-- Four private seam identities used only inside the receipt bridge. -/
inductive ReceiptBridgeGlue where
  | sourceUp : ReturnKind → ReceiptBridgeGlue
  | upperEastFirst : ReturnKind → ReceiptBridgeGlue
  | upperEastSecond : ReturnKind → ReceiptBridgeGlue
  | upperDown : ReturnKind → ReceiptBridgeGlue
  deriving DecidableEq, Fintype, Repr

/-- Four destination roles of the `up, east, east, down` bridge. -/
inductive ReceiptBridgeRole where
  | up : ReturnKind → ReceiptBridgeRole
  | eastFirst : ReturnKind → ReceiptBridgeRole
  | eastSecond : ReturnKind → ReceiptBridgeRole
  | downTurn : ReturnKind → ReceiptBridgeRole
  deriving DecidableEq, Fintype, Repr

/-- Glue carrier of the patched receipt inventory.  The left summand embeds
every existing typed return seam, while the right summand is bridge-private. -/
abbrev ReceiptBridgeLabel := ReturnGlue ⊕ ReceiptBridgeGlue

/-- Physical origins are either existing return roles or one of the four
fresh bridge roles. -/
inductive ReceiptBridgeOrigin where
  | base : ReturnRole → ReceiptBridgeOrigin
  | bridge : ReceiptBridgeRole → ReceiptBridgeOrigin
  deriving DecidableEq, Fintype, Repr

/-- Every glue in the patched carrier has unit strength. -/
def receiptBridgePhysics : GluePhysics ReceiptBridgeLabel where
  strength := fun _ => 1

/-- Return-kind projection from a private bridge seam. -/
def receiptBridgeGlueKind : ReceiptBridgeGlue → ReturnKind
  | .sourceUp kind | .upperEastFirst kind | .upperEastSecond kind
  | .upperDown kind => kind

/-- Return-kind projection from a fresh bridge role. -/
def receiptBridgeRoleKind : ReceiptBridgeRole → ReturnKind
  | .up kind | .eastFirst kind | .eastSecond kind | .downTurn kind => kind

/-- Return-kind projection from the combined physical origin. -/
def receiptBridgeOriginKind : ReceiptBridgeOrigin → ReturnKind
  | .base role => returnRoleKind role
  | .bridge role => receiptBridgeRoleKind role

/-- Return-kind projection from the combined glue carrier. -/
def receiptBridgeLabelKind : ReceiptBridgeLabel → ReturnKind
  | .inl oldGlue => returnGlueKind oldGlue
  | .inr bridgeGlue => receiptBridgeGlueKind bridgeGlue

/-! ## 2. Exact face table -/

/-- Embed one old return port into the left summand, preserving blankness. -/
def liftReturnPort : GluePort ReturnGlue → GluePort ReceiptBridgeLabel
  | none => none
  | some glue => some (.inl glue)

/-- Embed an unchanged old return tile facewise into the patched carrier. -/
def liftReturnTile (role : ReturnRole) :
    TileType 3 (GluePort ReceiptBridgeLabel) := fun direction =>
  liftReturnPort (returnTile role direction)

/-- A lifted old return tile cannot expose a bridge-private identity. -/
@[simp]
theorem liftReturnTile_ne_private (role : ReturnRole)
    (direction : Geometry.Direction 3) (glue : ReceiptBridgeGlue) :
    liftReturnTile role direction ≠ some (.inr glue) := by
  unfold liftReturnTile
  cases hface : returnTile role direction <;>
    simp [liftReturnPort]

/-- Relabeling an old return tile preserves the kind of every nonblank face. -/
theorem liftReturnTile_face_kind {role : ReturnRole}
    {direction : Geometry.Direction 3} {glue : ReceiptBridgeLabel}
    (face : liftReturnTile role direction = some glue) :
    receiptBridgeLabelKind glue = returnRoleKind role := by
  unfold liftReturnTile at face
  cases hface : returnTile role direction with
  | none => simp [hface, liftReturnPort] at face
  | some oldGlue =>
      simp [hface, liftReturnPort] at face
      subst glue
      exact returnTile_face_kind hface

/-- Two-port tile over the patched receipt carrier. -/
def receiptBridgeTwoPorts (firstDirection : Geometry.Direction 3)
    (firstGlue : ReceiptBridgeLabel)
    (secondDirection : Geometry.Direction 3)
    (secondGlue : ReceiptBridgeLabel) :
    TileType 3 (GluePort ReceiptBridgeLabel) := fun direction =>
  if direction = firstDirection then some firstGlue
  else if direction = secondDirection then some secondGlue
  else none

/-- Three-port tile over the patched receipt carrier. -/
def receiptBridgeThreePorts (firstDirection : Geometry.Direction 3)
    (firstGlue : ReceiptBridgeLabel)
    (secondDirection : Geometry.Direction 3)
    (secondGlue : ReceiptBridgeLabel)
    (thirdDirection : Geometry.Direction 3)
    (thirdGlue : ReceiptBridgeLabel) :
    TileType 3 (GluePort ReceiptBridgeLabel) := fun direction =>
  if direction = firstDirection then some firstGlue
  else if direction = secondDirection then some secondGlue
  else if direction = thirdDirection then some thirdGlue
  else none

/-- Existing return table with exactly the last inward receipt role patched:
it keeps its inward input but publishes the first bridge seam upward. -/
def patchedReturnTile : ReturnRole → TileType 3 (GluePort ReceiptBridgeLabel)
  | .receiptIn kind .s5 =>
      receiptBridgeTwoPorts finalOutward (.inl (.receiptIn kind .s5))
        finalUp (.inr (.sourceUp kind))
  | role => liftReturnTile role

/-- Exact face function of a fresh bridge role.  The last role publishes both
the next eastward phase and the selected downward turn. -/
def freshReceiptBridgeTile :
    ReceiptBridgeRole → TileType 3 (GluePort ReceiptBridgeLabel)
  | .up kind =>
      receiptBridgeTwoPorts finalDown (.inr (.sourceUp kind))
        finalEast (.inr (.upperEastFirst kind))
  | .eastFirst kind =>
      receiptBridgeTwoPorts finalWest (.inr (.upperEastFirst kind))
        finalEast (.inr (.upperEastSecond kind))
  | .eastSecond kind =>
      receiptBridgeTwoPorts finalWest (.inr (.upperEastSecond kind))
        finalDown (.inr (.upperDown kind))
  | .downTurn kind =>
      receiptBridgeThreePorts finalUp (.inr (.upperDown kind))
        finalEast (.inl (.receiptEast kind (finalReceiptTransitPhase 3)))
        finalDown (.inl (.receiptTurn kind))

/-- Physical tile of one patched receipt origin. -/
def receiptBridgeTile :
    ReceiptBridgeOrigin → TileType 3 (GluePort ReceiptBridgeLabel)
  | .base role => patchedReturnTile role
  | .bridge role => freshReceiptBridgeTile role

/-! ## 3. Kind and positive-contact ledgers -/

/-- Every nonblank face of the patched inventory carries its origin's return
kind, including both old and private bridge seams. -/
theorem receiptBridgeTile_face_kind {origin : ReceiptBridgeOrigin}
    {direction : Geometry.Direction 3} {glue : ReceiptBridgeLabel}
    (face : receiptBridgeTile origin direction = some glue) :
    receiptBridgeLabelKind glue =
      receiptBridgeOriginKind origin := by
  cases origin with
  | base role =>
      cases role
      all_goals try cases_type ReceiptInStep
      all_goals try cases_type ReceiptExitStep
      all_goals try cases_type ReturnWestStep
      all_goals try cases_type ReturnClimbStep
      all_goals try cases_type ReturnEastStep
      all_goals try
        (change liftReturnTile _ direction = some glue at face
         exact liftReturnTile_face_kind face)
      simp only [receiptBridgeTile, patchedReturnTile,
        receiptBridgeTwoPorts] at face
      split_ifs at face
      all_goals have glue_eq := Option.some.inj face
      all_goals subst glue
      all_goals rfl
  | bridge role =>
      cases role
      all_goals
        simp only [receiptBridgeTile, freshReceiptBridgeTile,
          receiptBridgeTwoPorts, receiptBridgeThreePorts] at face
      all_goals split_ifs at face
      all_goals have glue_eq := Option.some.inj face
      all_goals subst glue
      all_goals rfl

/-- One named nonblank occurrence in the patched inventory. -/
def ReceiptBridgeFaceUse (origin : ReceiptBridgeOrigin)
    (direction : Geometry.Direction 3) (glue : ReceiptBridgeLabel) : Prop :=
  receiptBridgeTile origin direction = some glue

/-- Complete matching-face ledger of the patched receipt inventory. -/
def DeclaredReceiptBridgePositiveBond (left right : ReceiptBridgeOrigin)
    (direction : Geometry.Direction 3) : Prop :=
  ∃ glue, ReceiptBridgeFaceUse left direction glue ∧
    ReceiptBridgeFaceUse right direction.opposite glue

/-- Concrete positive strength is exactly membership in the complete
matching-face ledger. -/
theorem receiptBridge_positive_bond_iff_declared
    (left right : ReceiptBridgeOrigin) (direction : Geometry.Direction 3) :
    0 < bondStrength receiptBridgePhysics.interactionLaw
        (receiptBridgeTile left) (receiptBridgeTile right) direction ↔
      DeclaredReceiptBridgePositiveBond left right direction := by
  change 0 < receiptBridgePhysics.bond (receiptBridgeTile left direction)
      (receiptBridgeTile right direction.opposite) ↔ _
  rw [GluePhysics.bond_pos_iff]
  simp [DeclaredReceiptBridgePositiveBond, ReceiptBridgeFaceUse,
    receiptBridgePhysics]

/-- A positive bond in the patched receipt inventory cannot change return
kind. -/
theorem receiptBridge_positive_bond_kind_eq
    {left right : ReceiptBridgeOrigin} {direction : Geometry.Direction 3}
    (positive : 0 < bondStrength receiptBridgePhysics.interactionLaw
      (receiptBridgeTile left) (receiptBridgeTile right) direction) :
    receiptBridgeOriginKind left = receiptBridgeOriginKind right := by
  rw [receiptBridge_positive_bond_iff_declared] at positive
  rcases positive with ⟨glue, leftFace, rightFace⟩
  rw [← receiptBridgeTile_face_kind leftFace,
    ← receiptBridgeTile_face_kind rightFace]

/-! ## 4. Exact bridge input fibers -/

/-- Canonical input direction of a fresh bridge role. -/
def freshReceiptBridgeInputDirection :
    ReceiptBridgeRole → Geometry.Direction 3
  | .up _ => finalDown
  | .eastFirst _ | .eastSecond _ => finalWest
  | .downTurn _ => finalUp

/-- Canonical private input glue of a fresh bridge role. -/
def freshReceiptBridgeInputGlue : ReceiptBridgeRole → ReceiptBridgeGlue
  | .up kind => .sourceUp kind
  | .eastFirst kind => .upperEastFirst kind
  | .eastSecond kind => .upperEastSecond kind
  | .downTurn kind => .upperDown kind

/-- Every fresh bridge role carries its identifying private seam. -/
theorem freshReceiptBridgeTile_input (role : ReceiptBridgeRole) :
    freshReceiptBridgeTile role (freshReceiptBridgeInputDirection role) =
      some (.inr (freshReceiptBridgeInputGlue role)) := by
  cases role <;>
    simp [freshReceiptBridgeTile, freshReceiptBridgeInputDirection,
      freshReceiptBridgeInputGlue, receiptBridgeTwoPorts,
      receiptBridgeThreePorts]

/-- Over the complete patched origin carrier, every private bridge input key
has exactly its intended fresh role as physical origin. -/
theorem freshReceiptBridge_input_fiber_iff
    (expected : ReceiptBridgeRole) (origin : ReceiptBridgeOrigin) :
    receiptBridgeTile origin (freshReceiptBridgeInputDirection expected) =
        some (.inr (freshReceiptBridgeInputGlue expected)) ↔
      origin = .bridge expected := by
  cases expected <;> cases origin with
  | base role =>
      cases role
      all_goals try cases_type ReceiptInStep
      all_goals try cases_type ReceiptExitStep
      all_goals try cases_type ReturnWestStep
      all_goals try cases_type ReturnClimbStep
      all_goals try cases_type ReturnEastStep
      all_goals
        simp [receiptBridgeTile, patchedReturnTile,
          receiptBridgeTwoPorts, freshReceiptBridgeInputDirection,
          freshReceiptBridgeInputGlue, liftReturnTile_ne_private,
          finalWest, finalUp, finalDown, finalOutward]
  | bridge role =>
      cases role <;>
        simp [receiptBridgeTile, freshReceiptBridgeTile,
          freshReceiptBridgeInputDirection, freshReceiptBridgeInputGlue,
          receiptBridgeTwoPorts, receiptBridgeThreePorts, finalEast,
          finalWest, finalUp, finalDown]

/-! ## 5. Physical decoding and inventory -/

/-- Forget bridge-private identities while projecting old return identities
back out of the left summand. -/
def projectReturnPort : GluePort ReceiptBridgeLabel → GluePort ReturnGlue
  | some (.inl glue) => some glue
  | _ => none

/-- Facewise projection of a patched-carrier tile to the old return carrier. -/
def projectReturnTile
    (tile : TileType 3 (GluePort ReceiptBridgeLabel)) :
    TileType 3 (GluePort ReturnGlue) := fun direction =>
  projectReturnPort (tile direction)

/-- Projection is a left inverse of unchanged return-tile relabeling. -/
theorem projectReturnTile_liftReturnTile (role : ReturnRole) :
    projectReturnTile (liftReturnTile role) = returnTile role := by
  funext direction
  unfold projectReturnTile liftReturnTile
  cases returnTile role direction <;> rfl

/-- The old decoder still recovers every base role after the single source
patch: it reads the source tile's unchanged inward input, not its new output. -/
theorem decodeReturnTile_project_patchedReturnTile (role : ReturnRole) :
    decodeReturnTile (projectReturnTile (patchedReturnTile role)) =
      some role := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try by_cases ‹Fin 20› = finalReceiptTurnPhase
  all_goals try by_cases ‹Fin 20› = finalTypedRailStopPhase
  all_goals
    simp_all [patchedReturnTile,
      projectReturnTile, projectReturnPort, liftReturnTile, liftReturnPort,
      receiptBridgeTwoPorts, decodeReturnTile, returnTile, receiptInInput,
      returnClimbInput, returnClimbOutput, returnEastInput,
      returnTwoPorts, returnThreePorts, finalEast,
      finalWest, finalInward, finalOutward, finalUp, finalDown]

/-- Decode one physical patched-receipt tile without a default origin. -/
def decodeReceiptBridgeOrigin
    (tile : TileType 3 (GluePort ReceiptBridgeLabel)) :
    Option ReceiptBridgeOrigin :=
  match decodeReturnTile (projectReturnTile tile) with
  | some role => some (.base role)
  | none =>
      match tile finalDown with
      | some (.inr (.sourceUp kind)) => some (.bridge (.up kind))
      | _ =>
          match tile finalWest with
          | some (.inr (.upperEastFirst kind)) =>
              some (.bridge (.eastFirst kind))
          | some (.inr (.upperEastSecond kind)) =>
              some (.bridge (.eastSecond kind))
          | _ =>
              match tile finalUp with
              | some (.inr (.upperDown kind)) =>
                  some (.bridge (.downTurn kind))
              | _ => none

/-- Decoding the physical tile of every patched origin recovers that origin. -/
theorem decodeReceiptBridgeOrigin_receiptBridgeTile
    (origin : ReceiptBridgeOrigin) :
    decodeReceiptBridgeOrigin (receiptBridgeTile origin) = some origin := by
  cases origin with
  | base role =>
      rw [decodeReceiptBridgeOrigin]
      simp [receiptBridgeTile, decodeReturnTile_project_patchedReturnTile]
  | bridge role =>
      cases role <;>
        simp [decodeReceiptBridgeOrigin, receiptBridgeTile,
          freshReceiptBridgeTile, projectReturnTile, projectReturnPort,
          receiptBridgeTwoPorts, receiptBridgeThreePorts, decodeReturnTile,
          finalEast, finalWest, finalUp, finalDown, finalInward,
          finalOutward]

/-- Distinct patched origins define distinct physical face functions. -/
theorem receiptBridgeTile_injective : Function.Injective receiptBridgeTile := by
  intro first second equality
  have decoded := congrArg decodeReceiptBridgeOrigin equality
  rw [decodeReceiptBridgeOrigin_receiptBridgeTile,
    decodeReceiptBridgeOrigin_receiptBridgeTile] at decoded
  exact Option.some.inj decoded

/-- Physical inventory of the patched receipt origins. -/
def receiptBridgeTileSet :
    Finset (TileType 3 (GluePort ReceiptBridgeLabel)) :=
  Finset.univ.image receiptBridgeTile

/-- Physical inventory membership is exactly existence of a patched origin. -/
theorem mem_receiptBridgeTileSet_iff
    (candidate : TileType 3 (GluePort ReceiptBridgeLabel)) :
    candidate ∈ receiptBridgeTileSet ↔
      ∃ origin, receiptBridgeTile origin = candidate := by
  simp [receiptBridgeTileSet]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
