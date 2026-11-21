/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnPlatformInventory

/-!
# Exact input-port inversion for the repaired return platform

The composed inventory has three disjoint glue families: retained typed-return
seams, private receipt-bridge seams, and fresh underpass-rail seams.  This module
inverts precisely the direction-sensitive input keys retained by the fresh
platform carrier.  Obsolete straight-rail keys and open output boundaries map
to `none`.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Complete partial inverse -/

/-- Invert a retained old return input key into the fresh platform carrier. -/
def returnPlatformRoleOfReturnInput (direction : Geometry.Direction 3) :
    ReturnGlue → Option ReturnPlatformRole
  | .receiptEntry kind =>
      if direction = finalOutward then some (.receiptStart kind) else none
  | .receiptWest kind =>
      if direction = finalEast then some (.receiptWest kind) else none
  | .receiptIn kind step =>
      if direction = finalOutward then some (.receiptIn kind step) else none
  | .receiptEast kind phase =>
      if direction = finalWest then some (.receiptEast kind phase) else none
  | .receiptTurn kind =>
      if direction = finalUp then some (.receiptTurn kind) else none
  | .receiptExit kind step =>
      if direction = finalInward then some (.receiptExit kind step) else none
  | .railLaunch _ | .railStep _ _ | .railStop _ => none
  | .returnWest kind step =>
      if direction = finalEast then some (.returnWest kind step) else none
  | .returnClimb kind step =>
      if direction = finalInward then some (.returnClimb kind step) else none
  | .returnEast kind step =>
      if direction = finalWest then some (.returnEast kind step) else none
  | .returnLanding kind =>
      if direction = finalUp then some (.landing kind) else none
  | .nextHub _ => none

/-- Invert one private receipt-bridge input key. -/
def returnPlatformRoleOfBridgeInput (direction : Geometry.Direction 3) :
    ReceiptBridgeGlue → Option ReturnPlatformRole
  | .sourceUp kind =>
      if direction = finalDown then some (.bridge (.up kind)) else none
  | .upperEastFirst kind =>
      if direction = finalWest then some (.bridge (.eastFirst kind)) else none
  | .upperEastSecond kind =>
      if direction = finalWest then some (.bridge (.eastSecond kind)) else none
  | .upperDown kind =>
      if direction = finalUp then some (.bridge (.downTurn kind)) else none

/-- Direction-sensitive inverse of every input key in the composed carrier. -/
def returnPlatformRoleOfInput (direction : Geometry.Direction 3) :
    ReturnPlatformGlue → Option ReturnPlatformRole
  | .inl (.inl glue) => returnPlatformRoleOfReturnInput direction glue
  | .inl (.inr glue) => returnPlatformRoleOfBridgeInput direction glue
  | .inr glue =>
      (underpassRailRoleOfInput direction glue).map ReturnPlatformRole.rail

/-! ## 2. Canonical input keys -/

/-- Canonical direction of the typed input face of a platform role. -/
def returnPlatformInputDirection : ReturnPlatformRole → Geometry.Direction 3
  | .receiptStart kind => returnInputDirection (.receiptStart kind)
  | .receiptWest kind => returnInputDirection (.receiptWest kind)
  | .receiptIn kind step => returnInputDirection (.receiptIn kind step)
  | .receiptEast kind phase => returnInputDirection (.receiptEast kind phase)
  | .receiptTurn kind => returnInputDirection (.receiptTurn kind)
  | .receiptExit kind step => returnInputDirection (.receiptExit kind step)
  | .returnWest kind step => returnInputDirection (.returnWest kind step)
  | .returnClimb kind step => returnInputDirection (.returnClimb kind step)
  | .returnEast kind step => returnInputDirection (.returnEast kind step)
  | .landing kind => returnInputDirection (.landing kind)
  | .bridge role => freshReceiptBridgeInputDirection role
  | .rail role => underpassRailInputDirection role

/-- Canonical typed input glue of a platform role. -/
def returnPlatformInputGlue : ReturnPlatformRole → ReturnPlatformGlue
  | .receiptStart kind => .inl (.inl (returnInputGlue (.receiptStart kind)))
  | .receiptWest kind => .inl (.inl (returnInputGlue (.receiptWest kind)))
  | .receiptIn kind step =>
      .inl (.inl (returnInputGlue (.receiptIn kind step)))
  | .receiptEast kind phase =>
      .inl (.inl (returnInputGlue (.receiptEast kind phase)))
  | .receiptTurn kind => .inl (.inl (returnInputGlue (.receiptTurn kind)))
  | .receiptExit kind step =>
      .inl (.inl (returnInputGlue (.receiptExit kind step)))
  | .returnWest kind step =>
      .inl (.inl (returnInputGlue (.returnWest kind step)))
  | .returnClimb kind step =>
      .inl (.inl (returnInputGlue (.returnClimb kind step)))
  | .returnEast kind step =>
      .inl (.inl (returnInputGlue (.returnEast kind step)))
  | .landing kind => .inl (.inl (returnInputGlue (.landing kind)))
  | .bridge role => .inl (.inr (freshReceiptBridgeInputGlue role))
  | .rail role => .inr (underpassRailInputGlue role)

/-- Every platform role exposes its canonical input key. -/
theorem returnPlatformTile_input (role : ReturnPlatformRole) :
    returnPlatformTile role (returnPlatformInputDirection role) =
      some (returnPlatformInputGlue role) := by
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
  all_goals
    simp_all [returnPlatformTile, returnPlatformInputDirection,
      returnPlatformInputGlue, liftReceiptBridgeTile, liftReceiptBridgePort,
      liftUnderpassRailTile, liftUnderpassRailPort, receiptBridgeTile,
      patchedReturnTile, freshReceiptBridgeTile, liftReturnTile, liftReturnPort,
      returnPlatformTwoPorts, receiptBridgeTwoPorts,
      receiptBridgeThreePorts, returnInputDirection,
      returnInputGlue, receiptInInput, returnClimbInput, returnEastInput,
      returnTile, returnTwoPorts, returnThreePorts, underpassRailTile,
      underpassRailInputDirection, underpassRailInputGlue,
      underpassRailTwoPorts, underpassRailThreePorts,
      underpassRailDipInputDirection, freshReceiptBridgeInputDirection,
      freshReceiptBridgeInputGlue, finalEast, finalWest,
      finalInward, finalOutward, finalUp, finalDown]

/-- Looking up a role's canonical input key recovers exactly that role. -/
theorem returnPlatformRoleOfInput_self (role : ReturnPlatformRole) :
    returnPlatformRoleOfInput (returnPlatformInputDirection role)
      (returnPlatformInputGlue role) = some role := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try cases_type ReceiptBridgeRole
  all_goals
    simp [returnPlatformRoleOfInput, returnPlatformRoleOfReturnInput,
      returnPlatformRoleOfBridgeInput, returnPlatformInputDirection,
      returnPlatformInputGlue, returnInputDirection, returnInputGlue,
      receiptInInput, returnClimbInput, returnEastInput,
      freshReceiptBridgeInputDirection, freshReceiptBridgeInputGlue,
      underpassRailRoleOfInput_self]

/-! ## 3. Soundness over the complete finite inventory -/

private theorem returnPlatformRoleOfReturnInput_of_returnFace
    {role : ReturnRole} {direction : Geometry.Direction 3} {glue : ReturnGlue}
    (face : returnTile role direction = some glue) :
    returnPlatformRoleOfReturnInput direction glue =
        returnPlatformRoleOfReceiptOrigin (.base role) ∨
      returnPlatformRoleOfReturnInput direction glue = none := by
  cases role
  all_goals try cases_type ReceiptInStep
  all_goals try cases_type ReceiptExitStep
  all_goals try cases_type ReturnWestStep
  all_goals try cases_type ReturnClimbStep
  all_goals try cases_type ReturnEastStep
  all_goals try by_cases (‹Fin 20›) = finalReceiptTurnPhase
  all_goals try by_cases (‹Fin 20›) = finalTypedRailStopPhase
  all_goals simp only [returnTile] at face
  all_goals try split_ifs at face
  all_goals simp only [returnTwoPorts, returnThreePorts] at face
  all_goals split_ifs at face
  all_goals have glue_eq := Option.some.inj face
  all_goals subst glue
  all_goals
    simp_all [returnPlatformRoleOfReturnInput,
      returnPlatformRoleOfReceiptOrigin, receiptInInput, receiptInOutput,
      returnClimbInput, returnClimbOutput, returnEastInput,
      returnEastOutput, finalEast, finalWest, finalInward,
      finalOutward, finalUp, finalDown]

private theorem returnPlatformRoleOfInput_of_liftReturnFace
    {role : ReturnRole} {direction : Geometry.Direction 3}
    {glue : ReceiptBridgeLabel}
    (face : liftReturnTile role direction = some glue) :
    returnPlatformRoleOfInput direction (.inl glue) =
        returnPlatformRoleOfReceiptOrigin (.base role) ∨
      returnPlatformRoleOfInput direction (.inl glue) = none := by
  unfold liftReturnTile at face
  cases oldFace : returnTile role direction with
  | none => simp [oldFace, liftReturnPort] at face
  | some oldGlue =>
      simp [oldFace, liftReturnPort] at face
      subst glue
      simpa [returnPlatformRoleOfInput] using
        returnPlatformRoleOfReturnInput_of_returnFace oldFace

private theorem returnPlatformRoleOfInput_of_receiptBridgeFace
    {origin : ReceiptBridgeOrigin} {direction : Geometry.Direction 3}
    {glue : ReceiptBridgeLabel}
    (face : receiptBridgeTile origin direction = some glue) :
    returnPlatformRoleOfInput direction (.inl glue) =
        returnPlatformRoleOfReceiptOrigin origin ∨
      returnPlatformRoleOfInput direction (.inl glue) = none := by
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
         exact returnPlatformRoleOfInput_of_liftReturnFace face)
      simp only [receiptBridgeTile, patchedReturnTile,
        receiptBridgeTwoPorts] at face
      split_ifs at face
      all_goals have glue_eq := Option.some.inj face
      all_goals subst glue
      all_goals
        simp_all [returnPlatformRoleOfInput,
          returnPlatformRoleOfReturnInput,
          returnPlatformRoleOfBridgeInput,
          returnPlatformRoleOfReceiptOrigin, finalOutward,
          finalUp, finalDown]
  | bridge role =>
      cases role
      all_goals
        simp only [receiptBridgeTile, freshReceiptBridgeTile,
          receiptBridgeTwoPorts, receiptBridgeThreePorts] at face
      all_goals split_ifs at face
      all_goals have glue_eq := Option.some.inj face
      all_goals subst glue
      all_goals
        simp_all [returnPlatformRoleOfInput,
          returnPlatformRoleOfReturnInput,
          returnPlatformRoleOfBridgeInput,
          returnPlatformRoleOfReceiptOrigin, finalEast, finalWest,
          finalUp, finalDown]

private theorem returnPlatformRoleOfInput_of_liftReceiptBridgeFace
    {origin : ReceiptBridgeOrigin} {role : ReturnPlatformRole}
    {direction : Geometry.Direction 3} {glue : ReturnPlatformGlue}
    (mapped : returnPlatformRoleOfReceiptOrigin origin = some role)
    (face : liftReceiptBridgeTile origin direction = some glue) :
    returnPlatformRoleOfInput direction glue = some role ∨
      returnPlatformRoleOfInput direction glue = none := by
  unfold liftReceiptBridgeTile at face
  cases hface : receiptBridgeTile origin direction with
  | none => simp [hface, liftReceiptBridgePort] at face
  | some receiptGlue =>
      simp [hface, liftReceiptBridgePort] at face
      subst glue
      rcases returnPlatformRoleOfInput_of_receiptBridgeFace hface with named | none
      · rw [mapped] at named
        exact Or.inl named
      · exact Or.inr none

private theorem returnPlatformRoleOfInput_of_liftUnderpassRailFace
    {railRole : UnderpassRailRole} {direction : Geometry.Direction 3}
    {glue : ReturnPlatformGlue}
    (face : liftUnderpassRailTile railRole direction = some glue) :
    returnPlatformRoleOfInput direction glue = some (.rail railRole) ∨
      returnPlatformRoleOfInput direction glue = none := by
  unfold liftUnderpassRailTile at face
  cases hface : underpassRailTile railRole direction with
  | none => simp [hface, liftUnderpassRailPort] at face
  | some railGlue =>
      simp [hface, liftUnderpassRailPort] at face
      subst glue
      rcases underpassRailRoleOfInput_of_face hface with named | none
      · rw [returnPlatformRoleOfInput, named]
        exact Or.inl rfl
      · rw [returnPlatformRoleOfInput, none]
        exact Or.inr rfl

/-- At any nonblank platform face, input lookup either names that physical
role or deliberately declines because the face is an output boundary. -/
theorem returnPlatformRoleOfInput_of_face
    {role : ReturnPlatformRole} {direction : Geometry.Direction 3}
    {glue : ReturnPlatformGlue}
    (face : returnPlatformTile role direction = some glue) :
    returnPlatformRoleOfInput direction glue = some role ∨
      returnPlatformRoleOfInput direction glue = none := by
  cases role with
  | receiptStart kind =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.receiptStart kind)) rfl face
  | receiptWest kind =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.receiptWest kind)) rfl face
  | receiptTurn kind =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.receiptTurn kind)) rfl face
  | landing kind =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.landing kind)) rfl face
  | receiptIn kind step =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.receiptIn kind step)) rfl face
  | receiptEast kind phase =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.receiptEast kind phase)) rfl face
  | receiptExit kind step =>
      cases step with
      | first =>
          exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
            (origin := .base (.receiptExit kind .first)) rfl face
      | second =>
          simp only [returnPlatformTile, returnPlatformTwoPorts] at face
          split_ifs at face
          all_goals subst direction
          all_goals have glue_eq := Option.some.inj face
          all_goals subst glue
          all_goals simp [returnPlatformRoleOfInput,
            returnPlatformRoleOfReturnInput,
            underpassRailRoleOfInput, finalUp, finalDown]
  | returnWest kind step =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.returnWest kind step)) rfl face
  | returnClimb kind step =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.returnClimb kind step)) rfl face
  | returnEast kind step =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .base (.returnEast kind step)) rfl face
  | bridge bridgeRole =>
      exact returnPlatformRoleOfInput_of_liftReceiptBridgeFace
        (origin := .bridge bridgeRole) rfl face
  | rail railRole =>
      cases railRole with
      | stop kind =>
          simp only [returnPlatformTile, returnPlatformTwoPorts] at face
          split_ifs at face
          all_goals subst direction
          all_goals have glue_eq := Option.some.inj face
          all_goals subst glue
          all_goals simp [returnPlatformRoleOfInput,
            returnPlatformRoleOfReturnInput,
            underpassRailRoleOfInput, finalEast, finalWest]
      | head kind | first kind | rejoin kind =>
          exact returnPlatformRoleOfInput_of_liftUnderpassRailFace face
      | flat kind stage | dip kind stage =>
          exact returnPlatformRoleOfInput_of_liftUnderpassRailFace face

/-- A successful input lookup names the unique platform role carrying that key. -/
theorem returnPlatformRoleOfInput_sound
    {direction : Geometry.Direction 3} {glue : ReturnPlatformGlue}
    {role expected : ReturnPlatformRole}
    (lookup : returnPlatformRoleOfInput direction glue = some expected)
    (face : returnPlatformTile role direction = some glue) :
    role = expected := by
  rcases returnPlatformRoleOfInput_of_face face with named | declined
  · rw [named] at lookup
    exact Option.some.inj lookup
  · rw [declined] at lookup
    exact absurd lookup nofun

/-- Every successfully inverted platform input key has an exact singleton
physical-role fiber over the complete fresh inventory. -/
theorem returnPlatform_input_fiber_iff
    {direction : Geometry.Direction 3} {glue : ReturnPlatformGlue}
    {expected role : ReturnPlatformRole}
    (lookup : returnPlatformRoleOfInput direction glue = some expected) :
    returnPlatformTile role direction = some glue ↔ role = expected := by
  constructor
  · exact returnPlatformRoleOfInput_sound lookup
  · intro role_eq
    subst role
    cases glue with
    | inl receiptGlue =>
        cases receiptGlue with
        | inl oldGlue =>
            cases oldGlue
            all_goals try cases_type ReceiptInStep
            all_goals try cases_type ReceiptExitStep
            all_goals try cases_type ReturnWestStep
            all_goals try cases_type ReturnClimbStep
            all_goals try cases_type ReturnEastStep
            all_goals try by_cases (‹Fin 20›) = finalReceiptTurnPhase
            all_goals
              simp only [returnPlatformRoleOfInput,
                returnPlatformRoleOfReturnInput] at lookup
            all_goals try split_ifs at lookup
            all_goals try cases lookup
            all_goals simp_all
            all_goals
              simp_all [returnPlatformTile, liftReceiptBridgeTile,
                liftReceiptBridgePort, receiptBridgeTile, patchedReturnTile,
                liftReturnTile, liftReturnPort, returnPlatformTwoPorts,
                receiptBridgeTwoPorts,
                returnTile, receiptInInput, returnClimbInput,
                returnEastInput, returnTwoPorts, returnThreePorts,
                finalEast, finalWest,
                finalInward, finalOutward, finalUp]
        | inr bridgeGlue =>
            cases bridgeGlue
            all_goals
              simp only [returnPlatformRoleOfInput,
                returnPlatformRoleOfBridgeInput] at lookup
            all_goals try split_ifs at lookup
            all_goals try cases lookup
            all_goals simp_all
            all_goals
              simp [returnPlatformTile, liftReceiptBridgeTile,
                liftReceiptBridgePort, receiptBridgeTile,
                freshReceiptBridgeTile, receiptBridgeTwoPorts,
                receiptBridgeThreePorts, finalWest,
                finalUp, finalDown]
    | inr railGlue =>
        cases railGlue
        all_goals try cases_type FinalRailDipStage
        all_goals simp only [returnPlatformRoleOfInput,
          underpassRailRoleOfInput] at lookup
        all_goals try split_ifs at lookup
        all_goals try cases lookup
        all_goals try
          (by_cases last : (‹Fin 17›).1 = 16 <;>
            simp_all [returnPlatformTile, liftUnderpassRailTile,
              liftUnderpassRailPort, underpassRailTile,
              underpassRailTwoPorts, finalEast])
        all_goals
          simp_all [returnPlatformTile, liftUnderpassRailTile,
            liftUnderpassRailPort, returnPlatformTwoPorts,
            underpassRailTile, underpassRailTwoPorts,
            underpassRailThreePorts, underpassRailDipInputDirection,
            finalEast, finalUp, finalDown]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
