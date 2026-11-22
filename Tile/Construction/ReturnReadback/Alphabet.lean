/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# Fixed finite alphabet for the winning-probe return and payload readback

Meunier et al., Section 4.2.3 sends a path from the winning center tile back
along the victorious probe, Section 4.2.4 uses the adjacent micro-layer to
cross the probe tip, and Section 4.2.5 begins reading the winning input
superside before tile selection.  The paper supplies no complete tile table for
this path.  The declarations below are therefore a certified finite
reimplementation boundary, not a transcription of an omitted table.

Only construction constants occur here.  In particular, no constructor carries
a target system, program, tile number, coordinate, list length, or natural
position.  Those unbounded data belong to a later coordinate atlas; the final
universal inventory can include this whole alphabet once and reuse it for all
compiled targets.
-/

namespace Tile.Construction.ReturnReadback

/-- Fixed physical roles used after one probe wins the shared center and before
the downstream tile selector starts.

`payloadBlock` and `payloadGuard` are pre-existing occupancy controls.  Their
faces toward the dynamic reader are required to be blank by the later physics
ledger: they select a route by occupying one possible destination, never by
forming a positive blocker bond. -/
inductive RRRole where
  /-- First cell lifted from the center into the overpass micro-layer. -/
  | overLift
  /-- Cell that advances toward the winning probe while still off-plane. -/
  | overCross
  /-- Transverse overpass cell immediately before landing. -/
  | overSide
  /-- First cell of the return lane after the overpass lands. -/
  | returnHead
  /-- Repeated cell of the straight serial return lane. -/
  | returnHub
  /-- Occupancy guard that blocks an ordinary premature turn. -/
  | returnGuard
  /-- Occupancy stop that blocks straight growth at the winning base. -/
  | returnStop
  /-- Static occupancy blocker for one of the two payload-reading doors. -/
  | payloadBlock (bit : Bool)
  /-- Static occupancy guard that blocks the end-of-payload door at a data bit. -/
  | payloadGuard
  /-- Dynamic hub from which one payload bit or the sentinel is read. -/
  | payloadHub
  /-- Dynamic branch selected by the unique vacant door for `bit`. -/
  | payloadRead (bit : Bool)
  /-- Dynamic branch cell returning a selected bit to the serial lane. -/
  | payloadRejoin (bit : Bool)
  /-- Permanent copied payload cell recording the selected bit. -/
  | payloadCopy (bit : Bool)
  /-- Sentinel branch taken when both bit doors are occupied. -/
  | payloadEnd
  /-- Last bridge cell exposing the downstream selector seam. -/
  | selectorReady
  deriving DecidableEq, Fintype, Repr

/-- Fixed glue names used by the return/readback roles.

The glue family is finite and target-independent.  Side orientation is kept by
the enclosing final role/glue sum rather than encoded by a coordinate or a
program-dependent name. -/
inductive RRGlue where
  /-- Center winner to first lifted overpass cell. -/
  | centerLift
  /-- First to second overpass cell. -/
  | liftCross
  /-- Second to third overpass cell. -/
  | crossSide
  /-- Last overpass cell back to the return plane. -/
  | sideLand
  /-- Repeated seam along the straight return lane. -/
  | returnWire
  /-- Seam turning the base return lane toward the payload tape. -/
  | toPayload
  /-- Bit-selecting seam from a payload hub to the vacant door. -/
  | readBit (bit : Bool)
  /-- Seam from a selected bit door to its rejoin cell. -/
  | rejoinBit (bit : Bool)
  /-- Seam from a rejoin cell to the permanent copy cell. -/
  | copyBit (bit : Bool)
  /-- Sentinel seam used after the final payload hub. -/
  | endPayload
  /-- Seam from the payload sentinel to the ready cell. -/
  | readySelector
  /-- Outward seam handed to the downstream selector. -/
  | selectorSeam
  /-- Internal support seam for a return-lane occupancy guard. -/
  | guardSupport
  /-- Internal support seam for the base return stop. -/
  | stopSupport
  /-- Internal support seam for a payload bit blocker.  The bit index is
  essential: the two blockers put their support faces on opposite micro-layer
  directions, so a shared label would let the two blocker tile types bond to
  one another across a vertical contact. -/
  | payloadBlockSupport (bit : Bool)
  /-- Internal support seam for an ordinary payload end guard. -/
  | payloadGuardSupport
  deriving DecidableEq, Fintype, Repr

/-- The reader door that remains available when the encoded payload bit is
`bit`.  The two values use opposite micro-layer faces. -/
def readDirection : Bool → Geometry.Direction 3
  | false => Tile.Construction.Orientation.Side4.layerUp
  | true => Tile.Construction.Orientation.Side4.layerDown

/-- The occupied bit door opposite the selected reader direction. -/
def blockedDirection (bit : Bool) : Geometry.Direction 3 :=
  (readDirection bit).opposite

@[simp]
theorem readDirection_not (bit : Bool) :
    readDirection (!bit) = blockedDirection bit := by
  cases bit <;> rfl

@[simp]
theorem blockedDirection_not (bit : Bool) :
    blockedDirection (!bit) = readDirection bit := by
  cases bit <;> rfl

/-- The two possible reader doors are distinct. -/
theorem readDirection_injective : Function.Injective readDirection := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact ((by decide : Tile.Construction.Orientation.Side4.layerUp ≠
                  Tile.Construction.Orientation.Side4.layerDown) h).elim
  · exact ((by decide : Tile.Construction.Orientation.Side4.layerDown ≠
                  Tile.Construction.Orientation.Side4.layerUp) h).elim
  · rfl

/-- Neither bit can select the same door that its occupancy blocker fills. -/
theorem readDirection_ne_blockedDirection (bit : Bool) :
    readDirection bit ≠ blockedDirection bit := by
  cases bit <;> decide

end Tile.Construction.ReturnReadback
