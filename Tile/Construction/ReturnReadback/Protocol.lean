/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.ReturnReadback.Alphabet
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Intended return/readback bond protocol

This module is the independent logical ledger for the bridge from a winning
center claim to the selector entrance.  It deliberately does not define glue
physics.  A later final-inventory module must define actual fixed-orientation
tile faces and prove that positive physical bonding is equivalent to
`AllowedBond`; defining the ledger from physical bonding would make that audit
tautological.

Several roles intentionally have more than one potential output.  An ordinary
return hub can continue straight or turn, and a payload hub exposes two bit
doors plus an end marker door.  The construction selects one by pre-existing
occupancy.  Nevertheless, for a fixed source role and fixed face, this ledger
has exactly one receiver role.  That face-level uniqueness is the combinatorial
fact used by later semantic candidate proofs.
-/

namespace Tile.Construction.ReturnReadback

/-- Boundary-complete role fragment for the protocol ledger.  The center claim
and selector entrance belong to neighboring construction layers; all internal
roles belong to `RRRole`. -/
inductive Endpoint where
  | centerClaim (side : Tile.Construction.Orientation.Side4)
  | rr (side : Tile.Construction.Orientation.Side4) (role : RRRole)
  | selectorEntrance (side : Tile.Construction.Orientation.Side4)
  deriving DecidableEq, Fintype, Repr

/-- One intended directed positive bond, oriented from an already present
predecessor toward the next potential path cell.

The repeated `returnHub` and `payloadHub` roles carry no position index.  Their
unbounded repetition is atlas data, not physical tile data. -/
inductive ForwardBond : Endpoint → Endpoint → Geometry.Direction 3 → Prop where
  | center_over (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.centerClaim side) (.rr side .overLift)
          Tile.Construction.Orientation.Side4.layerUp
  | over_lift_cross (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .overLift) (.rr side .overCross) side.towardBase
  | over_cross_side (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .overCross) (.rr side .overSide)
        side.counterclockwise
  | over_side_land (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .overSide) (.rr side .returnHead)
          Tile.Construction.Orientation.Side4.layerDown
  | return_head_straight (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .returnHead) (.rr side .returnHub) side.towardBase
  | return_hub_straight (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .returnHub) (.rr side .returnHub) side.towardBase
  | return_head_turn (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .returnHead) (.rr side .payloadHub) side.clockwise
  | return_hub_turn (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .returnHub) (.rr side .payloadHub) side.clockwise
  | payload_read (side : Tile.Construction.Orientation.Side4) (bit : Bool) :
      ForwardBond (.rr side .payloadHub) (.rr side (.payloadRead bit))
        (readDirection bit)
  | payload_end (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .payloadHub) (.rr side .payloadEnd) side.towardBase
  | read_rejoin (side : Tile.Construction.Orientation.Side4) (bit : Bool) :
      ForwardBond (.rr side (.payloadRead bit))
        (.rr side (.payloadRejoin bit)) side.clockwise
  | rejoin_copy (side : Tile.Construction.Orientation.Side4) (bit : Bool) :
      ForwardBond (.rr side (.payloadRejoin bit))
        (.rr side (.payloadCopy bit)) (blockedDirection bit)
  | copy_next (side : Tile.Construction.Orientation.Side4) (bit : Bool) :
      ForwardBond (.rr side (.payloadCopy bit)) (.rr side .payloadHub)
        side.clockwise
  | end_ready (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .payloadEnd) (.rr side .selectorReady)
        side.clockwise
  | ready_selector (side : Tile.Construction.Orientation.Side4) :
      ForwardBond (.rr side .selectorReady) (.selectorEntrance side)
        side.towardBase

/-- Symmetric physical closure of the directed construction ledger. -/
def AllowedBond (left right : Endpoint) (direction : Geometry.Direction 3) :
    Prop :=
  ForwardBond left right direction ∨
    ForwardBond right left direction.opposite

/-- Reversing the two endpoints and the face preserves allowed bonding. -/
theorem allowedBond_reverse_iff (left right : Endpoint)
    (direction : Geometry.Direction 3) :
    AllowedBond right left direction.opposite ↔
      AllowedBond left right direction := by
  constructor <;> rintro (h | h)
  · exact Or.inr h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- A directed protocol edge never changes side orientation. -/
theorem ForwardBond.same_side {left right : Endpoint}
    {direction : Geometry.Direction 3} (h : ForwardBond left right direction) :
    ∃ side,
      (left = .centerClaim side ∨ ∃ role, left = .rr side role) ∧
      (right = .selectorEntrance side ∨ ∃ role, right = .rr side role) := by
  cases h <;> first
    | exact ⟨_, Or.inl rfl, Or.inr ⟨_, rfl⟩⟩
    | exact ⟨_, Or.inr ⟨_, rfl⟩, Or.inl rfl⟩
    | exact ⟨_, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩

private theorem clockwise_ne_towardCenter_opposite (side : Tile.Construction.Orientation.Side4) :
    side.clockwise ≠ side.towardCenter.opposite := by
  cases side <;> decide

private theorem layerDown_ne_layerUp : Tile.Construction.Orientation.Side4.layerDown ≠
    Tile.Construction.Orientation.Side4.layerUp := by
  decide

private theorem towardCenterOpposite_ne_readFalse (side : Tile.Construction.Orientation.Side4) :
    side.towardCenter.opposite ≠ readDirection false := by
  cases side <;> decide

private theorem towardCenterOpposite_ne_readTrue (side : Tile.Construction.Orientation.Side4) :
    side.towardCenter.opposite ≠ readDirection true := by
  cases side <;> decide

/-- Compute the unique intended receiver at a source role and oriented face,
or return `none` when that face is not a directed protocol output.  This table
is an executable view of the independent `ForwardBond` ledger, not a physical
glue table. -/
def receiverAt (source : Endpoint) (direction : Geometry.Direction 3) :
    Option Endpoint :=
  match source with
  | .centerClaim side =>
      if direction = Tile.Construction.Orientation.Side4.layerUp then
          some (.rr side .overLift) else none
  | .selectorEntrance _ => none
  | .rr side role =>
      match role with
      | .overLift =>
          if direction = side.towardBase then some (.rr side .overCross) else none
      | .overCross =>
          if direction = side.counterclockwise then some (.rr side .overSide) else none
      | .overSide =>
          if direction = Tile.Construction.Orientation.Side4.layerDown then
              some (.rr side .returnHead) else none
      | .returnHead =>
          if direction = side.towardBase then some (.rr side .returnHub)
          else if direction = side.clockwise then some (.rr side .payloadHub)
          else none
      | .returnHub =>
          if direction = side.towardBase then some (.rr side .returnHub)
          else if direction = side.clockwise then some (.rr side .payloadHub)
          else none
      | .payloadHub =>
          if direction = readDirection false then
            some (.rr side (.payloadRead false))
          else if direction = readDirection true then
            some (.rr side (.payloadRead true))
          else if direction = side.towardBase then some (.rr side .payloadEnd)
          else none
      | .payloadRead bit =>
          if direction = side.clockwise then some (.rr side (.payloadRejoin bit))
          else none
      | .payloadRejoin bit =>
          if direction = blockedDirection bit then some (.rr side (.payloadCopy bit))
          else none
      | .payloadCopy _bit =>
          if direction = side.clockwise then some (.rr side .payloadHub) else none
      | .payloadEnd =>
          if direction = side.clockwise then some (.rr side .selectorReady) else none
      | .selectorReady =>
          if direction = side.towardBase then some (.selectorEntrance side) else none
      | .returnGuard | .returnStop | .payloadBlock _ | .payloadGuard => none

/-- Every directed ledger edge is recognized by the executable receiver table. -/
theorem ForwardBond.receiverAt_eq_some {source receiver : Endpoint}
    {direction : Geometry.Direction 3}
    (h : ForwardBond source receiver direction) :
    receiverAt source direction = some receiver := by
  cases h
  case center_over => simp [receiverAt]
  case over_lift_cross => simp [receiverAt]
  case over_cross_side => simp [receiverAt]
  case over_side_land => simp [receiverAt]
  case return_head_straight => simp [receiverAt]
  case return_hub_straight => simp [receiverAt]
  case return_head_turn side =>
    simp [receiverAt, clockwise_ne_towardCenter_opposite side]
  case return_hub_turn side =>
    simp [receiverAt, clockwise_ne_towardCenter_opposite side]
  case payload_read side bit =>
    cases bit <;> simp [receiverAt, readDirection, layerDown_ne_layerUp]
  case payload_end side =>
    simp [receiverAt, towardCenterOpposite_ne_readFalse side,
      towardCenterOpposite_ne_readTrue side]
  case read_rejoin => simp [receiverAt]
  case rejoin_copy => simp [receiverAt]
  case copy_next => simp [receiverAt]
  case end_ready => simp [receiverAt]
  case ready_selector => simp [receiverAt]

/-- A fixed directed output face has a unique receiver role.

This theorem does not assert that the face is vacant or that the attachment
occurs.  Occupancy and reachability belong to the atlas invariant; this result
only excludes two different protocol receivers on one active face. -/
theorem ForwardBond.receiver_unique {source first second : Endpoint}
    {direction : Geometry.Direction 3}
    (hfirst : ForwardBond source first direction)
    (hsecond : ForwardBond source second direction) : first = second := by
  exact Option.some.inj
    (hfirst.receiverAt_eq_some.symm.trans hsecond.receiverAt_eq_some)

/-- A role and face form an active protocol output exactly when some receiver
is listed by `ForwardBond`. -/
def ActiveOutput (source : Endpoint) (direction : Geometry.Direction 3) :
    Prop := ∃ receiver, ForwardBond source receiver direction

/-- The receiver of an active output is propositionally unique. -/
theorem activeOutput_existsUnique {source : Endpoint}
    {direction : Geometry.Direction 3}
    (hactive : ActiveOutput source direction) :
    ∃! receiver, ForwardBond source receiver direction := by
  rcases hactive with ⟨receiver, hedge⟩
  exact ⟨receiver, hedge,
    fun other hother => (hedge.receiver_unique hother).symm⟩

end Tile.Construction.ReturnReadback
