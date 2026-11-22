/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.ReturnReadback.Protocol
import Tile.Construction.ReturnReadback.FramePayload
import Mathlib.Data.PNat.Basic

/-!
# Program-dependent coordinate atlas for return/readback

The finite physical alphabet and bond protocol do not contain target data.
This module is the complementary data layer: an `Atlas` stores the two finite
payload strings and concrete lattice addresses for one winning side.  It stores
no tile, glue, assembly, attachment claim, reachability claim, or terminality
claim.

`GeometricallyValid` is a separate proposition over raw atlas data.  Its fields
state the local step equations and the noncollision fact needed by a later
compiler proof.  Thus an executable compiler may construct atlas data first and
then prove validity; no semantic conclusion is smuggled into the data type.
-/

namespace Tile.Construction.ReturnReadback

/-- One intended dynamic placement in the bridge plan. -/
structure Slot where
  position : Geometry.Position 3
  endpoint : Endpoint
  deriving DecidableEq, Repr

namespace Slot

/-- One consecutive physical protocol step: the second slot occupies the
neighbor reached through `direction`, and the independent protocol ledger
permits exactly that directed producer-to-receiver bond. -/
def ProtocolSuccessor (source target : Slot) : Prop :=
  ∃ direction : Geometry.Direction 3,
    Geometry.Position.translate direction.step source.position = target.position ∧
      ForwardBond source.endpoint target.endpoint direction

end Slot

/-- Raw coordinate data for one winning-side return/readback bridge.

The return lane has positive length by type.  Payload arrays have one entry per
framed data bit, while hub/read/end arrays have one additional sentinel entry.
All unbounded construction information lives here rather than in `RRRole` or
`RRGlue`. -/
structure Atlas where
  side : Tile.Construction.Orientation.Side4
  sourceBits : List Bool
  targetBits : List Bool
  center : Geometry.Position 3
  tip : Geometry.Position 3
  overLiftPosition : Geometry.Position 3
  overCrossPosition : Geometry.Position 3
  overSidePosition : Geometry.Position 3
  returnLength : ℕ+
  returnPosition : Fin returnLength → Geometry.Position 3
  returnTurnDoor : Fin returnLength → Geometry.Position 3
  returnStraightDoor : Fin returnLength → Geometry.Position 3
  returnGuardPosition : Fin (returnLength - 1) → Geometry.Position 3
  returnStopPosition : Geometry.Position 3
  payloadHubPosition : Fin ((framePayload sourceBits targetBits).length + 1) →
    Geometry.Position 3
  payloadReadPosition :
    Fin ((framePayload sourceBits targetBits).length + 1) → Bool →
      Geometry.Position 3
  payloadEndPosition :
    Fin ((framePayload sourceBits targetBits).length + 1) → Geometry.Position 3
  payloadRejoinPosition : Fin (framePayload sourceBits targetBits).length →
    Bool → Geometry.Position 3
  payloadCopyPosition : Fin (framePayload sourceBits targetBits).length →
    Geometry.Position 3
  payloadGuardPosition : Fin (framePayload sourceBits targetBits).length →
    Geometry.Position 3
  selectorReadyPosition : Geometry.Position 3

namespace Atlas

/-- The exact self-delimiting bit string copied by this atlas. -/
def bits (atlas : Atlas) : List Bool :=
  framePayload atlas.sourceBits atlas.targetBits

/-- First cell of the nonempty return lane. -/
def returnFirst (atlas : Atlas) : Fin atlas.returnLength :=
  ⟨0, atlas.returnLength.pos⟩

/-- Last cell of the nonempty return lane. -/
def returnLast (atlas : Atlas) : Fin atlas.returnLength :=
  ⟨atlas.returnLength - 1,
    Nat.sub_lt atlas.returnLength.pos Nat.one_pos⟩

/-- Embed a real payload-bit index into the hub array, which also contains one
sentinel hub. -/
def payloadDataIndex (atlas : Atlas) (index : Fin atlas.bits.length) :
    Fin (atlas.bits.length + 1) :=
  ⟨index, by omega⟩

/-- Hub index immediately after a real payload bit. -/
def payloadNextIndex (atlas : Atlas) (index : Fin atlas.bits.length) :
    Fin (atlas.bits.length + 1) :=
  ⟨index + 1, by omega⟩

/-- The final hub index, at which both bit doors are blocked and the sentinel
door is selected. -/
def payloadSentinel (atlas : Atlas) : Fin (atlas.bits.length + 1) :=
  Fin.last atlas.bits.length

/-- First payload hub, used by the base turn of the return lane. -/
def payloadFirst (atlas : Atlas) : Fin (atlas.bits.length + 1) :=
  ⟨0, by omega⟩

/-- The fixed three-cell off-plane overpass after the center winner. -/
def overpassPlan (atlas : Atlas) : List Slot :=
  [⟨atlas.overLiftPosition, .rr atlas.side .overLift⟩,
    ⟨atlas.overCrossPosition, .rr atlas.side .overCross⟩,
    ⟨atlas.overSidePosition, .rr atlas.side .overSide⟩]

/-- The return lane, deepest cell first.  Its first tile is `returnHead`; all
remaining positions reuse the target-independent `returnHub` role. -/
def returnPlan (atlas : Atlas) : List Slot :=
  List.ofFn fun index : Fin atlas.returnLength =>
    ⟨atlas.returnPosition index,
      .rr atlas.side (if index.1 = 0 then .returnHead else .returnHub)⟩

/-- Four placements that read and permanently copy one framed payload bit. -/
def payloadBitPlan (atlas : Atlas) (index : Fin atlas.bits.length) : List Slot :=
  let bit := atlas.bits[index]
  [⟨atlas.payloadHubPosition (atlas.payloadDataIndex index),
      .rr atlas.side .payloadHub⟩,
    ⟨atlas.payloadReadPosition (atlas.payloadDataIndex index) bit,
      .rr atlas.side (.payloadRead bit)⟩,
    ⟨atlas.payloadRejoinPosition index bit,
      .rr atlas.side (.payloadRejoin bit)⟩,
    ⟨atlas.payloadCopyPosition index,
      .rr atlas.side (.payloadCopy bit)⟩]

/-- All framed bits followed by the sentinel hub, sentinel exit, and
selector-ready cell. -/
def payloadPlan (atlas : Atlas) : List Slot :=
  (List.ofFn fun index : Fin atlas.bits.length =>
      atlas.payloadBitPlan index).flatten ++
    [⟨atlas.payloadHubPosition atlas.payloadSentinel,
        .rr atlas.side .payloadHub⟩,
      ⟨atlas.payloadEndPosition atlas.payloadSentinel,
        .rr atlas.side .payloadEnd⟩,
      ⟨atlas.selectorReadyPosition, .rr atlas.side .selectorReady⟩]

/-- Complete deterministic bridge plan after the winning center tile already
exists.  This is data only; legality of every placement is a later theorem. -/
def plan (atlas : Atlas) : List Slot :=
  atlas.overpassPlan ++ atlas.returnPlan ++ atlas.payloadPlan

/-- Concrete lattice positions used by the selected dynamic plan. -/
def planPositions (atlas : Atlas) : List (Geometry.Position 3) :=
  atlas.plan.map Slot.position

@[simp]
theorem overpassPlan_length (atlas : Atlas) : atlas.overpassPlan.length = 3 :=
  rfl

@[simp]
theorem returnPlan_length (atlas : Atlas) :
    atlas.returnPlan.length = atlas.returnLength := by
  simp [returnPlan]

@[simp]
theorem payloadBitPlan_length (atlas : Atlas)
    (index : Fin atlas.bits.length) :
    (atlas.payloadBitPlan index).length = 4 := rfl

/-- The payload plan uses four placements per framed bit and three final
sentinel/ready placements. -/
@[simp]
theorem payloadPlan_length (atlas : Atlas) :
    atlas.payloadPlan.length = 4 * atlas.bits.length + 3 := by
  have hlengths :
      List.ofFn
          (List.length ∘ fun index : Fin atlas.bits.length =>
            atlas.payloadBitPlan index) =
        List.replicate atlas.bits.length 4 := by
    rw [← List.ofFn_const]
    apply congrArg List.ofFn
    funext index
    simp
  simp [payloadPlan, List.length_flatten, hlengths, Nat.mul_comm]

/-- Exact size of the full bridge plan. -/
@[simp]
theorem plan_length (atlas : Atlas) :
    atlas.plan.length =
      3 + atlas.returnLength + (4 * atlas.bits.length + 3) := by
  simp [plan]
  omega

end Atlas

/-- Geometric obligations for one raw atlas.

The equations state exactly the direction of every intended protocol edge and
every occupancy-control overlap.  `planPositionsNodup` is the global collision
obligation: the local equations alone do not imply it for arbitrary supplied
coordinates, so it is exposed for the compiler/atlas constructor to prove. -/
structure GeometricallyValid (atlas : Atlas) : Prop where
  tip_to_center :
    Geometry.Position.translate atlas.side.towardCenter.step atlas.tip =
      atlas.center
  center_to_lift :
    atlas.overLiftPosition =
      Geometry.Position.translate Tile.Construction.Orientation.Side4.layerUp.step atlas.center
  lift_to_cross :
    atlas.overCrossPosition =
      Geometry.Position.translate atlas.side.towardBase.step
        atlas.overLiftPosition
  cross_to_side :
    atlas.overSidePosition =
      Geometry.Position.translate atlas.side.counterclockwise.step
        atlas.overCrossPosition
  side_to_return :
    atlas.returnPosition atlas.returnFirst =
      Geometry.Position.translate Tile.Construction.Orientation.Side4.layerDown.step
          atlas.overSidePosition
  return_step : ∀ (index : ℕ), (hnext : index + 1 < atlas.returnLength) →
    atlas.returnPosition ⟨index + 1, hnext⟩ =
      Geometry.Position.translate atlas.side.towardBase.step
        (atlas.returnPosition ⟨index, by omega⟩)
  return_turn_step : ∀ (index : Fin atlas.returnLength),
    atlas.returnTurnDoor index =
      Geometry.Position.translate atlas.side.clockwise.step
        (atlas.returnPosition index)
  return_straight_step : ∀ (index : Fin atlas.returnLength),
    atlas.returnStraightDoor index =
      Geometry.Position.translate atlas.side.towardBase.step
        (atlas.returnPosition index)
  ordinary_turn_blocked :
    ∀ (index : ℕ), (hnext : index + 1 < atlas.returnLength) →
      atlas.returnTurnDoor ⟨index, by omega⟩ =
        atlas.returnGuardPosition ⟨index, by omega⟩
  base_straight_blocked :
    atlas.returnStraightDoor atlas.returnLast = atlas.returnStopPosition
  base_turns_to_payload :
    atlas.returnTurnDoor atlas.returnLast =
      atlas.payloadHubPosition atlas.payloadFirst
  payload_read_step : ∀ (index : Fin atlas.bits.length) (bit : Bool),
    atlas.payloadReadPosition (atlas.payloadDataIndex index) bit =
      Geometry.Position.translate (readDirection bit).step
        (atlas.payloadHubPosition (atlas.payloadDataIndex index))
  payload_read_rejoins : ∀ (index : Fin atlas.bits.length) (bit : Bool),
    atlas.payloadRejoinPosition index bit =
      Geometry.Position.translate atlas.side.clockwise.step
        (atlas.payloadReadPosition (atlas.payloadDataIndex index) bit)
  payload_rejoin_copies : ∀ (index : Fin atlas.bits.length) (bit : Bool),
    atlas.payloadCopyPosition index =
      Geometry.Position.translate (blockedDirection bit).step
        (atlas.payloadRejoinPosition index bit)
  payload_copy_advances : ∀ (index : Fin atlas.bits.length),
    atlas.payloadHubPosition (atlas.payloadNextIndex index) =
      Geometry.Position.translate atlas.side.clockwise.step
        (atlas.payloadCopyPosition index)
  payload_end_step : ∀ (index : Fin (atlas.bits.length + 1)),
    atlas.payloadEndPosition index =
      Geometry.Position.translate atlas.side.towardBase.step
        (atlas.payloadHubPosition index)
  ordinary_end_blocked : ∀ (index : Fin atlas.bits.length),
    atlas.payloadEndPosition (atlas.payloadDataIndex index) =
      atlas.payloadGuardPosition index
  sentinel_to_ready :
    atlas.selectorReadyPosition =
      Geometry.Position.translate atlas.side.clockwise.step
        (atlas.payloadEndPosition atlas.payloadSentinel)
  planPositionsNodup : atlas.planPositions.Nodup

namespace GeometricallyValid

/-- At every nonfinal return hub, the straight door is exactly the next return
cell.  This is derived from the two coordinate equations rather than stored as
a redundant geometric premise. -/
theorem ordinary_straight_next {atlas : Atlas} (valid : GeometricallyValid atlas)
    (index : ℕ) (hnext : index + 1 < atlas.returnLength) :
    atlas.returnStraightDoor ⟨index, by omega⟩ =
      atlas.returnPosition ⟨index + 1, hnext⟩ := by
  rw [valid.return_straight_step]
  exact (valid.return_step index hnext).symm

/-- An ordinary return turn points at its occupied guard; the guard blocks by
vacancy on the actual clockwise neighbor face. -/
theorem ordinary_turn_guard {atlas : Atlas} (valid : GeometricallyValid atlas)
    (index : ℕ) (hnext : index + 1 < atlas.returnLength) :
    Geometry.Position.translate atlas.side.clockwise.step
        (atlas.returnPosition ⟨index, by omega⟩) =
      atlas.returnGuardPosition ⟨index, by omega⟩ := by
  rw [← valid.return_turn_step]
  exact valid.ordinary_turn_blocked index hnext

/-- The final return hub's straight neighbor is the occupied stop cell. -/
theorem base_straight_stop {atlas : Atlas} (valid : GeometricallyValid atlas) :
    Geometry.Position.translate atlas.side.towardBase.step
        (atlas.returnPosition atlas.returnLast) = atlas.returnStopPosition := by
  rw [← valid.return_straight_step]
  exact valid.base_straight_blocked

/-- At a real payload bit, the end-of-payload face points at the occupied
guard, so occupancy rather than a positive blocker bond suppresses it. -/
theorem ordinary_payload_end_guard {atlas : Atlas}
    (valid : GeometricallyValid atlas) (index : Fin atlas.bits.length) :
    Geometry.Position.translate atlas.side.towardBase.step
        (atlas.payloadHubPosition (atlas.payloadDataIndex index)) =
      atlas.payloadGuardPosition index := by
  rw [← valid.payload_end_step]
  exact valid.ordinary_end_blocked index

/-- The center winner and the first overpass cell form the first directed
physical step of the independent protocol ledger. -/
theorem center_to_overLift {atlas : Atlas} (valid : GeometricallyValid atlas) :
    Slot.ProtocolSuccessor
      ⟨atlas.center, .centerClaim atlas.side⟩
      ⟨atlas.overLiftPosition, .rr atlas.side .overLift⟩ := by
  exact ⟨Tile.Construction.Orientation.Side4.layerUp,
      valid.center_to_lift.symm, .center_over atlas.side⟩

/-- The first two overpass slots are consecutive in both coordinates and the
protocol ledger. -/
theorem overLift_to_overCross {atlas : Atlas}
    (valid : GeometricallyValid atlas) :
    Slot.ProtocolSuccessor
      ⟨atlas.overLiftPosition, .rr atlas.side .overLift⟩
      ⟨atlas.overCrossPosition, .rr atlas.side .overCross⟩ := by
  exact ⟨atlas.side.towardBase, valid.lift_to_cross.symm,
    .over_lift_cross atlas.side⟩

/-- The transverse overpass turn is a directed physical protocol step. -/
theorem overCross_to_overSide {atlas : Atlas}
    (valid : GeometricallyValid atlas) :
    Slot.ProtocolSuccessor
      ⟨atlas.overCrossPosition, .rr atlas.side .overCross⟩
      ⟨atlas.overSidePosition, .rr atlas.side .overSide⟩ := by
  exact ⟨atlas.side.counterclockwise, valid.cross_to_side.symm,
    .over_cross_side atlas.side⟩

/-- The overpass lands on the first return-lane cell through the layer-down
face recorded by the protocol. -/
theorem overSide_to_returnFirst {atlas : Atlas}
    (valid : GeometricallyValid atlas) :
    Slot.ProtocolSuccessor
      ⟨atlas.overSidePosition, .rr atlas.side .overSide⟩
      ⟨atlas.returnPosition atlas.returnFirst, .rr atlas.side .returnHead⟩ := by
  exact ⟨Tile.Construction.Orientation.Side4.layerDown, valid.side_to_return.symm,
    .over_side_land atlas.side⟩

/-- Two consecutive return positions realize the straight return edge. -/
theorem return_successor {atlas : Atlas} (valid : GeometricallyValid atlas)
    (index : ℕ) (hnext : index + 1 < atlas.returnLength) :
    Slot.ProtocolSuccessor
      ⟨atlas.returnPosition ⟨index, by omega⟩,
        .rr atlas.side (if index = 0 then .returnHead else .returnHub)⟩
      ⟨atlas.returnPosition ⟨index + 1, hnext⟩,
        .rr atlas.side .returnHub⟩ := by
  refine ⟨atlas.side.towardBase, (valid.return_step index hnext).symm, ?_⟩
  by_cases hzero : index = 0
  · simpa [hzero, Tile.Construction.Orientation.Side4.towardBase_eq_opposite] using
      (ForwardBond.return_head_straight atlas.side)
  · simpa [hzero, Tile.Construction.Orientation.Side4.towardBase_eq_opposite] using
      (ForwardBond.return_hub_straight atlas.side)

/-- The last return cell turns into the first payload hub.  Its physical role
is `returnHead` exactly for a one-cell return lane and `returnHub` otherwise. -/
theorem returnLast_to_payloadFirst {atlas : Atlas}
    (valid : GeometricallyValid atlas) :
    Slot.ProtocolSuccessor
      ⟨atlas.returnPosition atlas.returnLast,
        .rr atlas.side
          (if atlas.returnLast.1 = 0 then .returnHead else .returnHub)⟩
      ⟨atlas.payloadHubPosition atlas.payloadFirst,
        .rr atlas.side .payloadHub⟩ := by
  refine ⟨atlas.side.clockwise, ?_, ?_⟩
  · exact (valid.return_turn_step atlas.returnLast).symm.trans
      valid.base_turns_to_payload
  · by_cases hzero : atlas.returnLast.1 = 0
    · simpa [hzero] using ForwardBond.return_head_turn atlas.side
    · simpa [hzero] using ForwardBond.return_hub_turn atlas.side

/-- One payload bit is read, rejoins the serial lane, and is copied through
three directed protocol edges. -/
theorem payload_bit_successors {atlas : Atlas}
    (valid : GeometricallyValid atlas) (index : Fin atlas.bits.length) :
    Slot.ProtocolSuccessor
        ⟨atlas.payloadHubPosition (atlas.payloadDataIndex index),
          .rr atlas.side .payloadHub⟩
        ⟨atlas.payloadReadPosition (atlas.payloadDataIndex index) atlas.bits[index],
          .rr atlas.side (.payloadRead atlas.bits[index])⟩ ∧
      Slot.ProtocolSuccessor
        ⟨atlas.payloadReadPosition (atlas.payloadDataIndex index) atlas.bits[index],
          .rr atlas.side (.payloadRead atlas.bits[index])⟩
        ⟨atlas.payloadRejoinPosition index atlas.bits[index],
          .rr atlas.side (.payloadRejoin atlas.bits[index])⟩ ∧
      Slot.ProtocolSuccessor
        ⟨atlas.payloadRejoinPosition index atlas.bits[index],
          .rr atlas.side (.payloadRejoin atlas.bits[index])⟩
        ⟨atlas.payloadCopyPosition index,
          .rr atlas.side (.payloadCopy atlas.bits[index])⟩ := by
  refine ⟨⟨readDirection atlas.bits[index],
      (valid.payload_read_step index atlas.bits[index]).symm,
      .payload_read atlas.side atlas.bits[index]⟩,
    ⟨atlas.side.clockwise,
      (valid.payload_read_rejoins index atlas.bits[index]).symm,
      .read_rejoin atlas.side atlas.bits[index]⟩, ?_⟩
  exact ⟨blockedDirection atlas.bits[index],
    (valid.payload_rejoin_copies index atlas.bits[index]).symm,
    .rejoin_copy atlas.side atlas.bits[index]⟩

/-- A copied payload bit advances to the next hub through the ledger's repeated
copy edge. -/
theorem payload_copy_to_next {atlas : Atlas}
    (valid : GeometricallyValid atlas) (index : Fin atlas.bits.length) :
    Slot.ProtocolSuccessor
      ⟨atlas.payloadCopyPosition index,
        .rr atlas.side (.payloadCopy atlas.bits[index])⟩
      ⟨atlas.payloadHubPosition (atlas.payloadNextIndex index),
        .rr atlas.side .payloadHub⟩ := by
  exact ⟨atlas.side.clockwise, (valid.payload_copy_advances index).symm,
    .copy_next atlas.side atlas.bits[index]⟩

/-- The sentinel hub takes the payload-end branch on its actual outward face. -/
theorem payloadSentinel_to_end {atlas : Atlas}
    (valid : GeometricallyValid atlas) :
    Slot.ProtocolSuccessor
      ⟨atlas.payloadHubPosition atlas.payloadSentinel,
        .rr atlas.side .payloadHub⟩
      ⟨atlas.payloadEndPosition atlas.payloadSentinel,
        .rr atlas.side .payloadEnd⟩ := by
  exact ⟨atlas.side.towardBase,
    (valid.payload_end_step atlas.payloadSentinel).symm,
    .payload_end atlas.side⟩

/-- The sentinel end cell hands control to the selector-ready cell. -/
theorem payloadEnd_to_selectorReady {atlas : Atlas}
    (valid : GeometricallyValid atlas) :
    Slot.ProtocolSuccessor
      ⟨atlas.payloadEndPosition atlas.payloadSentinel,
        .rr atlas.side .payloadEnd⟩
      ⟨atlas.selectorReadyPosition, .rr atlas.side .selectorReady⟩ := by
  exact ⟨atlas.side.clockwise, valid.sentinel_to_ready.symm,
    .end_ready atlas.side⟩

end GeometricallyValid

end Tile.Construction.ReturnReadback
