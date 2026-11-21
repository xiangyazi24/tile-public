/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.FourProbe
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptBridgeSchedule

/-!
# Pure FourProbe receipt trace syntax

This module extends the proof-only four-probe event grammar past the first
center claim.  It contains no attachment predicate and proves no run-refinement,
completion, terminality, or fairness statement.

Winner receipt steps come directly from the fresh `ReceiptBridgeSchedule` and
`receiptBridgeTile`.  The schedule's final physical entry is treated only as
the receipt-side handoff boundary.  It is the standalone
`.receiptExit _ .second` placement, not the later `ReturnPlatform` rail-head
placement or a proof of that composed seam.  The only additional physical map
is the unfinished loser continuation map; it is finite by construction and
must stay on the corresponding probe-plan cursor cell.
-/

namespace Tile
namespace Gadgets
namespace Competition
namespace FourProbeReceipt

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Protocol
open Tile.Gadgets.CounterProbe.Protocol.Final

abbrev Side := FourProbe.Side

/-- Source-carrier physical move.  It is deliberately a raw `(cell,tile)` pair:
logical keys/events need not inject into it. -/
abbrev PhysicalMove :=
  Geometry.Position 3 × TileType 3 (GluePort ReceiptBridgeLabel)

/-- Static data for the source-clean receipt trace.

The receipt path itself is not parameterized by a tile map: it is the landed
`receiptBridgeSchedule`/`receiptBridgeTile` data.  Only the currently missing
post-claim loser tile is supplied by the caller. -/
structure Spec (S : System 3 ReceiptBridgeLabel) where
  race : FourProbe.Spec S
  receiptKind : Side → ReturnKind
  receiptPlane : Side → ℤ
  receiptWidth : Side → ℕ
  loserPlacement :
    (winner loser : Side) →
      Fin (race.probePlan loser).length → S.Placement
  /-- A loser continuation occupies the same chronological body cell that was
  unfinished when the claim occurred.  Its tile may be a new completion tile. -/
  loserPlacement_position :
    ∀ (winner loser : Side)
      (cursor : Fin (race.probePlan loser).length),
      (loserPlacement winner loser cursor).position =
        ((race.probePlan loser).get cursor).position

section ReceiptSchedule

variable {S : System 3 ReceiptBridgeLabel}

/-- Number of serial receipt events before the final receipt-side boundary
placement. -/
def receiptStepCount (C : Spec S) (winner : Side) : ℕ :=
  20 * C.receiptWidth winner + 14

/-- The exact landed receipt schedule selected by the winner. -/
def receiptSchedule (C : Spec S) (winner : Side) :
    List (Geometry.Position 3 × ReceiptBridgeOrigin) :=
  receiptBridgeSchedule (C.receiptKind winner)
    (C.receiptPlane winner) (C.receiptWidth winner)

/-- The landed full receipt schedule is one longer than the serial
receipt-event prefix because its final entry is the receipt-side boundary. -/
@[simp]
theorem length_receiptSchedule (C : Spec S) (winner : Side) :
    (receiptSchedule C winner).length = receiptStepCount C winner + 1 := by
  unfold receiptSchedule receiptStepCount
  rw [length_receiptBridgeSchedule]

/-- One exact landed schedule entry. -/
def receiptEntry (C : Spec S) (winner : Side)
    (cursor : Fin (receiptStepCount C winner + 1)) :
    Geometry.Position 3 × ReceiptBridgeOrigin :=
  (receiptSchedule C winner).get
    (Fin.cast (length_receiptSchedule C winner).symm cursor)

/-- Convert a genuine `System.Placement` to the extensional physical pair used
by the finite fiber. -/
def physicalOfPlacement (placement : S.Placement) : PhysicalMove :=
  (placement.position, placement.tile)

/-- Convert one landed receipt schedule entry to its exact physical tile. -/
def physicalOfReceiptEntry
    (entry : Geometry.Position 3 × ReceiptBridgeOrigin) : PhysicalMove :=
  (entry.1, receiptBridgeTile entry.2)

/-- Physical placement of one winner-receipt step. -/
def winnerReceiptMove (C : Spec S) (winner : Side)
    (cursor : Fin (receiptStepCount C winner)) : PhysicalMove :=
  physicalOfReceiptEntry (receiptEntry C winner cursor.castSucc)

/-- Physical receipt-side handoff boundary: the last standalone receipt entry.
The composed `ReturnPlatform` later replaces this role's tile table to expose
the rail-entry glue; this definition does not place the rail head. -/
def winnerHandoffMove (C : Spec S) (winner : Side) : PhysicalMove :=
  physicalOfReceiptEntry
    (receiptEntry C winner (Fin.last (receiptStepCount C winner)))

end ReceiptSchedule

/-! ## Extended events and finite keys -/

/-- Logical provenance.  Receipt and loser cursors are bounded in the type,
so an event cannot carry an out-of-range physical index. -/
inductive Event {S : System 3 ReceiptBridgeLabel} (C : Spec S)
  | body (side : Side) (placement : S.Placement)
  | claim (winner : Side)
  | winnerReceipt (winner : Side)
      (cursor : Fin (receiptStepCount C winner))
  | loserContinuation (winner loser : Side)
      (cursor : Fin (C.race.probePlan loser).length)
  | winnerHandoff (winner : Side)

/-- Finite action keys.  All cursors and physical placements are computed from
current prefix state, rather than duplicated in the key. -/
inductive Key
  | body (side : Side)
  | claim (side : Side)
  | winnerReceipt (side : Side)
  | loserContinuation (side : Side)
  | winnerHandoff (side : Side)
  deriving DecidableEq, Fintype, Repr

namespace Event

variable {S : System 3 ReceiptBridgeLabel}

/-- Exact extensional physical projection.  Different logical events are
allowed to project to the same physical pair. -/
def physical (C : Spec S) : Event C → PhysicalMove
  | .body _ placement => physicalOfPlacement placement
  | .claim winner => physicalOfPlacement (C.race.claim winner)
  | .winnerReceipt winner cursor => winnerReceiptMove C winner cursor
  | .loserContinuation winner loser cursor =>
      physicalOfPlacement (C.loserPlacement winner loser cursor)
  | .winnerHandoff winner => winnerHandoffMove C winner

/-- Erase receipt-layer events back to the exact current `FourProbe.Event`.
All post-claim events erase, so the current race trace still ends at its claim. -/
def erase (C : Spec S) : Event C → Option (FourProbe.Event C.race)
  | .body side placement => some (.body side placement)
  | .claim winner => some (.claim winner)
  | .winnerReceipt _ _ => none
  | .loserContinuation _ _ _ => none
  | .winnerHandoff _ => none

end Event

/-! ## Exact erasure and projection calculus -/

section Projection

variable {S : System 3 ReceiptBridgeLabel}

/-- Current FourProbe trace obtained by erasing every new post-claim event. -/
def raceTrace (C : Spec S) (events : List (Event C)) :
    List (FourProbe.Event C.race) :=
  events.filterMap (Event.erase C)

/-- Current FourProbe body projection through the erasure. -/
def bodyProjection (C : Spec S) (events : List (Event C))
    (side : Side) : List S.Placement :=
  FourProbe.bodyProjection C.race (raceTrace C events) side

/-- Current FourProbe full side projection through the erasure. -/
def sideProjection (C : Spec S) (events : List (Event C))
    (side : Side) : List S.Placement :=
  FourProbe.sideProjection C.race (raceTrace C events) side

@[simp]
theorem raceTrace_nil (C : Spec S) : raceTrace C [] = [] := rfl

@[simp]
theorem raceTrace_append_body (C : Spec S) (events : List (Event C))
    (side : Side) (placement : S.Placement) :
    raceTrace C (events ++ [.body side placement]) =
      raceTrace C events ++ [.body side placement] := by
  simp [raceTrace, Event.erase]

@[simp]
theorem raceTrace_append_claim (C : Spec S) (events : List (Event C))
    (winner : Side) :
    raceTrace C (events ++ [.claim winner]) =
      raceTrace C events ++ [.claim winner] := by
  simp [raceTrace, Event.erase]

@[simp]
theorem raceTrace_append_winnerReceipt (C : Spec S)
    (events : List (Event C)) (winner : Side)
    (cursor : Fin (receiptStepCount C winner)) :
    raceTrace C (events ++ [.winnerReceipt winner cursor]) =
      raceTrace C events := by
  simp [raceTrace, Event.erase]

@[simp]
theorem raceTrace_append_loserContinuation (C : Spec S)
    (events : List (Event C)) (winner loser : Side)
    (cursor : Fin (C.race.probePlan loser).length) :
    raceTrace C (events ++ [.loserContinuation winner loser cursor]) =
      raceTrace C events := by
  simp [raceTrace, Event.erase]

@[simp]
theorem raceTrace_append_winnerHandoff (C : Spec S)
    (events : List (Event C)) (winner : Side) :
    raceTrace C (events ++ [.winnerHandoff winner]) = raceTrace C events := by
  simp [raceTrace, Event.erase]

@[simp]
theorem bodyProjection_append_body_same (C : Spec S)
    (events : List (Event C)) (side : Side) (placement : S.Placement) :
    bodyProjection C (events ++ [.body side placement]) side =
      bodyProjection C events side ++ [placement] := by
  simp [bodyProjection]

theorem bodyProjection_append_body_ne (C : Spec S)
    (events : List (Event C)) {source side : Side}
    (hne : source ≠ side) (placement : S.Placement) :
    bodyProjection C (events ++ [.body source placement]) side =
      bodyProjection C events side := by
  rw [bodyProjection, raceTrace_append_body]
  exact FourProbe.bodyProjection_append_body_ne
    C.race (raceTrace C events) hne placement

@[simp]
theorem bodyProjection_append_claim (C : Spec S)
    (events : List (Event C)) (winner side : Side) :
    bodyProjection C (events ++ [.claim winner]) side =
      bodyProjection C events side := by
  simp [bodyProjection]

@[simp]
theorem bodyProjection_append_winnerReceipt (C : Spec S)
    (events : List (Event C)) (winner side : Side)
    (cursor : Fin (receiptStepCount C winner)) :
    bodyProjection C (events ++ [.winnerReceipt winner cursor]) side =
      bodyProjection C events side := by
  simp [bodyProjection]

@[simp]
theorem bodyProjection_append_loserContinuation (C : Spec S)
    (events : List (Event C)) (winner loser side : Side)
    (cursor : Fin (C.race.probePlan loser).length) :
    bodyProjection C (events ++ [.loserContinuation winner loser cursor]) side =
      bodyProjection C events side := by
  simp [bodyProjection]

@[simp]
theorem bodyProjection_append_winnerHandoff (C : Spec S)
    (events : List (Event C)) (winner side : Side) :
    bodyProjection C (events ++ [.winnerHandoff winner]) side =
      bodyProjection C events side := by
  simp [bodyProjection]

@[simp]
theorem sideProjection_append_body_same (C : Spec S)
    (events : List (Event C)) (side : Side) (placement : S.Placement) :
    sideProjection C (events ++ [.body side placement]) side =
      sideProjection C events side ++ [placement] := by
  simp [sideProjection]

theorem sideProjection_append_claim_ne (C : Spec S)
    (events : List (Event C)) {winner side : Side} (hne : winner ≠ side) :
    sideProjection C (events ++ [.claim winner]) side =
      sideProjection C events side := by
  rw [sideProjection, raceTrace_append_claim]
  exact FourProbe.sideProjection_append_claim_ne
    C.race (raceTrace C events) hne

@[simp]
theorem sideProjection_append_claim_same (C : Spec S)
    (events : List (Event C)) (side : Side) :
    sideProjection C (events ++ [.claim side]) side =
      sideProjection C events side ++ [C.race.claim side] := by
  simp [sideProjection]

@[simp]
theorem sideProjection_append_winnerReceipt (C : Spec S)
    (events : List (Event C)) (winner side : Side)
    (cursor : Fin (receiptStepCount C winner)) :
    sideProjection C (events ++ [.winnerReceipt winner cursor]) side =
      sideProjection C events side := by
  simp [sideProjection]

@[simp]
theorem sideProjection_append_loserContinuation (C : Spec S)
    (events : List (Event C)) (winner loser side : Side)
    (cursor : Fin (C.race.probePlan loser).length) :
    sideProjection C (events ++ [.loserContinuation winner loser cursor]) side =
      sideProjection C events side := by
  simp [sideProjection]

@[simp]
theorem sideProjection_append_winnerHandoff (C : Spec S)
    (events : List (Event C)) (winner side : Side) :
    sideProjection C (events ++ [.winnerHandoff winner]) side =
      sideProjection C events side := by
  simp [sideProjection]

end Projection

/-! ## Pure prefix counters -/

section Counters

variable {S : System 3 ReceiptBridgeLabel} {C : Spec S}

/-- First claim in the extended prefix, if any.  Legal construction below
ensures there can never be a second one. -/
def claimWinner? : List (Event C) → Option Side
  | [] => none
  | .claim winner :: _ => some winner
  | _ :: rest => claimWinner? rest

/-- Number of winner-receipt events already taken for one side. -/
def receiptCount (winner : Side) : List (Event C) → ℕ
  | [] => 0
  | .winnerReceipt source _ :: rest =>
      (if source = winner then 1 else 0) + receiptCount winner rest
  | _ :: rest => receiptCount winner rest

/-- Number of post-claim loser continuation events already taken for one side. -/
def loserContinuationCount (loser : Side) : List (Event C) → ℕ
  | [] => 0
  | .loserContinuation _ source _ :: rest =>
      (if source = loser then 1 else 0) + loserContinuationCount loser rest
  | _ :: rest => loserContinuationCount loser rest

/-- Whether the winner handoff has already occurred. -/
def handoffSeen (winner : Side) : List (Event C) → Bool
  | [] => false
  | .winnerHandoff source :: rest =>
      if source = winner then true else handoffSeen winner rest
  | _ :: rest => handoffSeen winner rest

/-- Frozen pre-claim body cursor.  Receipt/loser/handoff events erase, so this
never changes after the claim. -/
def bodyCursor (C : Spec S) (events : List (Event C)) (side : Side) : ℕ :=
  (bodyProjection C events side).length

/-- Absolute chronological cursor of the next loser body cell. -/
def loserCursor (C : Spec S) (events : List (Event C)) (loser : Side) : ℕ :=
  bodyCursor C events loser + loserContinuationCount loser events

end Counters

/-! ## Finite executable next-event interpreter -/

section Interpreter

variable {S : System 3 ReceiptBridgeLabel}

/-- Interpret one finite key against the current prefix.

Important: the handoff branch has no loser-completion premise.  A loser may
remain unfinished when the handoff becomes available, and loser continuation
keys remain available after handoff as long as their cursor is unfinished. -/
def eventOfKey? (C : Spec S) (events : List (Event C)) :
    Key → Option (Event C)
  | .body side =>
      if _hpre : claimWinner? events = none then
        let cursor := bodyCursor C events side
        if hcursor : cursor < (C.race.probePlan side).length then
          some (.body side
            ((C.race.probePlan side).get ⟨cursor, hcursor⟩))
        else none
      else none
  | .claim side =>
      if _hpre : claimWinner? events = none then
        if _hready : bodyCursor C events side =
            (C.race.probePlan side).length then
          some (.claim side)
        else none
      else none
  | .winnerReceipt winner =>
      if _hclaim : claimWinner? events = some winner then
        let cursor := receiptCount winner events
        if hcursor : cursor < receiptStepCount C winner then
          some (.winnerReceipt winner ⟨cursor, hcursor⟩)
        else none
      else none
  | .loserContinuation loser =>
      match claimWinner? events with
      | none => none
      | some winner =>
          if _hne : loser ≠ winner then
            let cursor := loserCursor C events loser
            if hcursor : cursor < (C.race.probePlan loser).length then
              some (.loserContinuation winner loser ⟨cursor, hcursor⟩)
            else none
          else none
  | .winnerHandoff winner =>
      if _hclaim : claimWinner? events = some winner then
        if _hreceipt : receiptCount winner events = receiptStepCount C winner then
          if handoffSeen winner events then none
          else some (.winnerHandoff winner)
        else none
      else none

/-- Pure syntactic next-event relation. -/
def Next (C : Spec S) (events : List (Event C)) (event : Event C) : Prop :=
  ∃ key, eventOfKey? C events key = some event

/-- Legal prefixes are generated only by interpreted next events. -/
inductive Legal (C : Spec S) : List (Event C) → Prop
  | nil : Legal C []
  | snoc {events : List (Event C)} {event : Event C} :
      Legal C events → Next C events event →
        Legal C (events ++ [event])

/-- Finite logical key fiber. -/
def nextKeys (C : Spec S) (events : List (Event C)) : Finset Key :=
  (Finset.univ : Finset Key).filter fun key =>
    (eventOfKey? C events key).isSome = true

@[simp]
theorem mem_nextKeys_iff (C : Spec S) (events : List (Event C))
    (key : Key) :
    key ∈ nextKeys C events ↔
      ∃ event, eventOfKey? C events key = some event := by
  rw [nextKeys, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases eventOfKey? C events key <;> simp

/-- Exact key normal form of `Next`. -/
theorem next_iff_exists_key (C : Spec S) (events : List (Event C))
    (event : Event C) :
    Next C events event ↔
      ∃ key ∈ nextKeys C events, eventOfKey? C events key = some event := by
  constructor
  · rintro ⟨key, hkey⟩
    exact ⟨key, (mem_nextKeys_iff C events key).2 ⟨event, hkey⟩, hkey⟩
  · rintro ⟨key, _hmem, hkey⟩
    exact ⟨key, hkey⟩

end Interpreter

/-! ## Alias-safe physical fiber -/

section PhysicalFiber

variable {S : System 3 ReceiptBridgeLabel}
variable [DecidableEq (TileType 3 (GluePort ReceiptBridgeLabel))]

/-- Deduplicated extensional physical moves.  `Finset.biUnion` is deliberate:
two logical keys may denote the same `(cell,tile)` pair. -/
def physicalMoves (C : Spec S) (events : List (Event C)) :
    Finset PhysicalMove :=
  (Finset.univ : Finset Key).biUnion fun key =>
    match eventOfKey? C events key with
    | none => ∅
    | some event => {Event.physical C event}

/-- Exact physical membership normal form.  It is existential, never a chosen
inverse logical role/event. -/
@[simp]
theorem mem_physicalMoves_iff (C : Spec S) (events : List (Event C))
    (move : PhysicalMove) :
    move ∈ physicalMoves C events ↔
      ∃ event, Next C events event ∧ Event.physical C event = move := by
  constructor
  · intro hmove
    rcases Finset.mem_biUnion.mp hmove with ⟨key, _hkey, hmember⟩
    cases hinterp : eventOfKey? C events key with
    | none =>
        simp [hinterp] at hmember
    | some event =>
        have heq : move = Event.physical C event := by
          simpa [hinterp] using hmember
        exact ⟨event, ⟨key, hinterp⟩, heq.symm⟩
  · rintro ⟨event, ⟨key, hinterp⟩, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨key, Finset.mem_univ _, ?_⟩
    simp [hinterp]

/-- Every syntactic next event contributes its physical projection. -/
theorem physical_mem_of_next (C : Spec S) {events : List (Event C)}
    {event : Event C} (hnext : Next C events event) :
    Event.physical C event ∈ physicalMoves C events :=
  (mem_physicalMoves_iff C events _).2 ⟨event, hnext, rfl⟩

/-- Aliases require no injectivity theorem.  If two logical next events have the
same physical projection, both witnesses merely prove membership of the same
single Finset element. -/
theorem physical_aliases_safe (C : Spec S) {events : List (Event C)}
    {first second : Event C}
    (hfirst : Next C events first) (hsecond : Next C events second)
    (_halias : Event.physical C first = Event.physical C second) :
    Event.physical C first ∈ physicalMoves C events ∧
      Event.physical C second ∈ physicalMoves C events := by
  exact ⟨physical_mem_of_next C hfirst, physical_mem_of_next C hsecond⟩

end PhysicalFiber

/-! ## Pure syntactic regressions -/

section Regressions

variable {S : System 3 ReceiptBridgeLabel}

/-- Once any claim is present, every second claim key is rejected. -/
theorem second_claim_rejected (C : Spec S) (events : List (Event C))
    (winner contender : Side)
    (hclaim : claimWinner? events = some winner) :
    eventOfKey? C events (.claim contender) = none := by
  simp [eventOfKey?, hclaim]

/-- A receipt key for a side different from the recorded winner is rejected. -/
theorem wrong_side_receipt_rejected (C : Spec S)
    (events : List (Event C)) (winner wrong : Side)
    (hclaim : claimWinner? events = some winner)
    (hne : wrong ≠ winner) :
    eventOfKey? C events (.winnerReceipt wrong) = none := by
  simp [eventOfKey?, hclaim, Ne.symm hne]

/-- Handoff cannot occur until the serial receipt prefix has completed. -/
theorem handoff_before_receipt_rejected (C : Spec S)
    (events : List (Event C)) (winner : Side)
    (hclaim : claimWinner? events = some winner)
    (hincomplete : receiptCount winner events ≠ receiptStepCount C winner) :
    eventOfKey? C events (.winnerHandoff winner) = none := by
  simp [eventOfKey?, hclaim, hincomplete]

/-- Receipt progress and an unfinished loser are simultaneously available.
There is no serialized receipt-vs-loser barrier. -/
theorem receipt_and_loser_can_interleave (C : Spec S)
    (events : List (Event C)) (winner loser : Side)
    (hclaim : claimWinner? events = some winner)
    (hreceipt : receiptCount winner events < receiptStepCount C winner)
    (hne : loser ≠ winner)
    (hloser : loserCursor C events loser < (C.race.probePlan loser).length) :
    (eventOfKey? C events (.winnerReceipt winner)).isSome = true ∧
      (eventOfKey? C events (.loserContinuation loser)).isSome = true := by
  constructor <;>
    simp [eventOfKey?, hclaim, hreceipt, hne, hloser]

/-- The critical no-hidden-AND regression: after the serial receipt is complete,
handoff is accepted even while a loser still has a continuation available.
Moreover the loser continuation remains available too, so it may occur after
handoff. -/
theorem handoff_after_receipt_with_unfinished_loser_accepted
    (C : Spec S) (events : List (Event C)) (winner loser : Side)
    (hclaim : claimWinner? events = some winner)
    (hreceipt : receiptCount winner events = receiptStepCount C winner)
    (hnoHandoff : handoffSeen winner events = false)
    (hne : loser ≠ winner)
    (hloser : loserCursor C events loser < (C.race.probePlan loser).length) :
    eventOfKey? C events (.winnerHandoff winner) =
        some (.winnerHandoff winner) ∧
      (eventOfKey? C events (.loserContinuation loser)).isSome = true := by
  constructor
  · simp [eventOfKey?, hclaim, hreceipt, hnoHandoff]
  · simp [eventOfKey?, hclaim, hne, hloser]

end Regressions

end FourProbeReceipt
end Competition
end Gadgets
end Tile
