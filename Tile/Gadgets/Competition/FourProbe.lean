/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Terminal
import Tile.Gadgets.Competition.SharedCenter

/-!
# Four adversarially interleaved probes

This file is a dimension- and label-generic competition kernel.  Four finite
probe bodies may be scheduled in any order that preserves the order internal
to each body.  Their only common action is an optional placement at one shared
center cell.  The logical side tags below annotate genuine aTAM placement
runs; they do not define a scheduler or a second transition relation.

The proof architecture has three independent boundaries.  A pre-claim
candidate classifier accounts for the complete system inventory.  A role
partition proves that no placement survives a center claim.  Structural list
lemmas then project a global adversarial history onto the four local plans.
The reverse candidate implication is kept separate: universal safety needs
only classification, whereas realizability and exclusion of false terminal
prefixes need genuine enabledness.  No fairness or eventual-claim statement
is made.
-/

namespace Tile
namespace Gadgets
namespace Competition
namespace FourProbe

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. Construction data and proof-only event traces

The specification contains only the four local plans, their common center,
and the elementary geometric facts needed to distinguish body placements from
claims.  All dynamical facts remain theorem premises rather than certificate
fields.
-/

/-- The four compass roles of the competition.  The kernel uses only the
finiteness and nonemptiness of this type, not any geometric interpretation of
the indices. -/
abbrev Side := Fin 4

/-- Static data for four probes sharing one claim cell.  Each body plan is a
chronological list of non-center placements; the final claim for every side is
located at the same center, which is vacant in the declared start state. -/
structure Spec (S : System d Label) where
  start : S.State
  center : Geometry.Position d
  probePlan : Side → List S.Placement
  claim : Side → S.Placement
  center_vacant : start.1 center = none
  claim_position : ∀ s, (claim s).position = center
  body_away_center : ∀ s p, p ∈ probePlan s → p.position ≠ center

/-- An event records only logical provenance.  A body event retains its exact
physical placement, while a claim event obtains its placement from the
specification. -/
inductive Event {S : System d Label} (C : Spec S)
  | body (side : Side) (placement : S.Placement)
  | claim (side : Side)

/-- Forgetting provenance sends an event back to the genuine aTAM placement it
annotates.  Thus mapping `physical` over an event trace recovers the original
`PlacementRun` list exactly. -/
def Event.physical {S : System d Label} (C : Spec S) :
    Event C → S.Placement
  | .body _ placement => placement
  | .claim side => C.claim side

/-! The old `Event` grammar remains available as a syntax boundary for the
receipt layer.  Its semantic projections below are transport views of the
activation-aware race kernel; the live race history itself uses `RaceEvent`.
 -/

/-- An activation or a physical placement in the four-probe race.  Activation
is a logical event: it changes which side may launch its plan but does not
change the aTAM state. -/
inductive RaceEvent {S : System d Label}
  | activate (side : Side)
  | place (side : Side) (placement : S.Placement)

/-- Erase activation events and retain the side provenance of every physical
placement.  The side is retained because body projections use it to recover
each local plan from an interleaving. -/
def placements {S : System d Label} :
    List (RaceEvent (S := S)) → List (Side × S.Placement)
  | [] => []
  | .activate _ :: events => placements events
  | .place side placement :: events =>
      (side, placement) :: placements events

/-- A side is active once its activation event occurs in the race prefix. -/
def activeAt {S : System d Label}
    (events : List (RaceEvent (S := S))) (side : Side) : Prop :=
  RaceEvent.activate side ∈ events

/-- The physical placements carried by a race history; activations disappear
from this list. -/
def placedValues {S : System d Label}
    (events : List (RaceEvent (S := S))) : List S.Placement :=
  (placements events).map (fun (_, placement) => placement)

/-- The logical event corresponding to side `side` occupying the common
center.  It is represented by `RaceEvent.place`; the center coordinate, rather
than a separate constructor, distinguishes it from a body placement. -/
def claimEvent {S : System d Label} (C : Spec S) (side : Side) :
    RaceEvent (S := S) :=
  .place side (C.claim side)

/-- Translate one old race event to the activation-aware race grammar. -/
def raceEventOfEvent {S : System d Label} (C : Spec S) :
    Event C → RaceEvent (S := S)
  | .body side placement => .place side placement
  | .claim side => claimEvent C side

/-- Embed an old event trace by activating all four sides first, then retaining
the old chronological body/claim order as physical race placements.  The
activation prefix is deliberately fixed, so every side is available in the
embedded pre-claim trace. -/
def raceOfLegacy {S : System d Label} (C : Spec S)
    (events : List (Event C)) : List (RaceEvent (S := S)) :=
  (List.finRange 4).map (fun side => RaceEvent.activate side) ++
    events.map (raceEventOfEvent C)

@[simp]
theorem raceOfLegacy_append_body {S : System d Label} (C : Spec S)
    (events : List (Event C)) (side : Side) (placement : S.Placement) :
    raceOfLegacy C (events ++ [.body side placement]) =
      raceOfLegacy C events ++ [.place side placement] := by
  simp [raceOfLegacy, raceEventOfEvent]

@[simp]
theorem raceOfLegacy_append_claim {S : System d Label} (C : Spec S)
    (events : List (Event C)) (side : Side) :
    raceOfLegacy C (events ++ [.claim side]) =
      raceOfLegacy C events ++ [claimEvent C side] := by
  simp [raceOfLegacy, raceEventOfEvent, claimEvent]

/-- The pair carried by an embedded old event.  This is only a representation
map; all race projections are still computed by the race kernel. -/
def eventPair {S : System d Label} (C : Spec S) :
    Event C → Side × S.Placement
  | .body side placement => (side, placement)
  | .claim side => (side, C.claim side)

@[simp]
theorem placements_activationPrefix {S : System d Label} :
    placements ((List.finRange 4 : List Side).map
      (fun side => RaceEvent.activate (S := S) side)) = [] := by
  induction (List.finRange 4 : List Side) with
  | nil => rfl
  | cons side sides ih =>
      simpa [placements] using ih

@[simp]
theorem placements_raceOfLegacy {S : System d Label} (C : Spec S)
    (events : List (Event C)) :
    placements (raceOfLegacy C events) = events.map (eventPair C) := by
  have append_placements : ∀ (first second : List (RaceEvent (S := S))),
      placements (first ++ second) = placements first ++ placements second := by
    intro first second
    induction first with
    | nil => rfl
    | cons event first ih =>
        cases event <;> simp [placements, ih, List.cons_append]
  have mapped : placements (events.map (raceEventOfEvent C)) =
      events.map (eventPair C) := by
    induction events with
    | nil => rfl
    | cons event events ih =>
        cases event <;> simp [raceEventOfEvent, claimEvent, eventPair,
          placements, ih]
  rw [raceOfLegacy, append_placements, placements_activationPrefix,
    List.nil_append, mapped]

@[simp]
theorem placedValues_raceOfLegacy {S : System d Label} (C : Spec S)
    (events : List (Event C)) :
    placedValues (raceOfLegacy C events) =
      events.map (Event.physical C) := by
  rw [placedValues, placements_raceOfLegacy]
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp [eventPair, Event.physical, ih]

theorem activeAt_raceOfLegacy {S : System d Label} (C : Spec S)
    (events : List (Event C)) (side : Side) :
    activeAt (raceOfLegacy C events) side := by
  simp [raceOfLegacy, activeAt]

/-- The old placement-list projection used by the race calculus. -/
def bodyProjectionOfPairs {S : System d Label} (_C : Spec S)
    (events : List (Side × S.Placement)) (side : Side) : List S.Placement :=
  events.filterMap fun (source, placement) =>
    if source = side then some placement else none

/-- A common projection interface lets old receipt traces continue to use the
same `bodyProjection`/`Ready` names while the new race trace passes through
`placements`. -/
class HistoryView {S : System d Label} (C : Spec S) (α : Type*) where
  bodyPairs : List α → List (Side × S.Placement)
  sidePairs : List α → List (Side × S.Placement)
  active : List α → Side → Prop
  ready : List α → Side → Prop
  noClaim : List α → Prop
  physical : List α → List S.Placement

def raceBodyPairs {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) : List (Side × S.Placement) :=
  (placements events).filterMap fun (side, placement) =>
    if placement.position = C.center then none else some (side, placement)

instance raceEventHistoryView {S : System d Label} (C : Spec S) :
    HistoryView C (RaceEvent (S := S)) where
  bodyPairs := raceBodyPairs C
  sidePairs := placements
  active := activeAt
  ready events side := activeAt events side ∧
    bodyProjectionOfPairs C (raceBodyPairs C events) side =
      C.probePlan side
  noClaim events :=
    ∀ side placement, (side, placement) ∈ placements events →
      placement.position ≠ C.center
  physical events := (placements events).map Prod.snd

/- The old event grammar is a syntax adapter only.  Its fields are written
directly here so no second named body/claim kernel survives the migration. -/
instance eventHistoryView {S : System d Label} (C : Spec S) :
    HistoryView C (Event C) where
  bodyPairs := fun events => events.filterMap fun event =>
    match event with
    | .body side placement => some (side, placement)
    | .claim _ => none
  sidePairs := fun events => events.filterMap fun event =>
    match event with
    | .body side placement => some (side, placement)
    | .claim side => some (side, C.claim side)
  active := fun _ _ => True
  ready events side :=
    bodyProjectionOfPairs C
        (events.filterMap fun event =>
          match event with
          | .body source placement => some (source, placement)
          | .claim _ => none) side =
      C.probePlan side
  noClaim events := ∀ side, Event.claim side ∉ events
  physical events := events.map (Event.physical C)

@[simp] theorem eventHistoryView_bodyPairs {S : System d Label}
    (C : Spec S) (events : List (Event C)) :
    HistoryView.bodyPairs (C := C) events =
      events.filterMap (fun event =>
        match event with
        | .body side placement => some (side, placement)
        | .claim _ => none) := rfl

@[simp] theorem eventHistoryView_sidePairs {S : System d Label}
    (C : Spec S) (events : List (Event C)) :
    HistoryView.sidePairs (C := C) events =
      events.filterMap (fun event =>
        match event with
        | .body side placement => some (side, placement)
        | .claim side => some (side, C.claim side)) := rfl

@[simp] theorem raceEventHistoryView_bodyPairs {S : System d Label}
    (C : Spec S) (events : List (RaceEvent (S := S))) :
    HistoryView.bodyPairs (C := C) events = raceBodyPairs C events := rfl

@[simp] theorem raceEventHistoryView_sidePairs {S : System d Label}
    (C : Spec S) (events : List (RaceEvent (S := S))) :
    HistoryView.sidePairs (C := C) events = placements events := rfl

/-- The chronological body history visible to one side, with all foreign body
events and all center claims erased. -/
def bodyProjection {S : System d Label} (C : Spec S) {α : Type*}
    [HistoryView C α] (events : List α) (side : Side) : List S.Placement :=
  bodyProjectionOfPairs C (HistoryView.bodyPairs (C := C) events) side

/-- The full local history visible to one side: its body projection followed,
when present, by the claim tagged with that same side. -/
def sideProjection {S : System d Label} (C : Spec S) {α : Type*}
    [HistoryView C α] (events : List α) (side : Side) : List S.Placement :=
  bodyProjectionOfPairs C (HistoryView.sidePairs (C := C) events) side

/-- A logical history is pre-claim when it contains no claim tag for any of
the four sides. -/
def NoClaim {S : System d Label} (C : Spec S) {α : Type*}
    [HistoryView C α] (events : List α) : Prop :=
  HistoryView.noClaim (C := C) events

/-- A global history is order-respecting when every side's body projection is
a prefix of that side's declared local plan. -/
def Ordered {S : System d Label} (C : Spec S) {α : Type*}
    [HistoryView C α] (events : List α) : Prop :=
  ∀ side, bodyProjection C events side <+: C.probePlan side

/-- A side is ready according to its history view.  Race histories require an
activation event; the legacy event view keeps its historical readiness
predicate for receipt-layer compatibility. -/
def Ready {S : System d Label} (C : Spec S) {α : Type*}
    [HistoryView C α] (events : List α) (side : Side) : Prop :=
  HistoryView.ready (C := C) events side

/-- `placement` is the next body action of `side` when the local plan factors
as the current projection, that placement, and a trailing suffix.  The
non-center conjunct makes the physical phase boundary explicit. -/
def BodyNext {S : System d Label} (C : Spec S) {α : Type*}
    [HistoryView C α] (events : List α) (side : Side)
    (placement : S.Placement) : Prop :=
  placement.position ≠ C.center ∧
    ∃ trailing,
      C.probePlan side =
        bodyProjection C events side ++ placement :: trailing

/-- A pre-claim history consists of activation/placement events, the guarded
projection invariant, and the genuine placement run that produced its state.
No center placement is admitted before the claim phase. -/
def PreClaimHistory {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (state : S.State) : Prop :=
  NoClaim C events ∧ Ordered C events ∧
    S.PlacementRun C.start (placedValues events) state

/-! The old syntax can be used at the race boundary only through the explicit
embedding.  The right-hand side below is intentionally written with the race
predicates, so it does not introduce a second pre-claim definition. -/

theorem preClaimHistory_raceOfLegacy_iff {S : System d Label} (C : Spec S)
    (events : List (Event C)) (state : S.State) :
    PreClaimHistory C (raceOfLegacy C events) state ↔
      NoClaim C (raceOfLegacy C events) ∧
        Ordered C (raceOfLegacy C events) ∧
          S.PlacementRun C.start
            (events.map (Event.physical C)) state := by
  simp only [PreClaimHistory, placedValues_raceOfLegacy]

/-! ## 2. Projection calculus

These append formulas are the mechanical core of both the arbitrary-run
induction and the realizability induction.  Proving them once keeps the main
arguments at the level of local prefixes rather than `filterMap` reduction.
-/

/-- Appending a body event extends its own side's projection by exactly that
physical placement. -/
@[simp]
theorem bodyProjection_append_body_same {S : System d Label} (C : Spec S)
    (events : List (Event C)) (side : Side) (placement : S.Placement) :
    bodyProjection C (events ++ [Event.body side placement]) side =
      bodyProjection C events side ++ [placement] := by
  simp [bodyProjection, bodyProjectionOfPairs]

/-- Appending one side's body event leaves every different side's body
projection unchanged. -/
theorem bodyProjection_append_body_ne {S : System d Label} (C : Spec S)
    (events : List (Event C)) {source side : Side}
    (hne : source ≠ side) (placement : S.Placement) :
    bodyProjection C (events ++ [Event.body source placement]) side =
      bodyProjection C events side := by
  simp [bodyProjection, bodyProjectionOfPairs, hne]

/-- Claim events never contribute to a body projection. -/
@[simp]
theorem bodyProjection_append_claim {S : System d Label} (C : Spec S)
    (events : List (Event C)) (winner side : Side) :
    bodyProjection C (events ++ [Event.claim winner]) side =
      bodyProjection C events side := by
  simp [bodyProjection, bodyProjectionOfPairs]

/-- A side's full projection records an appended body event from that side. -/
@[simp]
theorem sideProjection_append_body_same {S : System d Label} (C : Spec S)
    (events : List (Event C)) (side : Side) (placement : S.Placement) :
    sideProjection C (events ++ [Event.body side placement]) side =
      sideProjection C events side ++ [placement] := by
  simp [sideProjection, bodyProjectionOfPairs]

/-- A claim tagged by a different winner is invisible in this side's full
projection. -/
theorem sideProjection_append_claim_ne {S : System d Label} (C : Spec S)
    (events : List (Event C)) {winner side : Side} (hne : winner ≠ side) :
    sideProjection C (events ++ [Event.claim winner]) side =
      sideProjection C events side := by
  simp [sideProjection, bodyProjectionOfPairs, hne]

/-- A side's own claim appends its declared physical claim placement to the
full projection. -/
@[simp]
theorem sideProjection_append_claim_same {S : System d Label} (C : Spec S)
    (events : List (Event C)) (side : Side) :
    sideProjection C (events ++ [Event.claim side]) side =
      sideProjection C events side ++ [C.claim side] := by
  simp [sideProjection, bodyProjectionOfPairs]

/-- Before any claim, the body and full side projections coincide.  The proof
is a structural scan of the event list; a claim constructor is excluded by the
`NoClaim` hypothesis. -/
theorem sideProjection_eq_bodyProjection_of_noClaim
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hnone : NoClaim C events) (side : Side) :
    sideProjection C events side = bodyProjection C events side := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event with
      | body source placement =>
          have hnoneTail : NoClaim C events := by
            intro winner hmem
            exact hnone winner (by simp [hmem])
          have htail := ih hnoneTail
          by_cases hsame : source = side
          · subst side
            simpa [sideProjection, bodyProjection, bodyProjectionOfPairs] using
              congrArg (fun xs => placement :: xs) htail
          · simpa [sideProjection, bodyProjection, bodyProjectionOfPairs,
              hsame] using htail
      | claim winner =>
          exact (hnone winner (by simp)).elim

/-! ## Race-event projection calculus -/

@[simp]
theorem placements_append_activate {S : System d Label}
    (events : List (RaceEvent (S := S))) (side : Side) :
    placements (events ++ [.activate side]) = placements events := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp [placements, ih]

@[simp]
theorem placements_append_place {S : System d Label}
    (events : List (RaceEvent (S := S))) (side : Side)
    (placement : S.Placement) :
    placements (events ++ [.place side placement]) =
      placements events ++ [(side, placement)] := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp [placements, ih]

@[simp]
theorem placedValues_append_activate {S : System d Label}
    (events : List (RaceEvent (S := S))) (side : Side) :
    placedValues (events ++ [.activate side]) = placedValues events := by
  simp [placedValues]

@[simp]
theorem placedValues_append_place {S : System d Label}
    (events : List (RaceEvent (S := S))) (side : Side)
    (placement : S.Placement) :
    placedValues (events ++ [.place side placement]) =
      placedValues events ++ [placement] := by
  simp [placedValues]

@[simp]
theorem activeAt_append_activate {S : System d Label}
    (events : List (RaceEvent (S := S))) (side : Side) :
    activeAt (events ++ [.activate side]) side := by
  simp [activeAt]

theorem activeAt_of_mem_append {S : System d Label}
    {events : List (RaceEvent (S := S))} {side source : Side}
    (hactive : activeAt events side) :
    activeAt (events ++ [.activate source]) side := by
  simp only [activeAt, List.mem_append]
  exact Or.inl hactive

theorem claimEvent_mem_placements {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} {side : Side}
    (hmem : claimEvent C side ∈ events) :
    (side, C.claim side) ∈ placements events := by
  induction events with
  | nil => simp at hmem
  | cons event events ih =>
      cases event with
      | activate source =>
          simp only [List.mem_cons] at hmem
          rcases hmem with hmem | hmem
          · cases hmem
          · exact ih hmem
      | place source placement =>
          simp only [claimEvent, List.mem_cons] at hmem
          rcases hmem with hmem | hmem
          · cases hmem
            simp [placements]
          · exact List.mem_cons_of_mem _ (ih hmem)

@[simp]
theorem bodyProjection_append_activate {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (source side : Side) :
    bodyProjection C (events ++ [.activate source]) side =
      bodyProjection C events side := by
  change bodyProjectionOfPairs C (raceBodyPairs C
    (events ++ [.activate source])) side =
      bodyProjectionOfPairs C (raceBodyPairs C events) side
  simp [raceBodyPairs, bodyProjectionOfPairs]

theorem bodyProjection_append_place_same {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (side : Side)
    (placement : S.Placement) (haway : placement.position ≠ C.center) :
    bodyProjection C (events ++ [.place side placement]) side =
      bodyProjection C events side ++ [placement] := by
  change bodyProjectionOfPairs C (raceBodyPairs C
    (events ++ [.place side placement])) side =
      bodyProjectionOfPairs C (raceBodyPairs C events) side ++ [placement]
  simp [raceBodyPairs, bodyProjectionOfPairs, haway]

theorem bodyProjection_append_place_ne {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) {source side : Side}
    (hne : source ≠ side) (placement : S.Placement) :
    bodyProjection C (events ++ [.place source placement]) side =
      bodyProjection C events side := by
  by_cases hcenter : placement.position = C.center
  · change bodyProjectionOfPairs C (raceBodyPairs C
      (events ++ [.place source placement])) side =
        bodyProjectionOfPairs C (raceBodyPairs C events) side
    simp [raceBodyPairs, bodyProjectionOfPairs, hcenter]
  · change bodyProjectionOfPairs C (raceBodyPairs C
      (events ++ [.place source placement])) side =
        bodyProjectionOfPairs C (raceBodyPairs C events) side
    simp [raceBodyPairs, bodyProjectionOfPairs, hcenter, hne]

@[simp]
theorem bodyProjection_append_claimEvent {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (winner side : Side) :
    bodyProjection C (events ++ [claimEvent C winner]) side =
      bodyProjection C events side := by
  change bodyProjectionOfPairs C (raceBodyPairs C
    (events ++ [claimEvent C winner])) side =
      bodyProjectionOfPairs C (raceBodyPairs C events) side
  simp [claimEvent, raceBodyPairs, bodyProjectionOfPairs,
    C.claim_position winner]

@[simp]
theorem bodyProjection_activate_cons {S : System d Label} (C : Spec S)
    (source side : Side) (events : List (RaceEvent (S := S))) :
    bodyProjection C (.activate source :: events) side =
      bodyProjection C events side := by
  change bodyProjectionOfPairs C (raceBodyPairs C
    (.activate source :: events)) side =
      bodyProjectionOfPairs C (raceBodyPairs C events) side
  simp [raceBodyPairs, placements, bodyProjectionOfPairs]

theorem bodyProjection_place_cons_same {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (side : Side)
    (placement : S.Placement) (haway : placement.position ≠ C.center) :
    bodyProjection C (.place side placement :: events) side =
      placement :: bodyProjection C events side := by
  change bodyProjectionOfPairs C (raceBodyPairs C
    (.place side placement :: events)) side =
      placement :: bodyProjectionOfPairs C (raceBodyPairs C events) side
  simp [raceBodyPairs, placements, bodyProjectionOfPairs, haway]

@[simp]
theorem sideProjection_append_activate {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (source side : Side) :
    sideProjection C (events ++ [.activate source]) side =
      sideProjection C events side := by
  change bodyProjectionOfPairs C (placements (events ++ [.activate source])) side =
      bodyProjectionOfPairs C (placements events) side
  simp [bodyProjectionOfPairs]

theorem sideProjection_append_place_same {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (side : Side)
    (placement : S.Placement) :
    sideProjection C (events ++ [.place side placement]) side =
      sideProjection C events side ++ [placement] := by
  change bodyProjectionOfPairs C (placements
    (events ++ [.place side placement])) side =
      bodyProjectionOfPairs C (placements events) side ++ [placement]
  simp [bodyProjectionOfPairs]

theorem sideProjection_append_place_ne {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) {source side : Side}
    (hne : source ≠ side) (placement : S.Placement) :
    sideProjection C (events ++ [.place source placement]) side =
      sideProjection C events side := by
  change bodyProjectionOfPairs C (placements
    (events ++ [.place source placement])) side =
      bodyProjectionOfPairs C (placements events) side
  simp [bodyProjectionOfPairs, hne]

@[simp]
theorem sideProjection_append_claimEvent_same {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) (side : Side) :
    sideProjection C (events ++ [claimEvent C side]) side =
      sideProjection C events side ++ [C.claim side] := by
  simpa [claimEvent] using
    sideProjection_append_place_same C events side (C.claim side)

theorem sideProjection_append_claimEvent_ne {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) {winner side : Side}
    (hne : winner ≠ side) :
    sideProjection C (events ++ [claimEvent C winner]) side =
      sideProjection C events side := by
  simpa [claimEvent] using
    sideProjection_append_place_ne C events hne (C.claim winner)

theorem noClaim_append_activate {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} (hnone : NoClaim C events)
    (side : Side) : NoClaim C (events ++ [.activate side]) := by
  intro source placement hmem
  rw [placements_append_activate] at hmem
  exact hnone source placement hmem

theorem noClaim_append_place {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} (hnone : NoClaim C events)
    (side : Side) (placement : S.Placement)
    (haway : placement.position ≠ C.center) :
    NoClaim C (events ++ [.place side placement]) := by
  intro source current hmem
  rw [placements_append_place] at hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hnone source current hmem
  · simp only [List.mem_singleton] at hmem
    cases hmem
    exact haway

theorem sideProjection_eq_bodyProjection_of_noClaim_race
    {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))}
    (hnone : NoClaim C events) (side : Side) :
    sideProjection C events side = bodyProjection C events side := by
  have hpair : placements events = raceBodyPairs C events := by
    induction events with
    | nil => rfl
    | cons event events ih =>
        cases event with
        | activate source =>
            have hnoneTail : NoClaim C events := by
              intro s p hp
              exact hnone s p (by simp [placements, hp])
            simpa [placements, raceBodyPairs] using ih hnoneTail
        | place source placement =>
            have haway := hnone source placement (by simp [placements])
            have hnoneTail : NoClaim C events := by
              intro s p hp
              exact hnone s p (by simp [placements, hp])
            simpa [placements, raceBodyPairs, haway] using ih hnoneTail
  change bodyProjectionOfPairs C (placements events) side =
    bodyProjectionOfPairs C (raceBodyPairs C events) side
  exact congrArg (fun pairs => bodyProjectionOfPairs C pairs side) hpair

/-! ## Explicit transport from the old syntax

The syntax adapter keeps the old receipt grammar available to upstream
parsers, but its proofs cross into the race kernel through `raceOfLegacy`.
The no-claim premise is needed here because a center placement is erased from
the race body projection: in the old syntax it can only be a body placement,
whereas in the race grammar it is the claim boundary. -/

theorem noClaim_event_of_raceOfLegacy
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hno : NoClaim C (raceOfLegacy C events)) :
    NoClaim C events := by
  intro side hmem
  apply hno side (C.claim side)
  · rw [placements_raceOfLegacy]
    exact List.mem_map.mpr ⟨Event.claim side, hmem, rfl⟩
  · exact C.claim_position side

theorem bodyProjection_event_eq_raceOfLegacy_of_noClaim
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hno : NoClaim C (raceOfLegacy C events)) (side : Side) :
    bodyProjection C events side =
      bodyProjection C (raceOfLegacy C events) side := by
  induction events using List.reverseRecOn with
  | nil =>
      simp [bodyProjection, raceOfLegacy, raceBodyPairs,
        bodyProjectionOfPairs]
  | append_singleton leading event ih =>
      have hnoLeading : NoClaim C (raceOfLegacy C leading) := by
        intro source placement hmem
        apply hno source placement
        rw [placements_raceOfLegacy] at hmem ⊢
        rcases List.mem_map.mp hmem with ⟨event, hevent, heq⟩
        exact List.mem_map.mpr ⟨event,
          List.mem_append_left _ hevent, heq⟩
      cases event with
      | body source placement =>
          have hmem : (source, placement) ∈
              placements (raceOfLegacy C
                (leading ++ [.body source placement])) := by
            rw [placements_raceOfLegacy]
            exact List.mem_map.mpr ⟨Event.body source placement,
              by simp, rfl⟩
          have haway := hno source placement hmem
          have ih' := ih hnoLeading
          by_cases hsame : source = side
          · subst side
            rw [bodyProjection_append_body_same, ih',
              raceOfLegacy_append_body,
              bodyProjection_append_place_same C _ _ _ haway]
          · rw [bodyProjection_append_body_ne C _ hsame, ih',
              raceOfLegacy_append_body,
              bodyProjection_append_place_ne C _ hsame]
      | claim source =>
          have hmem : (source, C.claim source) ∈
              placements (raceOfLegacy C
                (leading ++ [.claim source])) := by
            rw [placements_raceOfLegacy]
            exact List.mem_map.mpr ⟨Event.claim source,
              by simp, rfl⟩
          exact (hno source (C.claim source) hmem
            (C.claim_position source)).elim

theorem ordered_event_of_raceOfLegacy_of_noClaim
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hno : NoClaim C (raceOfLegacy C events))
    (hordered : Ordered C (raceOfLegacy C events)) :
    Ordered C events := by
  intro side
  rw [bodyProjection_event_eq_raceOfLegacy_of_noClaim C hno side]
  exact hordered side

theorem ready_event_iff_raceOfLegacy_of_noClaim
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hno : NoClaim C (raceOfLegacy C events)) (side : Side) :
    (Ready C events side ↔
      Ready C (raceOfLegacy C events) side) := by
  have hprojection :=
    bodyProjection_event_eq_raceOfLegacy_of_noClaim C hno side
  constructor
  · intro hready
    change activeAt (raceOfLegacy C events) side ∧
      bodyProjection C (raceOfLegacy C events) side = C.probePlan side
    refine ⟨activeAt_raceOfLegacy C events side, ?_⟩
    rw [← hprojection]
    exact hready
  · intro hready
    change bodyProjection C events side = C.probePlan side
    rw [hprojection]
    exact hready.2

theorem bodyNext_event_iff_raceOfLegacy_of_noClaim
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hno : NoClaim C (raceOfLegacy C events)) (side : Side)
    (placement : S.Placement) :
    (BodyNext C events side placement ↔
      BodyNext C (raceOfLegacy C events) side placement) := by
  have hprojection :=
    bodyProjection_event_eq_raceOfLegacy_of_noClaim C hno side
  constructor <;> intro hnext
  · rcases hnext with ⟨haway, trailing, hplan⟩
    refine ⟨haway, trailing, ?_⟩
    rw [← hprojection]
    exact hplan
  · rcases hnext with ⟨haway, trailing, hplan⟩
    refine ⟨haway, trailing, ?_⟩
    rw [hprojection]
    exact hplan

/-- A pre-claim logical history really leaves the shared physical center
vacant.  Any hypothetical occupant is either inherited from the start or born
in the recorded run; the latter event must be a body event in its side plan
and hence is geometrically away from the center. -/
theorem center_vacant_of_preClaimHistory
    {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))}
    {state : S.State} (hpre : PreClaimHistory C events state) :
    state.1 C.center = none := by
  cases hcenter : state.1 C.center with
  | none => rfl
  | some tile =>
      rcases hpre.2.2.start_value_or_exists_placement S hcenter with
        hinherited | ⟨placement, hplacement, hposition, -⟩
      · rw [C.center_vacant] at hinherited
        simp at hinherited
      · rcases List.mem_map.mp hplacement with ⟨pair, hpair, heq⟩
        rcases pair with ⟨side, bodyPlacement⟩
        simp only at heq
        subst placement
        exact (hpre.1 side bodyPlacement (by simpa [placements] using hpair)
          hposition).elim

/-! ## 3. The exact pre-claim inventory boundary

The forward premise is the universal safety classifier: every actual enabled
placement is either one side's next body event or a ready side's claim.  The
reverse premise is deliberately separate and supplies progress only where a
realizability or terminal theorem needs it.  Their conjunction is the exact
candidate equality expected from a concrete four-rotation inventory audit.
-/

/-- Full-inventory pre-claim exhaustiveness.  It rules out foreign roles,
wrong coordinates, future body cells, and premature claims along every
reachable order-respecting interleaving. -/
def PreClaimCandidates {S : System d Label} (C : Spec S) : Prop :=
  ∀ {events : List (RaceEvent (S := S))} {state : S.State}
      {placement : S.Placement},
    PreClaimHistory C events state →
      S.CanAttach state placement.position placement.tile →
        (∃ side, BodyNext C events side placement) ∨
        (∃ side, Ready C events side ∧ placement = C.claim side)

/-- The progress half of exact candidates.  Every syntactic next body action
and every ready claim remains physically enabled in the actual globally
interleaved state. -/
def PreClaimCandidatesReverse {S : System d Label} (C : Spec S) : Prop :=
  ∀ {events : List (RaceEvent (S := S))} {state : S.State}
      {placement : S.Placement},
    PreClaimHistory C events state →
      ((∃ side, activeAt events side ∧ BodyNext C events side placement) ∨
       (∃ side, Ready C events side ∧ placement = C.claim side)) →
        S.CanAttach state placement.position placement.tile

theorem preClaimCandidates_raceOfLegacy
    {S : System d Label} (C : Spec S)
    (hforward : PreClaimCandidates C)
    {events : List (Event C)} {state : S.State}
    {placement : S.Placement}
    (hpre : PreClaimHistory C (raceOfLegacy C events) state)
    (hattach : S.CanAttach state placement.position placement.tile) :
    (∃ side, BodyNext C (raceOfLegacy C events) side placement) ∨
      (∃ side,
        Ready C (raceOfLegacy C events) side ∧
          placement = C.claim side) := by
  exact hforward hpre hattach

theorem preClaimCandidatesReverse_raceOfLegacy
    {S : System d Label} (C : Spec S)
    (hreverse : PreClaimCandidatesReverse C)
    {events : List (Event C)} {state : S.State}
    {placement : S.Placement}
    (hpre : PreClaimHistory C (raceOfLegacy C events) state)
    (hcandidate :
      (∃ side,
        activeAt (raceOfLegacy C events) side ∧
          BodyNext C (raceOfLegacy C events) side placement) ∨
      (∃ side,
        Ready C (raceOfLegacy C events) side ∧
          placement = C.claim side)) :
    S.CanAttach state placement.position placement.tile := by
  exact hreverse hpre hcandidate

/-- Exact pre-claim candidates package the safety and progress implications
without storing any run-shape, winner, or terminal conclusion. -/
def VacantCandidatesExact {S : System d Label} (C : Spec S) : Prop :=
  PreClaimCandidates C ∧ PreClaimCandidatesReverse C

/-! ## 4. Post-claim closure from role facts

Terminality is not assumed.  Instead the inventory is partitioned into static
and side roles, static roles are dormant along the relevant finite
descendants, and every side role is dormant immediately after a legal ready
claim.  These local facts imply absence of all post-claim candidates.
-/

/-- A complete inventory cover by static tiles and the four side-role
families.  Disjointness is unnecessary: either branch of the cover suffices to
refute an alleged post-claim candidate. -/
structure RolePartition (S : System d Label) where
  SideRole : Side → TileType d (GluePort Label) → Prop
  StaticRole : TileType d (GluePort Label) → Prop
  inventory_cover : ∀ tile, tile ∈ S.tileSet →
    StaticRole tile ∨ ∃ side, SideRole side tile

/-- Static scaffold roles never become candidates in a finite descendant of
the declared competition start. -/
def StaticDormant {S : System d Label} (C : Spec S)
    (roles : RolePartition S) : Prop :=
  ∀ {state : S.State} {position : Geometry.Position d}
      {tile : TileType d (GluePort Label)},
    S.FiniteProduces C.start state → roles.StaticRole tile →
      ¬ S.CanAttach state position tile

/-- After a ready side legally occupies the center, no tile belonging to any
side-role family attaches anywhere.  This excludes accidental off-plan
continuations as well as nominal losing-probe steps. -/
def SideDormantAfterClaim {S : System d Label} (C : Spec S)
    (roles : RolePartition S) : Prop :=
  ∀ {events : List (RaceEvent (S := S))} {before : S.State} {winner : Side},
    PreClaimHistory C events before → Ready C events winner →
      ∀ (hclaim : S.CanAttach before
          (C.claim winner).position (C.claim winner).tile),
        let after := S.attachState before
          (C.claim winner).position (C.claim winner).tile hclaim
        ∀ side position tile, roles.SideRole side tile →
          ¬ S.CanAttach after position tile

/-- The role premises derive complete physical quiescence after a legal ready
claim.  Static roles are excluded at the finitely reachable claimed state and
side roles are excluded by the post-claim local theorem. -/
theorem no_canAttach_after_claim {S : System d Label} (C : Spec S)
    (roles : RolePartition S) (hstatic : StaticDormant C roles)
    (hside : SideDormantAfterClaim C roles)
    {events : List (RaceEvent (S := S))} {before : S.State} {winner : Side}
    (hpre : PreClaimHistory C events before)
    (hready : Ready C events winner)
    (hclaim : S.CanAttach before
      (C.claim winner).position (C.claim winner).tile) :
    ∀ position tile,
      ¬ S.CanAttach
        (S.attachState before (C.claim winner).position
          (C.claim winner).tile hclaim) position tile := by
  intro position tile hattach
  rcases roles.inventory_cover tile hattach.1 with hstaticRole |
      ⟨side, hsideRole⟩
  · have hrun : S.PlacementRun C.start
        (placedValues events ++ [C.claim winner])
        (S.attachState before (C.claim winner).position
          (C.claim winner).tile hclaim) :=
      hpre.2.2.snoc S hclaim rfl
    exact hstatic (hrun.toFiniteProduces S) hstaticRole hattach
  · exact hside hpre hready hclaim side position tile hsideRole hattach

/-- The claimed state is terminal as a consequence of role closure, not as a
certificate field. -/
theorem terminal_after_claim {S : System d Label} (C : Spec S)
    (roles : RolePartition S) (hstatic : StaticDormant C roles)
    (hside : SideDormantAfterClaim C roles)
    {events : List (RaceEvent (S := S))} {before : S.State} {winner : Side}
    (hpre : PreClaimHistory C events before)
    (hready : Ready C events winner)
    (hclaim : S.CanAttach before
      (C.claim winner).position (C.claim winner).tile) :
    S.Terminal (S.attachState before (C.claim winner).position
      (C.claim winner).tile hclaim) := by
  rw [S.terminal_iff_no_canAttach]
  exact no_canAttach_after_claim C roles hstatic hside hpre hready hclaim

/-! ## 5. Trace shape of every genuine finite run

The invariant has exactly two states.  Before a claim all four projections are
prefixes.  After a claim, that claim is the last event, its side was ready,
and all losing projections remain arbitrary prefixes.  Post-claim role closure
prevents the real run from extending this second shape.
-/

/-- The complete finite race invariant: either no center placement has
occurred, or one ready claim placement is the final logical event. Activation
events may occur anywhere in the pre-claim prefix and do not affect the
physical run. -/
def TraceShape {S : System d Label} (C : Spec S)
    (events : List (RaceEvent (S := S))) : Prop :=
  (NoClaim C events ∧ Ordered C events) ∨
    ∃ pre winner,
      events = pre ++ [claimEvent C winner] ∧
      NoClaim C pre ∧ Ordered C pre ∧ Ready C pre winner

/-- Appending one valid body event preserves the pre-claim trace invariant.
The selected side grows by one local plan entry and every foreign projection
is unchanged. -/
theorem ordered_append_activate {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} (side : Side)
    (hordered : Ordered C events) :
    Ordered C (events ++ [.activate side]) := by
  intro other
  rw [bodyProjection_append_activate]
  exact hordered other

theorem ordered_append_body {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} {side : Side} {placement : S.Placement}
    (hordered : Ordered C events) (hnext : BodyNext C events side placement) :
    Ordered C (events ++ [.place side placement]) := by
  intro other
  by_cases hsame : side = other
  · subst other
    rcases hnext.2 with ⟨trailing, hplan⟩
    refine ⟨trailing, ?_⟩
    rw [bodyProjection_append_place_same C events side placement hnext.1]
    simpa [List.append_assoc] using hplan.symm
  · rw [bodyProjection_append_place_ne C events hsame placement]
    exact hordered other

/-- A non-center body event preserves the pre-claim race invariant. -/
theorem noClaim_append_body {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} (hnone : NoClaim C events)
    (side : Side) (placement : S.Placement)
    (haway : placement.position ≠ C.center) :
    NoClaim C (events ++ [.place side placement]) :=
  noClaim_append_place C hnone side placement haway

theorem ordered_append_event_body {S : System d Label} (C : Spec S)
    {events : List (Event C)} {side : Side} {placement : S.Placement}
    (hordered : Ordered C events) (hnext : BodyNext C events side placement) :
    Ordered C (events ++ [Event.body side placement]) := by
  intro other
  by_cases hsame : side = other
  · subst other
    rcases hnext.2 with ⟨trailing, hplan⟩
    refine ⟨trailing, ?_⟩
    rw [bodyProjection_append_body_same]
    simpa [List.append_assoc] using hplan.symm
  · rw [bodyProjection_append_body_ne C events hsame]
    exact hordered other

theorem noClaim_append_event_body {S : System d Label} (C : Spec S)
    {events : List (Event C)} (hnone : NoClaim C events)
    (side : Side) (placement : S.Placement) :
    NoClaim C (events ++ [Event.body side placement]) := by
  intro claimant hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hnone claimant hmem
  · simp at hmem

private theorem extend_trace {S : System d Label} (C : Spec S)
    (hforward : PreClaimCandidates C) (roles : RolePartition S)
    (hstatic : StaticDormant C roles)
    (hside : SideDormantAfterClaim C roles)
    {events : List (RaceEvent (S := S))} {current finish : S.State}
    {rest : List S.Placement}
    (past : S.PlacementRun C.start (placedValues events) current)
    (shape : TraceShape C events)
    (future : S.PlacementRun current rest finish) :
    ∃ events',
      placedValues events' = placedValues events ++ rest ∧
        TraceShape C events' := by
  induction future generalizing events with
  | nil =>
      exact ⟨events, by simp, shape⟩
  | @cons before finish placement rest enabled tail ih =>
      rcases shape with hpreShape |
        ⟨pre, winner, hevents, hnone, hordered, hready⟩
      · have hpre : PreClaimHistory C events before :=
          ⟨hpreShape.1, hpreShape.2, past⟩
        rcases hforward hpre enabled with ⟨side, hnext⟩ |
            ⟨side, hready, hp⟩
        · by_cases hactive : activeAt events side
          · let events' := events ++ [.place side placement]
            have hpast' : S.PlacementRun C.start
                (placedValues events')
                (S.attachState before placement.position placement.tile enabled) := by
              simpa [events'] using past.snoc S enabled rfl
            have hshape' : TraceShape C events' := Or.inl
              ⟨noClaim_append_body C hpreShape.1 side placement hnext.1,
                ordered_append_body C hpreShape.2 hnext⟩
            rcases ih hpast' hshape' with ⟨finalEvents, hmap, hshape⟩
            refine ⟨finalEvents, ?_, hshape⟩
            simpa [events', List.append_assoc] using hmap
          · let activated := events ++ [.activate side]
            let events' := activated ++ [.place side placement]
            have hnextActivated : BodyNext C activated side placement := by
              rcases hnext with ⟨haway, trailing, hplan⟩
              refine ⟨haway, trailing, ?_⟩
              rw [bodyProjection_append_activate]
              exact hplan
            have hnoActivated : NoClaim C activated :=
              noClaim_append_activate C hpreShape.1 side
            have horderedActivated : Ordered C activated :=
              ordered_append_activate C side hpreShape.2
            have hpast' : S.PlacementRun C.start
                (placedValues events')
                (S.attachState before placement.position placement.tile enabled) := by
              change S.PlacementRun C.start
                (placedValues (activated ++ [.place side placement]))
                (S.attachState before placement.position placement.tile enabled)
              rw [placedValues_append_place, placedValues_append_activate]
              exact past.snoc S enabled rfl
            have hshape' : TraceShape C events' := Or.inl
              ⟨noClaim_append_body C hnoActivated side placement hnextActivated.1,
                ordered_append_body C horderedActivated hnextActivated⟩
            rcases ih hpast' hshape' with ⟨finalEvents, hmap, hshape⟩
            refine ⟨finalEvents, ?_, hshape⟩
            have hplaced : placedValues events' = placedValues events ++
                [placement] := by
              change placedValues (activated ++ [.place side placement]) =
                placedValues events ++ [placement]
              rw [placedValues_append_place, placedValues_append_activate]
            calc
              placedValues finalEvents = placedValues events' ++ rest := hmap
              _ = placedValues events ++ placement :: rest := by
                rw [hplaced]
                simp [List.append_assoc]
        · subst placement
          let events' := events ++ [claimEvent C side]
          have hpast' : S.PlacementRun C.start
              (placedValues events')
              (S.attachState before (C.claim side).position
                (C.claim side).tile enabled) := by
            simpa [events', claimEvent] using
              past.snoc S enabled rfl
          have hshape' : TraceShape C events' := Or.inr
            ⟨events, side, rfl, hpreShape.1, hpreShape.2, hready⟩
          rcases ih hpast' hshape' with ⟨finalEvents, hmap, hshape⟩
          refine ⟨finalEvents, ?_, hshape⟩
          simpa [events', claimEvent, List.append_assoc] using hmap
      · subst events
        have hpast' : S.PlacementRun C.start
            (placedValues pre ++ [C.claim winner]) before := by
          simpa [claimEvent] using past
        rcases hpast'.splitAppend S (placedValues pre)
            [C.claim winner] with ⟨claimBefore, hpreRun, hclaimRun⟩
        cases hclaimRun with
        | @cons _ _ _ _ claimEnabled claimTail =>
            cases claimTail with
            | nil =>
                have hpre : PreClaimHistory C pre claimBefore :=
                  ⟨hnone, hordered, hpreRun⟩
                exact (no_canAttach_after_claim C roles hstatic hside
                  hpre hready claimEnabled placement.position placement.tile
                  enabled).elim

/-- Every genuine finite placement run admits a side-tagged trace of the
allowed shape.  The induction follows the real run and uses no scheduler:
each enabled step is classified at its actual interleaved state. -/
theorem exists_traceShape_of_placementRun {S : System d Label} (C : Spec S)
    (hforward : PreClaimCandidates C) (roles : RolePartition S)
    (hstatic : StaticDormant C roles)
    (hside : SideDormantAfterClaim C roles)
    {placements : List S.Placement} {finish : S.State}
    (run : S.PlacementRun C.start placements finish) :
    ∃ events : List (RaceEvent (S := S)),
      placedValues events = placements ∧ TraceShape C events := by
  rcases extend_trace C hforward roles hstatic hside
      (events := []) (System.PlacementRun.nil C.start)
      (Or.inl ⟨by
        change ∀ side placement, (side, placement) ∈
          ([] : List (Side × S.Placement)) →
            placement.position ≠ C.center
        simp, by
        intro side
        exact List.nil_prefix⟩) run with
    ⟨events, hmap, hshape⟩
  refine ⟨events, ?_, hshape⟩
  calc
    placedValues events = placedValues [] ++ placements := hmap
    _ = placements := by rfl

/-! ## 6. Projection and mutex consequences

Trace shape immediately yields four local prefix statements and logical claim
uniqueness.  Physical center uniqueness is kept separate and delegated to the
existing occupied-once theorem for genuine `PlacementRun`s.
-/

/-- Every body's projection remains a prefix, and any two logical claim tags
in a shaped trace name the same side. -/
theorem projections_and_claim_uniqueness {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} (hshape : TraceShape C events) :
    (∀ side, bodyProjection C events side <+: C.probePlan side) ∧
    (∀ first second,
      claimEvent C first ∈ events → claimEvent C second ∈ events →
        first = second) := by
  rcases hshape with hpre |
      ⟨pre, winner, rfl, hnone, hordered, hready⟩
  · refine ⟨hpre.2, ?_⟩
    intro first second hfirst hsecond
    have hpair := claimEvent_mem_placements C hfirst
    exact (hpre.1 first (C.claim first) hpair
      (C.claim_position first)).elim
  · refine ⟨?_, ?_⟩
    · intro side
      rw [bodyProjection_append_claimEvent]
      exact hordered side
    · intro first second hfirst hsecond
      have hf : first = winner := by
        rcases List.mem_append.mp hfirst with hpreMem | hlast
        · have hpair := claimEvent_mem_placements C hpreMem
          exact (hnone first (C.claim first) hpair
            (C.claim_position first)).elim
        · have heq : claimEvent C first = claimEvent C winner := by
            simpa [claimEvent] using hlast
          cases heq
          rfl
      have hs : second = winner := by
        rcases List.mem_append.mp hsecond with hpreMem | hlast
        · have hpair := claimEvent_mem_placements C hpreMem
          exact (hnone second (C.claim second) hpair
            (C.claim_position second)).elim
        · have heq : claimEvent C second = claimEvent C winner := by
            simpa [claimEvent] using hlast
          cases heq
          rfl
      exact hf.trans hs.symm

/-- Each full side projection is a prefix of its body plan followed by its
own optional claim.  A foreign winner contributes no event to this side. -/
theorem sideProjection_prefix_fullPlan {S : System d Label} (C : Spec S)
    {events : List (RaceEvent (S := S))} (hshape : TraceShape C events) (side : Side) :
    sideProjection C events side <+:
      C.probePlan side ++ [C.claim side] := by
  rcases hshape with hpre |
      ⟨pre, winner, rfl, hnone, hordered, hready⟩
  · rw [sideProjection_eq_bodyProjection_of_noClaim_race C hpre.1]
    exact (hpre.2 side).trans (List.prefix_append _ _)
  · by_cases hws : winner = side
    · subst winner
      change activeAt pre side ∧
        bodyProjection C pre side = C.probePlan side at hready
      rw [sideProjection_append_claimEvent_same,
        sideProjection_eq_bodyProjection_of_noClaim_race C hnone, hready.2]
    · rw [sideProjection_append_claimEvent_ne C pre hws,
        sideProjection_eq_bodyProjection_of_noClaim_race C hnone]
      exact (hordered side).trans (List.prefix_append _ _)

/-- Universal finite-run projection theorem.  The witness trace exactly maps
back to the physical placements, every side sees a prefix of its optional-
claim plan, and at most one logical claim tag occurs. -/
theorem placementRun_projections {S : System d Label} (C : Spec S)
    (hforward : PreClaimCandidates C) (roles : RolePartition S)
    (hstatic : StaticDormant C roles)
    (hside : SideDormantAfterClaim C roles)
    {placements : List S.Placement} {finish : S.State}
    (run : S.PlacementRun C.start placements finish) :
    ∃ events : List (RaceEvent (S := S)),
      placedValues events = placements ∧
      (∀ side, sideProjection C events side <+:
        C.probePlan side ++ [C.claim side]) ∧
      (∀ first second,
        claimEvent C first ∈ events → claimEvent C second ∈ events →
        first = second) := by
  rcases exists_traceShape_of_placementRun C hforward roles hstatic hside run with
    ⟨events, hmap, hshape⟩
  exact ⟨events, hmap,
    fun side => sideProjection_prefix_fullPlan C hshape side,
    (projections_and_claim_uniqueness C hshape).2⟩

/-- At most one physical center placement occurs in any genuine run.  This is
same-cell occupancy, independent of logical tags and of claim-tile
distinctness. -/
theorem at_most_one_physical_claim {S : System d Label} (C : Spec S)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {first second : S.Placement}
    (hfirst : first ∈ placements) (hsecond : second ∈ placements)
    (hfirstCenter : first.position = C.center)
    (hsecondCenter : second.position = C.center) : first = second :=
  at_most_one_center_placement S run hfirst hsecond
    hfirstCenter hsecondCenter

/-- If physical claim placements are injectively labelled by sides, the side
index itself is recoverable uniquely from a raw run. -/
theorem claim_side_unique {S : System d Label} (C : Spec S)
    (hinjective : Function.Injective C.claim)
    {placements : List S.Placement} {finish : S.State}
    (run : S.PlacementRun C.start placements finish)
    {first second : Side}
    (hfirst : C.claim first ∈ placements)
    (hsecond : C.claim second ∈ placements) : first = second := by
  apply hinjective
  exact at_most_one_physical_claim C run hfirst hsecond
    (C.claim_position first) (C.claim_position second)

/-! ## 7. Order-respecting body schedules and realizability

`BodySchedule` is pure list syntax: each snoc appends the current next local
body event.  Its realizability theorem uses only the reverse candidate
implication, so it expresses an existential legal schedule rather than
fairness of arbitrary schedules.
-/

/-! A body schedule with explicit activation events.  A body step is admitted
only for an already active side; an absent side can enter the schedule through
`activate`, which has no physical effect. -/
inductive RaceBodySchedule {S : System d Label} (C : Spec S) :
    List (RaceEvent (S := S)) → Prop
  | nil : RaceBodySchedule C []
  | activate {events : List (RaceEvent (S := S))} (side : Side) :
      RaceBodySchedule C events →
        RaceBodySchedule C (events ++ [.activate side])
  | snoc {events : List (RaceEvent (S := S))} {side : Side}
      {placement : S.Placement} :
      RaceBodySchedule C events → activeAt events side →
        BodyNext C events side placement →
        RaceBodySchedule C (events ++ [.place side placement])

/-- A proof-only shuffle of body plans which preserves the order internal to
each side. -/
inductive BodySchedule {S : System d Label} (C : Spec S) :
    List (Event C) → Prop
  | nil : BodySchedule C []
  | snoc {events : List (Event C)} {side : Side} {placement : S.Placement} :
      BodySchedule C events → BodyNext C events side placement →
        BodySchedule C (events ++ [Event.body side placement])

/-- Every body schedule contains body events only and hence no claim. -/
theorem BodySchedule.noClaim {S : System d Label} {C : Spec S}
    {events : List (Event C)} (hschedule : BodySchedule C events) :
    NoClaim C events := by
  induction hschedule with
  | nil =>
      change ∀ side, Event.claim side ∉ ([] : List (Event C))
      simp
  | @snoc events side placement hschedule hnext ih =>
      exact noClaim_append_event_body C ih side placement

/-- Every body schedule has prefix projections for all four local plans. -/
theorem BodySchedule.ordered {S : System d Label} {C : Spec S}
    {events : List (Event C)} (hschedule : BodySchedule C events) :
    Ordered C events := by
  induction hschedule with
  | nil =>
      intro side
      exact List.nil_prefix
  | @snoc events side placement hschedule hnext ih =>
      exact ordered_append_event_body C ih hnext

/-- Pure list characterization of order-respecting shuffles.  A list is a
`BodySchedule` exactly when every event is a body event and all four body
projections are prefixes of their declared plans.  The reverse proof peels the
last event and recovers its `BodyNext` factorization from the final prefix. -/
theorem bodySchedule_iff_bodyOnly_ordered {S : System d Label} (C : Spec S)
    (events : List (Event C)) :
    BodySchedule C events ↔
      (∀ event ∈ events, ∃ side placement,
        event = Event.body side placement) ∧ Ordered C events := by
  constructor
  · intro hschedule
    refine ⟨?_, hschedule.ordered⟩
    intro event hevent
    induction hschedule with
    | nil => simp at hevent
    | @snoc events side placement hschedule hnext ih =>
        rcases List.mem_append.mp hevent with hevent | hevent
        · exact ih hevent
        · have heq : event = Event.body side placement := by simpa using hevent
          exact ⟨side, placement, heq⟩
  · rintro ⟨hbody, hordered⟩
    induction events using List.reverseRecOn with
    | nil => exact BodySchedule.nil
    | append_singleton leading event ih =>
        rcases hbody event (by simp) with ⟨side, placement, rfl⟩
        have hbodyLeading : ∀ prior ∈ leading,
            ∃ source bodyPlacement,
              prior = Event.body source bodyPlacement := by
          intro prior hprior
          exact hbody prior (List.mem_append_left _ hprior)
        have horderedLeading : Ordered C leading := by
          intro other
          by_cases hsame : side = other
          · subst other
            have hfull :
                bodyProjection C leading side ++ [placement] <+:
                  C.probePlan side := by
              simpa using hordered side
            exact (List.prefix_append _ _).trans hfull
          · rw [← bodyProjection_append_body_ne C leading hsame placement]
            exact hordered other
        have hschedule : BodySchedule C leading :=
          ih hbodyLeading horderedLeading
        have hprefix :
            bodyProjection C leading side ++ [placement] <+:
              C.probePlan side := by
          simpa using hordered side
        have hplacementMem : placement ∈ C.probePlan side :=
          hprefix.subset (by simp)
        rcases hprefix with ⟨trailing, hplan⟩
        have hnext : BodyNext C leading side placement := by
          refine ⟨?_, trailing, ?_⟩
          · apply C.body_away_center side placement
            exact hplacementMem
          · simpa [List.append_assoc] using hplan.symm
        exact BodySchedule.snoc hschedule hnext

theorem bodySchedule_of_raceOfLegacy_preClaimHistory
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    {state : S.State}
    (hpre : PreClaimHistory C (raceOfLegacy C events) state) :
    BodySchedule C events := by
  apply (bodySchedule_iff_bodyOnly_ordered C events).2
  refine ⟨?_, ?_⟩
  · intro event hevent
    cases event with
    | body side placement => exact ⟨side, placement, rfl⟩
    | claim side =>
        exact (noClaim_event_of_raceOfLegacy C hpre.1 side hevent).elim
  · exact ordered_event_of_raceOfLegacy_of_noClaim C hpre.1 hpre.2.1

theorem bodySchedule_of_raceOfLegacy_noClaim_ordered
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hno : NoClaim C (raceOfLegacy C events))
    (hordered : Ordered C (raceOfLegacy C events)) :
    BodySchedule C events := by
  apply (bodySchedule_iff_bodyOnly_ordered C events).2
  refine ⟨?_, ?_⟩
  · intro event hevent
    cases event with
    | body side placement => exact ⟨side, placement, rfl⟩
    | claim side =>
        exact (noClaim_event_of_raceOfLegacy C hno side hevent).elim
  · exact ordered_event_of_raceOfLegacy_of_noClaim C hno hordered

/-! The old event syntax has no independent schedule semantics.  The following
lemmas transport a proof of its body-snoc grammar to the explicit activation
race, which is the only history used by the physical realizability theorem. -/

theorem bodyProjection_event_eq_raceOfLegacy_of_bodySchedule
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hschedule : BodySchedule C events) (target : Side) :
    bodyProjection C events target =
      bodyProjection C (raceOfLegacy C events) target := by
  induction hschedule with
  | nil =>
      simp [bodyProjection, raceOfLegacy, raceBodyPairs,
        bodyProjectionOfPairs]
  | @snoc events source placement hschedule hnext ih =>
      by_cases hsame : source = target
      · subst target
        rw [bodyProjection_append_body_same, ih,
          raceOfLegacy_append_body,
          bodyProjection_append_place_same C _ _ _ hnext.1]
      · rw [bodyProjection_append_body_ne C _ hsame, ih,
          raceOfLegacy_append_body,
          bodyProjection_append_place_ne C _ hsame]

theorem bodyNext_event_of_bodySchedule
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hschedule : BodySchedule C events) {side : Side}
    {placement : S.Placement} (hnext : BodyNext C events side placement) :
    BodyNext C (raceOfLegacy C events) side placement := by
  rcases hnext with ⟨haway, trailing, hplan⟩
  refine ⟨haway, trailing, ?_⟩
  rw [← bodyProjection_event_eq_raceOfLegacy_of_bodySchedule C hschedule side]
  exact hplan

theorem noClaim_raceOfLegacy_of_bodySchedule
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hschedule : BodySchedule C events) :
    NoClaim C (raceOfLegacy C events) := by
  induction hschedule with
  | nil =>
      change ∀ side placement,
        (side, placement) ∈ placements
          ((List.finRange 4 : List Side).map
            (fun side => RaceEvent.activate side)) →
          placement.position ≠ C.center
      rw [placements_activationPrefix]
      simp
  | @snoc events side placement hschedule hnext ih =>
      simpa only [raceOfLegacy_append_body] using
        noClaim_append_body C ih side placement hnext.1

theorem ordered_raceOfLegacy_of_bodySchedule
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hschedule : BodySchedule C events) :
    Ordered C (raceOfLegacy C events) := by
  intro side
  rw [← bodyProjection_event_eq_raceOfLegacy_of_bodySchedule C hschedule side]
  exact hschedule.ordered side

theorem raceActivationSchedule {S : System d Label} (C : Spec S) :
    RaceBodySchedule C
      ((List.finRange 4).map (fun side => RaceEvent.activate side)) := by
  induction (List.finRange 4) using List.reverseRecOn with
  | nil => exact RaceBodySchedule.nil
  | append_singleton leading side ih =>
      simpa only [List.map_append, List.map_singleton] using
        RaceBodySchedule.activate side ih

theorem raceBodySchedule_of_bodySchedule
    {S : System d Label} (C : Spec S) {events : List (Event C)}
    (hschedule : BodySchedule C events) :
    RaceBodySchedule C (raceOfLegacy C events) := by
  induction hschedule with
  | nil =>
      simpa [raceOfLegacy] using raceActivationSchedule C
  | @snoc events side placement hschedule hnext ih =>
      simpa only [raceOfLegacy_append_body] using
        RaceBodySchedule.snoc ih
          (activeAt_raceOfLegacy C events side)
          (bodyNext_event_of_bodySchedule C hschedule hnext)

/-- Every pure order-respecting body shuffle is realized by a genuine
`PlacementRun`, and its finish still has a vacant center. -/
theorem BodySchedule.exists_placementRun {S : System d Label} {C : Spec S}
    (hreverse : PreClaimCandidatesReverse C)
    {events : List (Event C)} (hschedule : BodySchedule C events) :
    ∃ finish : S.State,
      S.PlacementRun C.start (events.map (Event.physical C)) finish ∧
      finish.1 C.center = none := by
  induction hschedule with
  | nil =>
      exact ⟨C.start, System.PlacementRun.nil C.start, C.center_vacant⟩
  | @snoc events side placement hschedule hnext ih =>
      rcases ih with ⟨before, hrun, hvacant⟩
      have hpre : PreClaimHistory C (raceOfLegacy C events) before :=
        ⟨noClaim_raceOfLegacy_of_bodySchedule C hschedule,
          ordered_raceOfLegacy_of_bodySchedule C hschedule, by
            simpa [placedValues_raceOfLegacy] using hrun⟩
      have henabled :
          S.CanAttach before placement.position placement.tile :=
        hreverse hpre (Or.inl ⟨side,
          activeAt_raceOfLegacy C events side,
          bodyNext_event_of_bodySchedule C hschedule hnext⟩)
      let finish := S.attachState before placement.position placement.tile henabled
      refine ⟨finish, ?_, ?_⟩
      · simpa [finish, placedValues_raceOfLegacy, Event.physical,
          List.map_append] using
          hrun.snoc S henabled rfl
      · simpa [finish, S.attachState_val] using
          (Configuration.place_of_ne before.1 placement.tile
            (fun h => hnext.1 h.symm) |>.trans hvacant)

/-- Direct realizability interface for an arbitrary body-only event list whose
four projections preserve local order.  The characterization above converts
the two transparent list conditions to a `BodySchedule`, after which the
reverse candidate premise supplies every genuine attachment. -/
theorem every_order_respecting_interleaving_realizable
    {S : System d Label} (C : Spec S)
    (hreverse : PreClaimCandidatesReverse C)
    {events : List (Event C)}
    (hbody : ∀ event ∈ events, ∃ side placement,
      event = Event.body side placement)
    (hordered : Ordered C events) :
    ∃ finish : S.State,
      S.PlacementRun C.start (events.map (Event.physical C)) finish ∧
      finish.1 C.center = none := by
  exact (bodySchedule_iff_bodyOnly_ordered C events).2
    ⟨hbody, hordered⟩ |>.exists_placementRun hreverse

/-! ## Activation-aware body schedules -/

theorem RaceBodySchedule.noClaim {S : System d Label} {C : Spec S}
    {events : List (RaceEvent (S := S))}
    (hschedule : RaceBodySchedule C events) : NoClaim C events := by
  induction hschedule with
  | nil =>
      change ∀ side placement, (side, placement) ∈
        ([] : List (Side × S.Placement)) →
          placement.position ≠ C.center
      simp
  | @activate events side hschedule ih =>
      exact noClaim_append_activate C ih side
  | @snoc events side placement hschedule hactive hnext ih =>
      exact noClaim_append_body C ih side placement hnext.1

theorem RaceBodySchedule.ordered {S : System d Label} {C : Spec S}
    {events : List (RaceEvent (S := S))}
    (hschedule : RaceBodySchedule C events) : Ordered C events := by
  induction hschedule with
  | nil =>
      intro side
      exact List.nil_prefix
  | @activate events side hschedule ih =>
      exact ordered_append_activate C side ih
  | @snoc events side placement hschedule hactive hnext ih =>
      exact ordered_append_body C ih hnext

/-- Every activation-aware body schedule is a genuine placement run; activation
steps are erased by `placedValues`, and the center remains vacant. -/
theorem RaceBodySchedule.exists_placementRun
    {S : System d Label} {C : Spec S}
    (hreverse : PreClaimCandidatesReverse C)
    {events : List (RaceEvent (S := S))}
    (hschedule : RaceBodySchedule C events) :
    ∃ finish : S.State,
      S.PlacementRun C.start (placedValues events) finish ∧
      finish.1 C.center = none := by
  induction hschedule with
  | nil =>
      exact ⟨C.start, System.PlacementRun.nil C.start, C.center_vacant⟩
  | @activate events side hschedule ih =>
      rcases ih with ⟨before, hrun, hvacant⟩
      refine ⟨before, ?_, hvacant⟩
      simpa using hrun
  | @snoc events side placement hschedule hactive hnext ih =>
      rcases ih with ⟨before, hrun, hvacant⟩
      have hpre : PreClaimHistory C events before :=
        ⟨hschedule.noClaim, hschedule.ordered, hrun⟩
      have henabled : S.CanAttach before placement.position placement.tile :=
        hreverse hpre (Or.inl ⟨side, hactive, hnext⟩)
      let finish := S.attachState before placement.position placement.tile henabled
      refine ⟨finish, ?_, ?_⟩
      · simpa [finish] using hrun.snoc S henabled rfl
      · simpa [finish, S.attachState_val] using
          (Configuration.place_of_ne before.1 placement.tile
            (fun h => hnext.1 h.symm) |>.trans hvacant)

/-- The chosen side is activated before its solo body is scheduled. -/
def soloEvents {S : System d Label} (C : Spec S) (winner : Side) :
    List (RaceEvent (S := S)) :=
  [RaceEvent.activate winner] ++
    (C.probePlan winner).map (RaceEvent.place winner)

@[simp]
theorem bodyProjection_map_place_same {S : System d Label} (C : Spec S)
    (side : Side) (ps : List S.Placement)
    (haway : ∀ placement ∈ ps, placement.position ≠ C.center) :
    bodyProjection C (ps.map (RaceEvent.place side)) side = ps := by
  induction ps with
  | nil => rfl
  | cons placement placements ih =>
      have hplacement : placement.position ≠ C.center :=
        haway placement (by simp)
      have htail : ∀ p ∈ placements, p.position ≠ C.center := by
        intro p hp
        exact haway p (by simp [hp])
      simp only [List.map_cons]
      rw [bodyProjection_place_cons_same C
        (placements.map (RaceEvent.place side)) side placement hplacement]
      simpa using congrArg (fun xs => placement :: xs) (ih htail)

@[simp]
theorem placements_map_place {S : System d Label} (side : Side)
    (ps : List S.Placement) :
    placements (ps.map (RaceEvent.place side)) =
      ps.map (fun placement => (side, placement)) := by
  induction ps with
  | nil => rfl
  | cons placement ps ih =>
      change (side, placement) :: placements
          (ps.map (RaceEvent.place side)) =
        (side, placement) :: ps.map (fun placement => (side, placement))
      rw [ih]

@[simp]
theorem physical_soloEvents {S : System d Label} (C : Spec S)
    (winner : Side) :
    placedValues (soloEvents C winner) = C.probePlan winner := by
  change (placements
      ((C.probePlan winner).map (RaceEvent.place winner))).map Prod.snd =
    C.probePlan winner
  rw [placements_map_place]
  simp

theorem soloEvents_bodySchedule {S : System d Label} (C : Spec S)
    (winner : Side) : RaceBodySchedule C (soloEvents C winner) := by
  have hactivate : RaceBodySchedule C
      ([RaceEvent.activate winner] : List (RaceEvent (S := S))) := by
    exact RaceBodySchedule.activate winner RaceBodySchedule.nil
  have build : ∀ leading : List S.Placement,
      leading <+: C.probePlan winner →
        RaceBodySchedule C
          ([RaceEvent.activate winner] ++
            leading.map (RaceEvent.place winner)) := by
    intro leading hprefix
    induction leading using List.reverseRecOn with
    | nil => simpa using hactivate
    | append_singleton leading placement ih =>
        rcases hprefix with ⟨trailing, hplan⟩
        have hprefix' : leading <+: C.probePlan winner := by
          refine ⟨placement :: trailing, ?_⟩
          simpa [List.append_assoc] using hplan
        have hschedule := ih hprefix'
        have hactive : activeAt
            ([RaceEvent.activate winner] ++
              leading.map (RaceEvent.place winner)) winner := by
          simp [activeAt]
        have hnext : BodyNext C
            ([RaceEvent.activate winner] ++
              leading.map (RaceEvent.place winner)) winner placement := by
          refine ⟨?_, trailing, ?_⟩
          · apply C.body_away_center winner placement
            rw [← hplan]
            simp
          · change C.probePlan winner =
              bodyProjection C
                (RaceEvent.activate winner ::
                  leading.map (RaceEvent.place winner)) winner ++
                placement :: trailing
            rw [bodyProjection_activate_cons]
            rw [bodyProjection_map_place_same C winner leading
              (fun p hp => C.body_away_center winner p
                (by exact hprefix'.subset hp))]
            simpa [List.append_assoc] using hplan.symm
        simpa only [List.map_append, List.map_singleton, List.append_assoc] using
          RaceBodySchedule.snoc hschedule hactive hnext
  unfold soloEvents
  exact build (C.probePlan winner) (by simp)

/-- Whenever the reverse exact-candidate direction is available, any selected
side has an existential winning run: it executes its body alone and then
legally occupies the center.  This is schedulability, not inevitability. -/
theorem chosen_side_can_win {S : System d Label} (C : Spec S)
    (hreverse : PreClaimCandidatesReverse C) (winner : Side)
    (hactive : activeAt ([RaceEvent.activate winner] :
      List (RaceEvent (S := S))) winner) :
    ∃ tip finish : S.State,
      S.PlacementRun C.start (C.probePlan winner) tip ∧
      tip.1 C.center = none ∧
      S.PlacementRun C.start
        (C.probePlan winner ++ [C.claim winner]) finish ∧
      finish.1 C.center = some (C.claim winner).tile := by
  have hschedule := soloEvents_bodySchedule C winner
  rcases RaceBodySchedule.exists_placementRun hreverse hschedule with
    ⟨tip, htip, hvac⟩
  rw [physical_soloEvents] at htip
  have hpre : PreClaimHistory C (soloEvents C winner) tip :=
    ⟨hschedule.noClaim, hschedule.ordered, by simpa using htip⟩
  have hready : Ready C (soloEvents C winner) winner := by
    change activeAt (soloEvents C winner) winner ∧
      bodyProjection C (soloEvents C winner) winner = C.probePlan winner
    refine ⟨?_, ?_⟩
    · change RaceEvent.activate winner ∈
        [RaceEvent.activate winner] ++
          (C.probePlan winner).map (RaceEvent.place winner)
      simp only [List.mem_append]
      exact Or.inl hactive
    · change bodyProjection C
          (RaceEvent.activate winner ::
            (C.probePlan winner).map (RaceEvent.place winner)) winner =
        C.probePlan winner
      rw [bodyProjection_activate_cons]
      exact bodyProjection_map_place_same C winner
        (C.probePlan winner) (fun placement hplacement =>
          C.body_away_center winner placement hplacement)
  have hclaim : S.CanAttach tip (C.claim winner).position
      (C.claim winner).tile :=
    hreverse hpre (Or.inr ⟨winner, hready, rfl⟩)
  let finish := S.attachState tip (C.claim winner).position
    (C.claim winner).tile hclaim
  refine ⟨tip, finish, htip, hvac, ?_, ?_⟩
  · exact htip.snoc S hclaim rfl
  · simp [finish, C.claim_position winner, Configuration.place_same]

/-! ## 8. False-terminal exclusion and conditional winner classification

At a pre-claim state, side zero either has an unfinished body and therefore an
enabled next body placement, or is ready and therefore has an enabled claim.
This local existence statement rules out terminality without asserting that
an arbitrary scheduler ever takes the enabled action.
-/

/-- No reachable order-respecting pre-claim history is terminal when the
reverse candidate implication holds. -/
theorem not_terminal_of_preClaimHistory {S : System d Label} (C : Spec S)
    (hreverse : PreClaimCandidatesReverse C)
    {events : List (RaceEvent (S := S))} {state : S.State}
    (side : Side) (hactive : activeAt events side)
    (hpre : PreClaimHistory C events state) : ¬ S.Terminal state := by
  intro hterminal
  have hnone := (S.terminal_iff_no_canAttach state).mp hterminal
  by_cases hready : Ready C events side
  · have hclaim : S.CanAttach state (C.claim side).position
        (C.claim side).tile :=
      hreverse hpre (Or.inr ⟨side, hready, rfl⟩)
    exact hnone (C.claim side).position (C.claim side).tile hclaim
  · rcases hpre.2.1 side with ⟨suffix, hsuffix⟩
    cases suffix with
    | nil =>
        exact hready (by
          change activeAt events side ∧
            bodyProjection C events side = C.probePlan side
          exact ⟨hactive, by simpa using hsuffix⟩)
    | cons placement trailing =>
        have hnext : BodyNext C events side placement := by
          refine ⟨?_, trailing, hsuffix.symm⟩
          apply C.body_away_center side placement
          rw [← hsuffix]
          exact List.mem_append_right _ List.mem_cons_self
        have henabled : S.CanAttach state placement.position placement.tile :=
          hreverse hpre (Or.inl ⟨side, hactive, hnext⟩)
        exact hnone placement.position placement.tile henabled

/-- Every terminal genuine run has a ready winner as its last event, and the
final raw state contains that winner's claim tile at the center.  Losing sides
remain only prefix-constrained.  The result is conditional on the exact
candidate and role-closure premises, never on fairness. -/
theorem terminal_placementRun_has_winner {S : System d Label} (C : Spec S)
    (hexact : VacantCandidatesExact C) (roles : RolePartition S)
    (hstatic : StaticDormant C roles)
    (hside : SideDormantAfterClaim C roles)
    {placements : List S.Placement}
    (hactivated : ∀ {events : List (RaceEvent (S := S))},
      placedValues events = placements → TraceShape C events →
        ∃ side, activeAt events side)
    {finish : S.State}
    (run : S.PlacementRun C.start placements finish)
    (hterminal : S.Terminal finish) :
    ∃ events pre winner,
      placedValues events = placements ∧
      events = pre ++ [claimEvent C winner] ∧
      NoClaim C pre ∧ Ordered C pre ∧ Ready C pre winner ∧
      finish.1 C.center = some (C.claim winner).tile := by
  rcases exists_traceShape_of_placementRun C hexact.1 roles hstatic hside run with
    ⟨events, hmap, hshape⟩
  rcases hshape with hpreShape |
      ⟨pre, winner, hevents, hnone, hordered, hready⟩
  · have run' : S.PlacementRun C.start
        (placedValues events) finish := by simpa [hmap] using run
    rcases hactivated hmap (Or.inl hpreShape) with ⟨side, hactive⟩
    exact (not_terminal_of_preClaimHistory C hexact.2
      side hactive ⟨hpreShape.1, hpreShape.2, run'⟩ hterminal).elim
  · have run' : S.PlacementRun C.start
        (placedValues events) finish := by simpa [hmap] using run
    have hmem : C.claim winner ∈ placedValues events := by
      rw [hevents]
      simp [claimEvent]
    have hcenter := run'.final_value_of_mem S hmem
    rw [C.claim_position winner] at hcenter
    exact ⟨events, pre, winner, hmap, hevents, hnone, hordered,
      hready, hcenter⟩

/-- Ordinary finite production inherits the same trace theorem after choosing
an explicit chronological witness. -/
theorem finiteProduces_has_trace {S : System d Label} (C : Spec S)
    (hforward : PreClaimCandidates C) (roles : RolePartition S)
    (hstatic : StaticDormant C roles)
    (hside : SideDormantAfterClaim C roles)
    {finish : S.State} (hprod : S.FiniteProduces C.start finish) :
    ∃ placements events,
      S.PlacementRun C.start placements finish ∧
      placedValues events = placements ∧ TraceShape C events := by
  rcases System.PlacementRun.exists_of_finiteProduces S hprod with
    ⟨placements, run⟩
  rcases exists_traceShape_of_placementRun C hforward roles hstatic hside run with
    ⟨events, hmap, hshape⟩
  exact ⟨placements, events, run, hmap, hshape⟩

end FourProbe
end Competition
end Gadgets
end Tile
