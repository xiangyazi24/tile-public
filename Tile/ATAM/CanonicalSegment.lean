/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.List.Infix
import Tile.ATAM.CanonicalPlan

/-!
# Composition of exact canonical plan segments

A closed candidate classifier cannot be used for an intermediate gadget: its
full prefix says that no placement remains, while a composable gadget must
expose one handoff.  This module introduces one open classifier.  Its owned
plan stops immediately before a named handoff placement, and its endpoint has
that placement as its unique candidate.

The second segment owns the handoff as its first placement.  Consequently a
composite list contains the seam exactly once, and open--open or open--closed
composition reduces to splitting an actual `PlacementRun` at the list join.
No scheduler, fairness condition, or second transition relation is used.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact candidates for an open segment.  Prefixes range only over `plan`,
but the candidate equation compares against `plan ++ [next]`.  Thus `next` is
the unique enabled placement at the full prefix, and this predicate says
nothing about the state after `next` is placed. -/
def ExactOpenCanonicalCandidates (S : System d Label) (start : S.State)
    (plan : List S.Placement) (next : S.Placement) : Prop :=
  ∀ (leading : List S.Placement) (current : S.State),
    leading <+: plan →
      S.PlacementRun start leading current →
        ∀ (placement : S.Placement),
          S.CanAttach current placement.position placement.tile ↔
            ∃ trailing,
              plan ++ [next] = leading ++ placement :: trailing

/-- A concrete execution of one placement list.  The endpoint is stored with
the genuine run that reaches it, rather than selected from an existential
proof when two segments are composed. -/
structure SegmentExecution (S : System d Label) (start : S.State)
    (plan : List S.Placement) where
  finish : S.State
  run : S.PlacementRun start plan finish

/-- A genuine open execution together with exact candidate classification up
to its handoff state. -/
structure OpenCanonicalSegment (S : System d Label) (start : S.State)
    (plan : List S.Placement) (next : S.Placement) where
  execution : SegmentExecution S start plan
  exact : S.ExactOpenCanonicalCandidates start plan next

/-- A genuine closed execution using the ordinary exact candidate predicate;
the state reached after `plan` has no further attachment. -/
structure ClosedCanonicalSegment (S : System d Label) (start : S.State)
    (plan : List S.Placement) where
  execution : SegmentExecution S start plan
  exact : S.ExactCanonicalCandidates start plan

namespace OpenCanonicalSegment

/-- The endpoint reached by the stored execution of an open segment. -/
abbrev finish {S : System d Label} {start : S.State}
    {plan : List S.Placement} {next : S.Placement}
    (segment : S.OpenCanonicalSegment start plan next) : S.State :=
  segment.execution.finish

/-- The genuine run stored by an open segment. -/
abbrev run {S : System d Label} {start : S.State}
    {plan : List S.Placement} {next : S.Placement}
    (segment : S.OpenCanonicalSegment start plan next) :
    S.PlacementRun start plan segment.finish :=
  segment.execution.run

end OpenCanonicalSegment

namespace ClosedCanonicalSegment

/-- The endpoint reached by the stored execution of a closed segment. -/
abbrev finish {S : System d Label} {start : S.State}
    {plan : List S.Placement}
    (segment : S.ClosedCanonicalSegment start plan) : S.State :=
  segment.execution.finish

/-- The genuine run stored by a closed segment. -/
abbrev run {S : System d Label} {start : S.State}
    {plan : List S.Placement}
    (segment : S.ClosedCanonicalSegment start plan) :
    S.PlacementRun start plan segment.finish :=
  segment.execution.run

end ClosedCanonicalSegment

/-- At the endpoint of an open segment, an arbitrary placement is enabled if
and only if it is the named handoff placement. -/
theorem ExactOpenCanonicalCandidates.finish_canAttach_iff
    {S : System d Label} {start finish : S.State}
    {plan : List S.Placement} {next placement : S.Placement}
    (exact : S.ExactOpenCanonicalCandidates start plan next)
    (run : S.PlacementRun start plan finish) :
    S.CanAttach finish placement.position placement.tile ↔ placement = next := by
  have endpoint := exact plan finish (by rfl) run placement
  constructor
  · intro enabled
    rcases endpoint.mp enabled with ⟨trailing, equality⟩
    have suffix : [next] = placement :: trailing :=
      List.append_cancel_left equality
    exact (List.cons.inj suffix).1.symm
  · intro equality
    subst placement
    apply endpoint.mpr
    exact ⟨[], by simp⟩

/-- The named handoff placement is genuinely enabled at the endpoint of an
open segment. -/
theorem OpenCanonicalSegment.next_enabled
    {S : System d Label} {start : S.State}
    {plan : List S.Placement} {next : S.Placement}
    (segment : S.OpenCanonicalSegment start plan next) :
    S.CanAttach segment.finish next.position next.tile :=
  (segment.exact.finish_canAttach_iff segment.run).2 rfl

/-- Every candidate at an open endpoint has the position and tile of the named
handoff. -/
theorem OpenCanonicalSegment.finish_candidate_unique
    {S : System d Label} {start : S.State}
    {plan : List S.Placement} {next : S.Placement}
    (segment : S.OpenCanonicalSegment start plan next)
    {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (enabled : S.CanAttach segment.finish position tile) :
    position = next.position ∧ tile = next.tile := by
  have equality : (⟨position, tile⟩ : S.Placement) = next :=
    (segment.exact.finish_canAttach_iff segment.run).1 enabled
  exact ⟨congrArg Placement.position equality,
    congrArg Placement.tile equality⟩

/-- Every syntactic prefix of an open segment has a genuine execution obtained
by splitting the segment's stored full run.  Hence the exact classifier is not
accepted merely because a prefix state is unreachable. -/
theorem OpenCanonicalSegment.exists_prefix_run
    {S : System d Label} {start : S.State}
    {plan : List S.Placement} {next : S.Placement}
    (segment : S.OpenCanonicalSegment start plan next)
    {leading : List S.Placement} (hprefix : leading <+: plan) :
    ∃ current : S.State, S.PlacementRun start leading current := by
  rcases hprefix with ⟨trailing, equality⟩
  have fullRun : S.PlacementRun start (leading ++ trailing) segment.finish := by
    simpa [equality] using segment.run
  rcases PlacementRun.splitAppend S leading trailing fullRun with
    ⟨current, run, -⟩
  exact ⟨current, run⟩

/-! ## List decompositions at a segment boundary -/

/-- A prefix of `left ++ right` either remains inside `left`, or contains all
of `left` followed by a prefix of `right`.  The boundary prefix belongs to both
descriptions, which is harmless because both local classifiers name the same
handoff there. -/
theorem prefix_append_cases {α : Type*}
    {leading left right : List α} (hprefix : leading <+: left ++ right) :
    leading <+: left ∨
      ∃ leadingRight,
        leading = left ++ leadingRight ∧ leadingRight <+: right := by
  induction left generalizing leading with
  | nil =>
      exact Or.inr ⟨leading, by simp, by simpa using hprefix⟩
  | cons head tail ih =>
      cases leading with
      | nil => exact Or.inl (by simp)
      | cons first rest =>
          rcases hprefix with ⟨suffix, equality⟩
          have headEquality : first = head := by
            simpa using congrArg List.head? equality
          subst first
          have tailPrefix : rest <+: tail ++ right := by
            exact ⟨suffix, (List.cons.inj equality).2⟩
          rcases ih tailPrefix with inside | ⟨leadingRight, hrest, hprefix⟩
          · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, inside⟩)
          · exact Or.inr ⟨leadingRight, by simp [hrest], hprefix⟩

/-- Extending a plan after one boundary placement does not change the
immediate next element seen by a prefix that is still inside the plan. -/
theorem next_extension_iff_of_prefix {α : Type*}
    {leading left : List α} (hprefix : leading <+: left)
    (boundary element : α) (rest : List α) :
    (∃ trailing, left ++ [boundary] = leading ++ element :: trailing) ↔
      ∃ trailing,
        left ++ (boundary :: rest) = leading ++ element :: trailing := by
  rcases hprefix with ⟨suffix, equality⟩
  subst left
  cases suffix <;> simp [List.append_assoc]

/-! ## Exact classifier composition -/

/-- Compose an open segment with a second open classifier whose plan begins
with the first segment's handoff.  The first handoff occurs exactly once in the
composite plan. -/
theorem ExactOpenCanonicalCandidates.append
    {S : System d Label} {start middle : S.State}
    {firstPlan secondTail : List S.Placement}
    {firstNext secondNext : S.Placement}
    (firstExact : S.ExactOpenCanonicalCandidates start firstPlan firstNext)
    (firstRun : S.PlacementRun start firstPlan middle)
    (secondExact : S.ExactOpenCanonicalCandidates middle
      (firstNext :: secondTail) secondNext) :
    S.ExactOpenCanonicalCandidates start
      (firstPlan ++ (firstNext :: secondTail)) secondNext := by
  intro leading current hprefix run placement
  rcases prefix_append_cases hprefix with inside | ⟨leadingRight, equality, rightPrefix⟩
  · have localEq := firstExact leading current inside run placement
    have extension := next_extension_iff_of_prefix inside firstNext placement
      (secondTail ++ [secondNext])
    simpa [List.append_assoc] using localEq.trans extension
  · subst leading
    rcases PlacementRun.splitAppend S firstPlan leadingRight run with
      ⟨actualMiddle, leftRun, rightRun⟩
    have middleEquality : actualMiddle = middle :=
      PlacementRun.final_unique S leftRun firstRun
    subst actualMiddle
    have localEq := secondExact leadingRight current rightPrefix rightRun placement
    constructor
    · intro enabled
      rcases localEq.mp enabled with ⟨trailing, hlocal⟩
      exact ⟨trailing, by
        simpa [List.append_assoc] using
          congrArg (fun list => firstPlan ++ list) hlocal⟩
    · rintro ⟨trailing, hglobal⟩
      apply localEq.mpr
      refine ⟨trailing, ?_⟩
      exact List.append_cancel_left (as := firstPlan)
        (by simpa [List.append_assoc] using hglobal)

/-- Compose an open segment with a closed classifier whose plan begins with
the open handoff.  The result is the ordinary closed exact-candidate predicate,
so all existing terminal and arbitrary-run consequences apply unchanged. -/
theorem ExactOpenCanonicalCandidates.appendExact
    {S : System d Label} {start middle : S.State}
    {firstPlan secondTail : List S.Placement} {firstNext : S.Placement}
    (firstExact : S.ExactOpenCanonicalCandidates start firstPlan firstNext)
    (firstRun : S.PlacementRun start firstPlan middle)
    (secondExact : S.ExactCanonicalCandidates middle
      (firstNext :: secondTail)) :
    S.ExactCanonicalCandidates start
      (firstPlan ++ (firstNext :: secondTail)) := by
  intro leading current hprefix run placement
  rcases prefix_append_cases hprefix with inside | ⟨leadingRight, equality, rightPrefix⟩
  · have localEq := firstExact leading current inside run placement
    have extension := next_extension_iff_of_prefix inside firstNext placement secondTail
    simpa [List.append_assoc] using localEq.trans extension
  · subst leading
    rcases PlacementRun.splitAppend S firstPlan leadingRight run with
      ⟨actualMiddle, leftRun, rightRun⟩
    have middleEquality : actualMiddle = middle :=
      PlacementRun.final_unique S leftRun firstRun
    subst actualMiddle
    have localEq := secondExact leadingRight current rightPrefix rightRun placement
    constructor
    · intro enabled
      rcases localEq.mp enabled with ⟨trailing, hlocal⟩
      exact ⟨trailing, by
        simpa [List.append_assoc] using
          congrArg (fun list => firstPlan ++ list) hlocal⟩
    · rintro ⟨trailing, hglobal⟩
      apply localEq.mpr
      refine ⟨trailing, ?_⟩
      exact List.append_cancel_left (as := firstPlan)
        (by simpa [List.append_assoc] using hglobal)

/-! ## Package-level composition -/

/-- Compose two open segment packages.  The second plan starts with the first
handoff, so the seam placement is owned by the second segment exactly once. -/
def OpenCanonicalSegment.append
    {S : System d Label} {start : S.State}
    {firstPlan secondTail : List S.Placement}
    {firstNext secondNext : S.Placement}
    (first : S.OpenCanonicalSegment start firstPlan firstNext)
    (second : S.OpenCanonicalSegment first.finish
      (firstNext :: secondTail) secondNext) :
    S.OpenCanonicalSegment start
      (firstPlan ++ (firstNext :: secondTail)) secondNext where
  execution :=
    ⟨second.finish, PlacementRun.append S first.run second.run⟩
  exact := first.exact.append first.run second.exact

/-- Compose an open segment package with the final closed segment.  The result
is a concrete complete run together with the ordinary closed candidate
equation. -/
def OpenCanonicalSegment.appendClosed
    {S : System d Label} {start : S.State}
    {firstPlan secondTail : List S.Placement} {firstNext : S.Placement}
    (first : S.OpenCanonicalSegment start firstPlan firstNext)
    (second : S.ClosedCanonicalSegment first.finish
      (firstNext :: secondTail)) :
    S.ClosedCanonicalSegment start
      (firstPlan ++ (firstNext :: secondTail)) where
  execution :=
    ⟨second.finish, PlacementRun.append S first.run second.run⟩
  exact := first.exact.appendExact first.run second.exact

end System
end ATAM
end Tile
