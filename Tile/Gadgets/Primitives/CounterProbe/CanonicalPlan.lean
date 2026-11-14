/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.CanonicalPlan
import Tile.Gadgets.Competition.SharedCenter

/-!
# Canonical plans: from local candidate exactness to universal run safety

This module is the *scheduler-free* half of the arbitrary-run safety argument
required by the source analysis §E. It contains no geometry, no glue, and no tile: every
statement below is about an arbitrary `Tile.ATAM.System`, a start state, and a
fixed list of placements called the **canonical plan**.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3
(paper p. 29) contains no run-safety statement of any kind; the decomposition
into a local candidate classifier plus a generic induction is reconstructed
here. Nothing is offered as an erratum against the paper.

No second transition system, scheduler, or terminality notion is introduced.
`PlacementRun`, `CanAttach`, `FiniteProduces` and `Produces` are the existing
aTAM semantics, used unchanged.

## The division of labour

* `ExactCanonicalCandidates` is the **local** obligation, and it is the only
  thing a concrete gadget has to prove. It is a bidirectional statement: at a
  state reached by exactly a prefix of the plan, a placement is enabled *if and
  only if* it is the syntactic next entry of the plan. It is a plain predicate,
  never a structure field, so no correctness conclusion is stored as data.
* `CanonicalNext` is the one-way projection of that predicate, and it is all
  the universal safety induction consumes.
* `PlacementRun.isPrefix_of_canonicalNext` is the **global** theorem: *every*
  genuine finite placement schedule from the start is a prefix of the plan.
  Its proof is an induction over a real `PlacementRun`; it quantifies over all
  schedules and assumes nothing about fairness.

## What is deliberately *not* proved

No theorem here says a run reaches the end of the plan. `exists_next_of_ne` is
a **local progress** fact — at a proper prefix the next entry is genuinely
enabled — and that is strictly weaker than liveness: an empty finite prefix is
a legal run, and an unfair omega schedule can starve an enabled event forever.
No fairness hypothesis appears anywhere in this file.

## The two-phase split demanded by the §E amendment

A probe's plan has two phases with different status. The pre-center
`probePlan` is what the probe builds on its own; the single `claim` placement
at the shared center is *optional* — it is legal, but it is also exactly the
step that the shared-center competition may award to a rival probe.

A canonical plan that stops at the pre-center tip therefore cannot classify
every unrestricted run, because one further placement is legal after it. The
statements below keep the two phases apart:

* the full isolated plan is `probePlan ++ [claim]`;
* `run_phase_dichotomy` says every run is *either* a prefix of `probePlan`
  (center not yet claimed) *or* literally the completed `probePlan ++ [claim]`;
* `claim_mem_iff_completed` says the claim placement occurs in a run exactly
  when the run is that completed list — so a post-claim run is never described
  as a prefix of the pre-claim list;
* `noAttach_after_complete` says the completed, isolated post-claim state is
  inert: it has no further counter successor at all.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace CanonicalPlan

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. Chronological determinacy of a fixed placement list -/

/-- A fixed start state and a fixed chronological placement list determine the
final system state. Legality witnesses are propositions and cannot change the
raw sequence of placements, so two runs over the same list agree. -/
theorem run_final_unique (S : System d Label)
    {start firstFinal secondFinal : S.State} {placements : List S.Placement}
    (first : S.PlacementRun start placements firstFinal)
    (second : S.PlacementRun start placements secondFinal) :
    firstFinal = secondFinal :=
  System.PlacementRun.final_unique S first second

/-! ## 2. The local classifiers -/

/-- **The one-way local classifier.** At every state reached by exactly a
prefix of the canonical plan, any genuine attachment is the next plan entry.
The existential suffix also expresses that a completed plan has no successor:
at `leading = plan` no `trailing` can exist.

This is a predicate on a system, a start state and a list — not a structure
field. Nothing here is stored as data. -/
abbrev CanonicalNext (S : System d Label) (start : S.State)
    (plan : List S.Placement) : Prop :=
  S.CanonicalNext start plan

/-- **The two-sided local classifier, and the obligation a concrete gadget
discharges.** It states both that every actual candidate is the syntactic next
plan entry, and that every syntactic next entry is genuinely enabled. At the
complete plan both sides are false for every placement, so the predicate also
encodes local termination of the isolated system.

The bidirectional form is deliberate: the one-way form alone is satisfied
vacuously by a system in which nothing whatsoever can attach. -/
abbrev ExactCanonicalCandidates (S : System d Label) (start : S.State)
    (plan : List S.Placement) : Prop :=
  S.ExactCanonicalCandidates start plan

/-- Forgetting the existence half of exact candidate equality leaves exactly
the premise the universal finite-run safety induction needs. -/
theorem ExactCanonicalCandidates.toCanonicalNext (S : System d Label)
    {start : S.State} {plan : List S.Placement}
    (hexact : ExactCanonicalCandidates S start plan) :
    CanonicalNext S start plan := by
  intro leading current hprefix run placement henabled
  exact (hexact leading current hprefix run placement).mp henabled

/-- **Local progress, not liveness.** At any *proper* canonical prefix the
syntactic next placement is genuinely enabled.

Read the quantifiers: this says a legal next step exists in that state. It does
**not** say that an arbitrary finite run takes it, and it does not say that an
omega schedule eventually takes it. No fairness is assumed or implied. -/
theorem ExactCanonicalCandidates.exists_next_of_ne (S : System d Label)
    {start current : S.State} {plan leading : List S.Placement}
    (hexact : ExactCanonicalCandidates S start plan)
    (hprefix : leading <+: plan) (hne : leading ≠ plan)
    (run : S.PlacementRun start leading current) :
    ∃ placement trailing,
      plan = leading ++ placement :: trailing ∧
        S.CanAttach current placement.position placement.tile := by
  rcases hprefix with ⟨suffix, hsuffix⟩
  cases suffix with
  | nil =>
      simp only [List.append_nil] at hsuffix
      exact (hne hsuffix).elim
  | cons placement trailing =>
      have hplan : plan = leading ++ placement :: trailing := hsuffix.symm
      exact ⟨placement, trailing, hplan,
        (hexact leading current ⟨placement :: trailing, hsuffix⟩ run
          placement).mpr ⟨trailing, hplan⟩⟩

/-- **The enabled placement at a canonical prefix is unique.** Uniqueness is
equality of the whole placement — lattice position *and* tile type — not merely
of positions, so this rules out a wrong tile at the right cell as well as a
right tile at the wrong cell. -/
theorem ExactCanonicalCandidates.unique_enabled (S : System d Label)
    {start current : S.State} {plan leading : List S.Placement}
    (hexact : ExactCanonicalCandidates S start plan)
    (hprefix : leading <+: plan)
    (run : S.PlacementRun start leading current)
    {first second : S.Placement}
    (hfirst : S.CanAttach current first.position first.tile)
    (hsecond : S.CanAttach current second.position second.tile) :
    first = second := by
  rcases (hexact leading current hprefix run first).mp hfirst with
    ⟨firstTrailing, hfirstPlan⟩
  rcases (hexact leading current hprefix run second).mp hsecond with
    ⟨secondTrailing, hsecondPlan⟩
  have hsuffix : first :: firstTrailing = second :: secondTrailing :=
    List.append_cancel_left (hfirstPlan.symm.trans hsecondPlan)
  exact (List.cons.inj hsuffix).1

/-! ## 3. The universal safety induction

This is the theorem the source analysis §E calls the hard induction: it quantifies over
*every* genuine finite placement schedule, with no restriction on the order in
which a scheduler offers events. -/

/-- **Universal canonical-prefix safety.** For every genuine `PlacementRun`
from the canonical start, the chronological list of placements is a prefix of
the canonical plan.

The proof is a real induction over the run, threading the already-verified
prefix through `PlacementRun.snoc`; it never inspects a schedule, never assumes
finiteness of the tile family, and never appeals to fairness. -/
theorem isPrefix_of_canonicalNext (S : System d Label)
    {start finish : S.State} {plan placements : List S.Placement}
    (hnext : CanonicalNext S start plan)
    (run : S.PlacementRun start placements finish) :
    placements <+: plan := by
  have helper : ∀ {current finish : S.State}
      (leading rest : List S.Placement),
      leading <+: plan →
        S.PlacementRun start leading current →
          S.PlacementRun current rest finish →
            leading ++ rest <+: plan := by
    intro current final leading rest hleading hpast hrest
    induction hrest generalizing leading with
    | nil => simpa using hleading
    | @cons before final placement tail enabled htail ih =>
        rcases hnext leading before hleading hpast placement enabled with
          ⟨trailing, hplan⟩
        have hleading' : leading ++ [placement] <+: plan := by
          refine ⟨trailing, ?_⟩
          simpa [List.append_assoc] using hplan.symm
        have hpast' : S.PlacementRun start (leading ++ [placement])
            (S.attachState before placement.position placement.tile enabled) :=
          hpast.snoc S enabled rfl
        have hresult := ih (leading ++ [placement]) hleading' hpast'
        simpa [List.append_assoc] using hresult
  simpa using helper [] placements (by simp) (System.PlacementRun.nil start) run

/-- The same safety statement at the public `FiniteProduces` level: every
finite production from the canonical start has a chronological witness whose
placements form a prefix of the plan. No scheduler is added to state it. -/
theorem exists_prefix_run_of_canonicalNext (S : System d Label)
    {start finish : S.State} {plan : List S.Placement}
    (hnext : CanonicalNext S start plan)
    (hproduces : S.FiniteProduces start finish) :
    ∃ placements, placements <+: plan ∧
      S.PlacementRun start placements finish := by
  rcases System.PlacementRun.exists_of_finiteProduces S hproduces with
    ⟨placements, run⟩
  exact ⟨placements, isPrefix_of_canonicalNext S hnext run, run⟩

/-- **The completed isolated plan is inert.** A run that has consumed the whole
canonical plan has no legal attachment left anywhere in the isolated inventory
— not merely none on the plan. -/
theorem noAttach_after_complete (S : System d Label)
    {start finish : S.State} {plan : List S.Placement}
    (hnext : CanonicalNext S start plan)
    (run : S.PlacementRun start plan finish) :
    ∀ placement : S.Placement,
      ¬S.CanAttach finish placement.position placement.tile := by
  intro placement henabled
  rcases hnext plan finish (by simp) run placement henabled with
    ⟨trailing, hplan⟩
  have hlength := congrArg List.length hplan
  simp at hlength

/-! ## 4. Confinement of occupied cells, finite and omega

The safety induction above is stated for finite runs. This section lifts its
*classification* half to finite-or-omega production, through the existing
finite-birth bridge of `Gadgets/Competition/SharedCenter.lean`. Nothing here
assumes that an omega result has finite support, and nothing invokes
fairness. -/

/-- **Every cell an arbitrary descendant occupies was planned.** If a position
is vacant at the canonical start and carries a tile in some finite-or-omega
descendant, then that exact `(position, tile)` pair is an entry of the
canonical plan.

The omega case goes through finite birth: an occupant of a pointwise-union
result already occurs at a finite stage, that stage is reached by a finite
prefix, and the finite classification applies there. -/
theorem mem_plan_of_produces (S : System d Label)
    {start finish : S.State} {plan : List S.Placement}
    (hnext : CanonicalNext S start plan)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hvac : start.1 p = none) (hprod : S.Produces start finish)
    (hfin : finish.1 p = some tile) :
    (⟨p, tile⟩ : S.Placement) ∈ plan := by
  obtain ⟨before, hbefore, hattach⟩ :=
    Competition.exists_canAttach_of_produces_center S hprod hvac hfin
  obtain ⟨leading, hleading, run⟩ :=
    exists_prefix_run_of_canonicalNext S hnext hbefore
  obtain ⟨trailing, hplan⟩ :=
    hnext leading before hleading run ⟨p, tile⟩ hattach
  rw [hplan]
  exact List.mem_append_right _ (List.mem_cons_self)

/-! ## 5. The two-phase split: pre-center plan versus the optional claim

Everything below assumes the full isolated plan factors as
`probePlan ++ [claim]`, where `probePlan` builds the probe up to and including
its pre-center tip and `claim` is the single placement at the shared center. -/

/-- **Phase dichotomy.** Every genuine run from the canonical start either
stays inside the pre-center phase — its placements are a prefix of `probePlan`
— or it is exactly the completed plan `probePlan ++ [claim]`.

This is the statement the §E amendment demands: a post-claim run is classified
as the completed list, never as a prefix of the pre-claim list. -/
theorem run_phase_dichotomy (S : System d Label)
    {start finish : S.State} {probePlan : List S.Placement}
    {claim : S.Placement} {placements : List S.Placement}
    (hnext : CanonicalNext S start (probePlan ++ [claim]))
    (run : S.PlacementRun start placements finish) :
    placements <+: probePlan ∨ placements = probePlan ++ [claim] := by
  rcases List.prefix_concat_iff.mp (isPrefix_of_canonicalNext S hnext run) with
    hfull | hpre
  · exact Or.inr hfull
  · exact Or.inl hpre

/-- **The claim step is taken exactly when the plan is complete.** Given that
the claim placement does not occur in the pre-center phase, a run contains it
if and only if that run is the whole plan.

The hypothesis `hfresh` is a genuine side condition on the layout — the center
must not be one of the pre-center cells — and it is discharged geometrically by
the probe layout, not assumed here. -/
theorem claim_mem_iff_completed (S : System d Label)
    {start finish : S.State} {probePlan : List S.Placement}
    {claim : S.Placement} {placements : List S.Placement}
    (hnext : CanonicalNext S start (probePlan ++ [claim]))
    (hfresh : claim ∉ probePlan)
    (run : S.PlacementRun start placements finish) :
    claim ∈ placements ↔ placements = probePlan ++ [claim] := by
  constructor
  · intro hmem
    rcases run_phase_dichotomy S hnext run with hpre | hfull
    · exact absurd (hpre.subset hmem) hfresh
    · exact hfull
  · rintro rfl
    exact List.mem_append_right _ List.mem_cons_self

/-- **No incomplete run places anything at the center cell.** In any genuine
run that is not the completed plan, no *entry of the placement list* sits at
the claim's position.

Read the conclusion exactly: this is a statement about the placement list, and
by itself it does **not** say the center is vacant, because a generic start
state is allowed to occupy that cell already. The raw-vacancy statement that
`Ready` and the shared-center kernel actually consume is
`center_vacant_of_pre_phase`, which takes the missing start hypothesis.

The `hpositions` hypothesis says the pre-center phase plans no placement at the
center; like `hfresh` above it is a geometric fact about the layout, discharged
there rather than assumed here. -/
theorem center_unplaced_of_incomplete (S : System d Label)
    {start finish : S.State} {probePlan : List S.Placement}
    {claim : S.Placement} {placements : List S.Placement}
    (hnext : CanonicalNext S start (probePlan ++ [claim]))
    (hpositions : ∀ q ∈ probePlan, q.position ≠ claim.position)
    (run : S.PlacementRun start placements finish)
    (hne : placements ≠ probePlan ++ [claim]) :
    ∀ q ∈ placements, q.position ≠ claim.position := by
  rcases run_phase_dichotomy S hnext run with hpre | hfull
  · exact fun q hq => hpositions q (hpre.subset hq)
  · exact absurd hfull hne

/-- **The center is genuinely vacant throughout the pre-center phase.** This is
the raw-configuration companion of `center_unplaced_of_incomplete`, and it is
the statement `Ready` and the shared-center kernel consume.

It needs the hypothesis the list-level statement lacks: the center must be
vacant at the canonical start. Given that, every occupant of the finish is
either inherited from the start or supplied by one of the run's placements
(`PlacementRun.start_value_or_exists_placement`), and both alternatives are
excluded at the center. -/
theorem center_vacant_of_pre_phase (S : System d Label)
    {start finish : S.State} {probePlan : List S.Placement}
    {claim : S.Placement} {placements : List S.Placement}
    (hstart : start.1 claim.position = none)
    (hpositions : ∀ q ∈ probePlan, q.position ≠ claim.position)
    (run : S.PlacementRun start placements finish)
    (hpre : placements <+: probePlan) :
    finish.1 claim.position = none := by
  cases hfin : finish.1 claim.position with
  | none => rfl
  | some tile =>
      rcases run.start_value_or_exists_placement S hfin with
        hinherited | ⟨q, hq, hposition, -⟩
      · rw [hstart] at hinherited
        exact absurd hinherited (by simp)
      · exact absurd hposition (hpositions q (hpre.subset hq))

/-- The same vacancy conclusion for any genuine run that has not completed the
plan; the pre-center phase hypothesis is recovered from the dichotomy instead
of being supplied. -/
theorem center_vacant_of_incomplete (S : System d Label)
    {start finish : S.State} {probePlan : List S.Placement}
    {claim : S.Placement} {placements : List S.Placement}
    (hnext : CanonicalNext S start (probePlan ++ [claim]))
    (hstart : start.1 claim.position = none)
    (hpositions : ∀ q ∈ probePlan, q.position ≠ claim.position)
    (run : S.PlacementRun start placements finish)
    (hne : placements ≠ probePlan ++ [claim]) :
    finish.1 claim.position = none := by
  rcases run_phase_dichotomy S hnext run with hpre | hfull
  · exact center_vacant_of_pre_phase S hstart hpositions run hpre
  · exact absurd hfull hne

/-- **Nothing survives the claim.** Once the isolated probe has taken the
center step, its own inventory offers no further placement anywhere: the
post-claim state has no counter successor. Together with
`run_phase_dichotomy` this closes the classification of unrestricted runs into
exactly two phases, with a genuine terminal at the end of the second. -/
theorem noAttach_after_claim (S : System d Label)
    {start finish : S.State} {probePlan : List S.Placement}
    {claim : S.Placement}
    (hnext : CanonicalNext S start (probePlan ++ [claim]))
    (run : S.PlacementRun start (probePlan ++ [claim]) finish) :
    ∀ placement : S.Placement,
      ¬S.CanAttach finish placement.position placement.tile :=
  noAttach_after_complete S hnext run

/-- **The pre-center phase has a unique end state.** Two runs that have both
completed exactly `probePlan` are in the same state, so "the ready state" is
well defined without choosing a schedule. -/
theorem ready_state_unique (S : System d Label)
    {start firstReady secondReady : S.State} {probePlan : List S.Placement}
    (first : S.PlacementRun start probePlan firstReady)
    (second : S.PlacementRun start probePlan secondReady) :
    firstReady = secondReady :=
  run_final_unique S first second

end CanonicalPlan
end CounterProbe
end Gadgets
end Tile
