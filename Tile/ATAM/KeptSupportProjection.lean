/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.CausalSandwich

@[expose] public section


/-!
# Geometric kept sets and the finite causal restriction

The causal projector of `Tile.ATAM.CausalProjection` retains an occurrence
set that is closed under a chosen support certificate and places the retained
core between the source and the realization (`CausalSandwich`).  Physical
constructions think in terms of **cells**, not occurrences: a kept set `K` of
positions, containing the source support, such that every placement at a kept
cell has an earlier kept support.  This file is the adapter.

* `PlacementRun.KeptSupportClosed`: every occurrence at a kept cell has a
  threshold-sufficient support parent (initial or strictly earlier) at a kept
  cell;
* `PlacementRun.KeptBondClosed`: the same with a final-state positive bond
  instead of a threshold edge — at temperature one the two agree;
* `PlacementRun.exists_restrictionCore_of_keptSupportClosed`: for a kept set
  between the source support and the realization support, a legal core with
  support exactly `K`, reachable from the source, below the realization, and
  from which the realization is still reachable.

The chronology is essential: a final positive bond to *some* kept neighbour is
not enough, because bonds are symmetric while attachment order is not.  The
support parent supplied by the hypothesis must be initial or strictly earlier.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

variable (S : System d Label) {source realization : S.State} {placements : List S.Placement}

/-- Every occurrence at a kept cell has a threshold-sufficient support parent at
a kept cell. -/
def KeptSupportClosed (_run : S.PlacementRun source placements realization)
    (K : Set (Geometry.Position d)) : Prop :=
  ∀ child : S.PlacementOccurrence placements, child.node.1 ∈ K →
    ∃ edge : S.CertifiedSupportEdge source placements child, edge.parent.node.1 ∈ K

/-- Every occurrence at a kept cell has an initial-or-earlier support parent at a
kept cell, positively bonded to it in the realization. -/
def KeptBondClosed (_run : S.PlacementRun source placements realization)
    (K : Set (Geometry.Position d)) : Prop :=
  ∀ child : S.PlacementOccurrence placements, child.node.1 ∈ K →
    ∃ parent : S.PlacementSupportParent source placements child, parent.node.1 ∈ K ∧
      Bonded S.glue.interactionLaw realization.1 parent.node.1 child.node.1

/-- The occurrences placed at kept cells. -/
noncomputable def keepIn (_run : S.PlacementRun source placements realization)
    (K : Set (Geometry.Position d)) : Finset (S.PlacementOccurrence placements) := by
  classical
  exact Finset.univ.filter fun child => child.node.1 ∈ K

theorem mem_keepIn_iff (run : S.PlacementRun source placements realization)
    (K : Set (Geometry.Position d)) (child : S.PlacementOccurrence placements) :
    child ∈ run.keepIn S K ↔ child.node.1 ∈ K := by
  classical
  simp [keepIn]

/-- Every support-parent node is present in the realization with its tile. -/
theorem supportParent_present (run : S.PlacementRun source placements realization)
    {child : S.PlacementOccurrence placements}
    (parent : S.PlacementSupportParent source placements child) :
    realization.1 parent.node.1 = some parent.node.2 := by
  cases parent with
  | initial node present => exact run.isSubconfiguration S _ _ present
  | prior occurrence _ =>
    exact run.final_value_of_mem S (List.get_mem _ _)

/-- Every occurrence is present in the realization with its tile. -/
theorem occurrence_present (run : S.PlacementRun source placements realization)
    (child : S.PlacementOccurrence placements) :
    realization.1 child.node.1 = some child.node.2 :=
  run.final_value_of_mem S (List.get_mem _ _)

/-- At temperature one a final positive bond to an earlier kept parent is a
threshold-sufficient support edge. -/
theorem KeptBondClosed.toKeptSupportClosed (htemperature : S.TemperatureOne)
    {run : S.PlacementRun source placements realization} {K : Set (Geometry.Position d)}
    (h : run.KeptBondClosed S K) : run.KeptSupportClosed S K := by
  intro child hchild
  obtain ⟨parent, hK, hbonded⟩ := h child hchild
  refine ⟨⟨parent, ?_⟩, hK⟩
  obtain ⟨e, he, hpos⟩ := PositiveRouteStep.of_bonded (run.supportParent_present S parent)
    (run.occurrence_present S child) hbonded
  refine ⟨e, he, ?_⟩
  change S.temperature = 1 at htemperature
  rw [htemperature]
  exact hpos

/-- **A stepwise chooser of kept parents closes a whole run.**

`KeptSupportClosed` speaks about chronological occurrences; a physical
construction argues one attachment at a time, against the state it sees.  This
lemma is the bridge.  Fix a class `Reach` of states closed under legal
attachment, and supply, for every `Reach` state lying below the realization and
every legal attachment at a kept cell out of it, one occupied kept neighbour
whose oriented bond to the arriving tile is positive.  The induction below packages that neighbour the way the
causal machinery wants it: as a cell already present in the run's own start
state, or as a strictly earlier occurrence of this same run.

Only the packaging is done here.  Nothing is assumed about how the neighbour is
chosen, and the choice may differ from state to state.
-/
theorem keptSupportClosed_of_stepwise {Reach : S.State → Prop}
    (htemperature : S.TemperatureOne) (K : Set (Geometry.Position d))
    (hreach : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)) (h : S.CanAttach before p t),
      Reach before → Reach (S.attachState before p t h))
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)),
      Reach before →
      Configuration.IsSubconfiguration before.1 realization.1 →
      S.CanAttach before p t → p ∈ K →
      ∃ (e : Geometry.Direction d) (u : TileType d (GluePort Label)),
        before.1 (Geometry.Position.translate e.step p) = some u ∧
          0 < bondStrength S.glue.interactionLaw t u e ∧
          Geometry.Position.translate e.step p ∈ K) :
    ∀ (start : S.State) (history : List S.Placement)
      (run : S.PlacementRun start history realization),
      Reach start → run.KeptSupportClosed S K := by
  intro start history
  induction history generalizing start with
  | nil =>
      intro _ _ child
      exact child.elim0
  | cons placement rest ih =>
      intro run hstart child hchild
      have hsub : Configuration.IsSubconfiguration start.1 realization.1 :=
        run.isSubconfiguration S
      cases run with
      | @cons _ _ _ _ enabled tail =>
        obtain ⟨i, hi⟩ := child
        cases i with
        | zero =>
            obtain ⟨e, u, hq, hbond, hqK⟩ :=
              hstep start placement.position placement.tile hstart hsub enabled hchild
            refine ⟨⟨PlacementSupportParent.initial
              (Geometry.Position.translate e.step placement.position, u) hq, ?_⟩, hqK⟩
            change ThresholdRouteStep S.temperature S.glue.interactionLaw
              (Geometry.Position.translate e.step placement.position, u)
              (placement.position, placement.tile)
            refine ⟨e, rfl, ?_⟩
            change S.temperature = 1 at htemperature
            rw [htemperature]
            exact hbond
        | succ i =>
            have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
            have hnext : Reach
                (S.attachState start placement.position placement.tile enabled) :=
              hreach start placement.position placement.tile enabled hstart
            obtain ⟨⟨parent, hthreshold⟩, hedge⟩ :=
              ih _ tail hnext (⟨i, hi'⟩ : S.PlacementOccurrence rest) hchild
            cases parent with
            | initial parentNode hpresent =>
                rw [S.attachState_val] at hpresent
                by_cases hposition : parentNode.1 = placement.position
                · rcases parentNode with ⟨parentPosition, parentTile⟩
                  simp only at hposition
                  subst parentPosition
                  simp only [Configuration.place_same] at hpresent
                  have htile : parentTile = placement.tile := Option.some.inj hpresent.symm
                  subst parentTile
                  exact ⟨⟨PlacementSupportParent.prior
                    (⟨0, by simp⟩ : S.PlacementOccurrence (placement :: rest))
                    (Nat.succ_pos i), hthreshold⟩, hedge⟩
                · have hstartParent : start.1 parentNode.1 = some parentNode.2 := by
                    simpa [Configuration.place_of_ne start.1 placement.tile hposition]
                      using hpresent
                  exact ⟨⟨PlacementSupportParent.initial parentNode hstartParent,
                    hthreshold⟩, hedge⟩
            | prior parentOccurrence hbefore =>
                exact ⟨⟨PlacementSupportParent.prior
                  ⟨parentOccurrence.1 + 1, by simp [parentOccurrence.2]⟩
                  (Nat.add_lt_add_right hbefore 1), hthreshold⟩, hedge⟩

open Classical in
/-- Kept occurrences use the supplied kept parent; the others use the ordinary
temperature-one support choice. -/
noncomputable def supportCertificate_of_keptSupportClosed
    (run : S.PlacementRun source placements realization) (htemperature : S.TemperatureOne)
    (K : Set (Geometry.Position d)) (hclosed : run.KeptSupportClosed S K) :
    S.PlacementSupportCertificate run where
  support := fun child =>
    if h : child.node.1 ∈ K then Classical.choose (hclosed child h)
    else (run.supportCertificate_of_temperatureOne S htemperature).support child

/-- The dependency certificate with no semantic edges. -/
noncomputable def dependencyCertificate_of_keptSupportClosed
    (run : S.PlacementRun source placements realization) (htemperature : S.TemperatureOne)
    (K : Set (Geometry.Position d)) (hclosed : run.KeptSupportClosed S K) :
    S.PlacementDependencyCertificate run where
  support := run.supportCertificate_of_keptSupportClosed S htemperature K hclosed
  SemanticPredecessor := fun _ _ => False
  semantic_before := fun h => h.elim

theorem keepIn_supportClosed (run : S.PlacementRun source placements realization)
    (htemperature : S.TemperatureOne) (K : Set (Geometry.Position d))
    (hclosed : run.KeptSupportClosed S K) :
    (run.dependencyCertificate_of_keptSupportClosed S htemperature K hclosed).SupportClosed
      (run.keepIn S K) := by
  classical
  intro parent child hsupport hchild
  rw [mem_keepIn_iff] at hchild ⊢
  unfold PlacementDependencyCertificate.SupportPredecessor at hsupport
  change ((run.supportCertificate_of_keptSupportClosed S htemperature K hclosed).support
    child).parent.occurrence? = some parent at hsupport
  unfold supportCertificate_of_keptSupportClosed at hsupport
  simp only [dif_pos hchild] at hsupport
  have hspec := Classical.choose_spec (hclosed child hchild)
  generalize Classical.choose (hclosed child hchild) = edge at hsupport hspec
  cases hparent : edge.parent with
  | initial node present =>
    rw [hparent] at hsupport
    simp [PlacementSupportParent.occurrence?] at hsupport
  | prior occurrence hbefore =>
    rw [hparent] at hsupport hspec
    simp only [PlacementSupportParent.occurrence?, Option.some.injEq] at hsupport
    subst hsupport
    exact hspec

/-- **Finite causal restriction.**  For a kept cell set between the source and
the realization supports with earlier kept supports, a legal core with support
exactly `K` sits between the source and the realization. -/
theorem exists_restrictionCore_of_keptSupportClosed (htemperature : S.TemperatureOne)
    (run : S.PlacementRun source placements realization) (K : Set (Geometry.Position d))
    (hsourceK : source.1.support ⊆ K) (hKrealization : K ⊆ realization.1.support)
    (hclosed : run.KeptSupportClosed S K) :
    ∃ core : S.State, S.FiniteProduces source core ∧
      Configuration.IsSubconfiguration core.1 realization.1 ∧ core.1.support = K ∧
        S.FiniteProduces core realization := by
  obtain ⟨sandwich⟩ := run.exists_finiteCausalSandwich_of_supportClosed S
    (run.dependencyCertificate_of_keptSupportClosed S htemperature K hclosed) (run.keepIn S K)
    (run.keepIn_supportClosed S htemperature K hclosed)
  refine ⟨sandwich.core, sandwich.sourceToCore, sandwich.belowRealization, ?_,
    sandwich.replayToRealization⟩
  rw [sandwich.retainedRun.support_eq S]
  ext p
  constructor
  · rintro (hs | ⟨pl, hpl, rfl⟩)
    · exact hsourceK hs
    · obtain ⟨occurrence, hkeep, rfl⟩ := (S.mem_retainedPlacements_iff).mp hpl
      exact (run.mem_keepIn_iff S K occurrence).mp hkeep
  · intro hK
    have hreal := hKrealization hK
    rw [run.support_eq S] at hreal
    rcases hreal with hs | ⟨pl, hpl, rfl⟩
    · exact Or.inl hs
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hpl
      refine Or.inr ⟨pl, ?_, rfl⟩
      refine (S.mem_retainedPlacements_iff).mpr ⟨i, ?_, hi⟩
      rw [run.mem_keepIn_iff]
      change (placements.get i).position ∈ K
      rw [hi]
      exact hK

/-- The same with the bond form of the hypothesis. -/
theorem exists_restrictionCore_of_keptBondClosed (htemperature : S.TemperatureOne)
    (run : S.PlacementRun source placements realization) (K : Set (Geometry.Position d))
    (hsourceK : source.1.support ⊆ K) (hKrealization : K ⊆ realization.1.support)
    (hclosed : run.KeptBondClosed S K) :
    ∃ core : S.State, S.FiniteProduces source core ∧
      Configuration.IsSubconfiguration core.1 realization.1 ∧ core.1.support = K ∧
        S.FiniteProduces core realization :=
  run.exists_restrictionCore_of_keptSupportClosed S htemperature K hsourceK hKrealization
    (hclosed.toKeptSupportClosed S htemperature)

end PlacementRun

/-- **Finite causal restriction from a finite production.**  The closure
hypothesis is required for the chronological history extracted from the
production. -/
theorem FiniteProduces.exists_restrictionCore (S : System d Label)
    (htemperature : S.TemperatureOne) {source realization : S.State}
    (hrun : S.FiniteProduces source realization) (K : Set (Geometry.Position d))
    (hsourceK : source.1.support ⊆ K) (hKrealization : K ⊆ realization.1.support)
    (hclosed : ∀ {placements : List S.Placement}
      (run : S.PlacementRun source placements realization), run.KeptSupportClosed S K) :
    ∃ core : S.State, S.FiniteProduces source core ∧
      Configuration.IsSubconfiguration core.1 realization.1 ∧ core.1.support = K ∧
        S.FiniteProduces core realization := by
  obtain ⟨placements, run⟩ := PlacementRun.exists_of_finiteProduces S hrun
  exact run.exists_restrictionCore_of_keptSupportClosed S htemperature K hsourceK
    hKrealization (hclosed run)

end System
end ATAM
end Tile

#print axioms Tile.ATAM.System.PlacementRun.KeptBondClosed.toKeptSupportClosed
#print axioms Tile.ATAM.System.PlacementRun.keepIn_supportClosed
#print axioms Tile.ATAM.System.PlacementRun.exists_restrictionCore_of_keptSupportClosed
#print axioms Tile.ATAM.System.FiniteProduces.exists_restrictionCore
