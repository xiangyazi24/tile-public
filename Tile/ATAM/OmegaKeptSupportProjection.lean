/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.OmegaCausalProjection
public import Tile.ATAM.KeptSupportProjection

@[expose] public section


/-!
# Geometric kept sets and the omega causal restriction

The omega analogue of `Tile.ATAM.KeptSupportProjection`: for a globally fixed
placement trace of an omega run and a kept cell set `K`, a kept occurrence
must have a threshold-sufficient initial-or-earlier support parent at a kept
cell (`OmegaPlacementTrace.KeptSupportClosed`).  The kept occurrences are the
ones placed at kept cells; a `K`-aware global support certificate makes that
predicate downward closed, and the coherent retained limit of
`OmegaCausalProjection` is then a legal core with support exactly `K`,
reachable from the start, below the omega limit, and from which the omega
limit is still reachable.  The broad wrapper `Produces.exists_restrictionCore`
covers finite-or-omega productions with one hypothesis per branch.

The parent is chosen once on the global clock, so it never changes between
finite prefixes; no fairness enters.
-/

namespace Tile
namespace ATAM
namespace System
namespace OmegaCausalProjection

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label} {start : S.State}
  {source : S.OmegaSequence start}

namespace OmegaPlacementTrace

/-- Every occurrence at a kept cell has a threshold-sufficient support parent at
a kept cell, chosen on the global clock. -/
def KeptSupportClosed (trace : OmegaPlacementTrace S source)
    (K : Set (Geometry.Position d)) : Prop :=
  ∀ child : ℕ, (trace.placement child).position ∈ K →
    ∃ edge : OmegaCertifiedSupportEdge trace child, edge.parent.node.1 ∈ K

/-- The occurrences placed at kept cells. -/
def keptCells (trace : OmegaPlacementTrace S source) (K : Set (Geometry.Position d)) :
    ℕ → Prop :=
  fun n => (trace.placement n).position ∈ K

theorem mem_retainedPlacements_iff (trace : OmegaPlacementTrace S source) (keep : ℕ → Prop)
    (n : ℕ) (placement : S.Placement) :
    placement ∈ OmegaCausalProjection.retainedPlacements trace keep n ↔
      ∃ i, i < n ∧ keep i ∧ trace.placement i = placement := by
  classical
  simp [OmegaCausalProjection.retainedPlacements, and_assoc]

/-- **Stage occupancy is source occupancy or an earlier selected placement.**

Pure history bookkeeping on the global clock: nothing appears at a stage that
was not either in the start state or written by one of the trace's own earlier
events.  This is the packaging the causal API asks for, and it is what lets a
one-step provenance argument -- which only ever sees the state in front of it --
be read as a statement about occurrences. -/
theorem stage_value_source_or_prior (trace : OmegaPlacementTrace S source) :
    ∀ (n : ℕ) {q : Geometry.Position d} {u : TileType d (GluePort Label)},
      (source.state n).1 q = some u →
        start.1 q = some u ∨
          ∃ j, j < n ∧ (trace.placement j).position = q ∧
            (trace.placement j).tile = u := by
  intro n
  induction n with
  | zero =>
      intro q u h
      rw [source.start] at h
      exact Or.inl h
  | succ n ih =>
      intro q u h
      rw [trace.state_succ n, S.attachState_val] at h
      by_cases hq : q = (trace.placement n).position
      · subst hq
        rw [Configuration.place_same] at h
        exact Or.inr ⟨n, Nat.lt_succ_self n, rfl, Option.some.inj h⟩
      · rw [Configuration.place_of_ne (source.state n).1 (trace.placement n).tile hq] at h
        rcases ih h with hsource | ⟨j, hj, hposition, htile⟩
        · exact Or.inl hsource
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hposition, htile⟩

/-- **A stepwise chooser of kept parents closes an omega trace.**

The omega companion of
`ATAM.System.PlacementRun.keptSupportClosed_of_stepwise`.  The hypothesis is the
same one-attachment-at-a-time statement; the parent is chosen against the stage
the attachment actually happened in, and `stage_value_source_or_prior` turns the
occupied cell it names into an initial node or a strictly earlier event of this
same trace.  The kept set is tested against the omega limit, which every stage
lies below. -/
theorem keptSupportClosed_of_stepwise (trace : OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne) (K : Set (Geometry.Position d))
    {Reach : S.State → Prop} (hstart : Reach start)
    (hreach : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)) (h : S.CanAttach before p t),
      Reach before → Reach (S.attachState before p t h))
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
        (t : TileType d (GluePort Label)),
      Reach before →
      Configuration.IsSubconfiguration before.1 (source.limitState S).1 →
      S.CanAttach before p t → p ∈ K →
      ∃ (e : Geometry.Direction d) (u : TileType d (GluePort Label)),
        before.1 (Geometry.Position.translate e.step p) = some u ∧
          0 < bondStrength S.glue.interactionLaw t u e ∧
          Geometry.Position.translate e.step p ∈ K) :
    trace.KeptSupportClosed K := by
  have hstage : ∀ n, Reach (source.state n) := by
    intro n
    induction n with
    | zero => rwa [source.start]
    | succ n ih =>
        rw [trace.state_succ n]
        exact hreach _ _ _ _ ih
  intro child hchild
  obtain ⟨e, u, hq, hbond, hqK⟩ :=
    hstep (source.state child) (trace.placement child).position
      (trace.placement child).tile (hstage child)
      (source.stage_le_limitRaw S child) (trace.enabled child) hchild
  have htemp : S.temperature = 1 := htemperature
  rcases trace.stage_value_source_or_prior child hq with hsource | ⟨j, hj, hposition, htile⟩
  · refine ⟨⟨OmegaSupportParent.initial
      (Geometry.Position.translate e.step (trace.placement child).position, u)
      hsource, ?_⟩, hqK⟩
    exact ⟨e, rfl, by rw [htemp]; exact hbond⟩
  · refine ⟨⟨OmegaSupportParent.prior j hj, ⟨e, hposition.symm, ?_⟩⟩, ?_⟩
    · rw [htemp]
      show (1 : ℕ) ≤ bondStrength S.glue.interactionLaw (trace.placement child).tile
        (trace.placement j).tile e
      rw [htile]
      exact hbond
    · change (trace.placement j).position ∈ K
      rw [hposition]
      exact hqK

end OmegaPlacementTrace

open Classical in
/-- Kept occurrences use the supplied kept parent; the others use the ordinary
temperature-one global support choice. -/
noncomputable def OmegaPlacementSupportCertificate.ofKeptSupportClosed
    (trace : OmegaPlacementTrace S source) (htemperature : S.TemperatureOne)
    (K : Set (Geometry.Position d)) (hclosed : trace.KeptSupportClosed K) :
    OmegaPlacementSupportCertificate trace where
  support child :=
    if h : (trace.placement child).position ∈ K then Classical.choose (hclosed child h)
    else (OmegaPlacementSupportCertificate.ofTemperatureOne trace htemperature).support child

/-- The dependency certificate with no semantic edges. -/
noncomputable def OmegaPlacementDependencyCertificate.ofKeptSupportClosed
    (trace : OmegaPlacementTrace S source) (htemperature : S.TemperatureOne)
    (K : Set (Geometry.Position d)) (hclosed : trace.KeptSupportClosed K) :
    OmegaPlacementDependencyCertificate trace where
  physical := OmegaPlacementSupportCertificate.ofKeptSupportClosed trace htemperature K hclosed
  SemanticPredecessor := fun _ _ => False
  semantic_before := fun h => h.elim

theorem keptCells_downwardClosed (trace : OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne) (K : Set (Geometry.Position d))
    (hclosed : trace.KeptSupportClosed K) :
    (OmegaPlacementDependencyCertificate.ofKeptSupportClosed trace htemperature K
      hclosed).DownwardClosed (trace.keptCells K) := by
  classical
  intro parent child hpred hchild
  rcases hpred with hsup | hfalse
  · change (trace.placement child).position ∈ K at hchild
    change (trace.placement parent).position ∈ K
    unfold OmegaPlacementDependencyCertificate.SupportPredecessor at hsup
    change ((OmegaPlacementSupportCertificate.ofKeptSupportClosed trace htemperature K
      hclosed).support child).parent.occurrence? = some parent at hsup
    unfold OmegaPlacementSupportCertificate.ofKeptSupportClosed at hsup
    simp only [dif_pos hchild] at hsup
    have hspec := Classical.choose_spec (hclosed child hchild)
    generalize Classical.choose (hclosed child hchild) = edge at hsup hspec
    cases hparent : edge.parent with
    | initial node present =>
      rw [hparent] at hsup
      simp [OmegaSupportParent.occurrence?] at hsup
    | prior occurrence hbefore =>
      rw [hparent] at hsup hspec
      simp only [OmegaSupportParent.occurrence?, Option.some.injEq] at hsup
      subst hsup
      exact hspec
  · exact hfalse.elim

/-- **Omega causal restriction.**  For a kept cell set between the start and
the omega-limit supports with earlier kept supports, a legal core with support
exactly `K` sits between the start and the omega limit. -/
theorem OmegaPlacementTrace.exists_restrictionCore_of_keptSupportClosed
    (htemperature : S.TemperatureOne) (trace : OmegaPlacementTrace S source)
    (K : Set (Geometry.Position d)) (hsourceK : start.1.support ⊆ K)
    (hKlimit : K ⊆ (source.limitState S).1.support) (hclosed : trace.KeptSupportClosed K) :
    ∃ core : S.State, S.Produces start core ∧
      Configuration.IsSubconfiguration core.1 (source.limitState S).1 ∧ core.1.support = K ∧
        S.Produces core (source.limitState S) := by
  classical
  let cert := OmegaPlacementDependencyCertificate.ofKeptSupportClosed trace htemperature K hclosed
  have hdc : cert.DownwardClosed (trace.keptCells K) :=
    keptCells_downwardClosed trace htemperature K hclosed
  let sandwich := omegaCausalSandwich trace cert (trace.keptCells K) hdc
    (realization := source.limitState S) rfl
  refine ⟨sandwich.core, sandwich.sourceToCore, sandwich.coreBelowRealization, ?_,
    sandwich.coreToRealization⟩
  change (retainedLimitState trace cert (trace.keptCells K) hdc).1.support = K
  rw [retainedLimitState_raw]
  change (retainedBlockChain trace cert (trace.keptCells K) hdc).toOmegaChain.limit.support = K
  rw [Configuration.OmegaChain.support_limit]
  ext p
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    change p ∈ (prefixCore trace cert (trace.keptCells K) hdc n).1.support at hn
    rw [(prefixCore_retainedRun trace cert _ hdc n).support_eq S] at hn
    rcases hn with hs | ⟨pl, hpl, rfl⟩
    · exact hsourceK hs
    · obtain ⟨i, -, hi, rfl⟩ := (trace.mem_retainedPlacements_iff _ n pl).mp hpl
      exact hi
  · intro hK
    have hlimit := hKlimit hK
    change p ∈ (source.toOmegaChain S).limit.support at hlimit
    rw [Configuration.OmegaChain.support_limit] at hlimit
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hlimit
    change p ∈ (source.state n).1.support at hn
    rw [(trace.prefixRun n).support_eq S] at hn
    rcases hn with hs | ⟨pl, hpl, rfl⟩
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change p ∈ (prefixCore trace cert (trace.keptCells K) hdc 0).1.support
      rw [prefixCore_zero]
      exact hs
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hpl
      refine Set.mem_iUnion.mpr ⟨i.1 + 1, ?_⟩
      change pl.position ∈ (prefixCore trace cert (trace.keptCells K) hdc (i.1 + 1)).1.support
      rw [(prefixCore_retainedRun trace cert _ hdc (i.1 + 1)).support_eq S]
      refine Or.inr ⟨pl, ?_, rfl⟩
      have hkeep : trace.keptCells K i.1 := by
        change (trace.placement i.1).position ∈ K
        rw [hi]
        exact hK
      rw [OmegaCausalProjection.retainedPlacements_succ_of_keep trace _ i.1 hkeep, ← hi]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- **Broad causal restriction.**  Finite-or-omega productions, with the
kept-support hypothesis stated for the extracted chronological history of the
respective branch. -/
theorem Produces.exists_restrictionCore (S : System d Label) (htemperature : S.TemperatureOne)
    {source realization : S.State} (h : S.Produces source realization)
    (K : Set (Geometry.Position d)) (hsourceK : source.1.support ⊆ K)
    (hKrealization : K ⊆ realization.1.support)
    (hfinite : ∀ {placements : List S.Placement}
      (run : S.PlacementRun source placements realization), run.KeptSupportClosed S K)
    (homega : ∀ (run : S.OmegaSequence source) (trace : OmegaPlacementTrace S run),
      run.limitState S = realization → trace.KeptSupportClosed K) :
    ∃ core : S.State, S.Produces source core ∧
      Configuration.IsSubconfiguration core.1 realization.1 ∧ core.1.support = K ∧
        S.Produces core realization := by
  rcases h with hfin | ⟨run, hres⟩
  · obtain ⟨core, h1, h2, h3, h4⟩ := FiniteProduces.exists_restrictionCore S htemperature hfin K
      hsourceK hKrealization hfinite
    exact ⟨core, FiniteProduces.toProduces S h1, h2, h3, FiniteProduces.toProduces S h4⟩
  · subst hres
    exact (OmegaPlacementTrace.ofOmega run).exists_restrictionCore_of_keptSupportClosed
      htemperature K hsourceK hKrealization (homega run _ rfl)

end OmegaCausalProjection
end System
end ATAM
end Tile

namespace Tile.ATAM.System.OmegaCausalProjection
#print axioms keptCells_downwardClosed
#print axioms OmegaPlacementTrace.exists_restrictionCore_of_keptSupportClosed
#print axioms Produces.exists_restrictionCore
end Tile.ATAM.System.OmegaCausalProjection
