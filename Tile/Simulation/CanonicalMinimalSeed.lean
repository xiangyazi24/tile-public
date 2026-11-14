/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalReseed
public import Tile.ATAM.FiniteWindow
public import Tile.ATAM.Replay
public import Mathlib.Data.Finset.Card

@[expose] public section


/-!
# Minimum finite realizations are canonical

A minimum-cardinality finite realization in a fixed finite envelope belongs
to every supplied cofinal canonical-fiber family. The canonical core below it
has finite support, so the finite-window lemma makes that core itself finitely
producible. Minimality then identifies the core with the selected realization.

No clean-mapping hypothesis is needed. Clean mapping may be used by a later
search construction to prove that its bounded search has a realization.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace CanonicalMinimalSeed

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- A cardinality-minimal finite realization inside a finite envelope is a
member of the supplied canonical fiber. -/
theorem minimal_realization_mem
    (fibers : CanonicalFiberFamily R slice simulator target)
    {alpha : target.State} (halpha : target.Producible alpha)
    {G : simulator.State}
    (hG : simulator.FiniteProduces simulator.seedState G)
    (hdecode : R.represented slice G.1 = alpha.1)
    (E F : Finset (Geometry.Position simulatorDim))
    (hsupport :
      G.1.support = (F : Set (Geometry.Position simulatorDim)))
    (hFE : F ⊆ E)
    (hmin :
      ∀ (H : simulator.State)
        (K : Finset (Geometry.Position simulatorDim)),
        simulator.FiniteProduces simulator.seedState H →
        R.represented slice H.1 = alpha.1 →
        H.1.support = (K : Set (Geometry.Position simulatorDim)) →
        K ⊆ E →
        F.card ≤ K.card) :
    G ∈ fibers.reps alpha := by
  classical
  -- Cofinality provides a canonical core that grows to the chosen result.
  rcases fibers.cofinal halpha (hG.toProduces simulator) hdecode with
    ⟨H, hHmem, hHG⟩
  rcases fibers.typed halpha H hHmem with ⟨hHprod, hHdecode⟩
  have hsub : Configuration.IsSubconfiguration H.1 G.1 :=
    hHG.isSubconfiguration simulator
  -- Extract the core's exact support without an extra finiteness premise.
  let K : Finset (Geometry.Position simulatorDim) :=
    F.filter (fun p => p ∈ H.1.support)
  have hKF : K ⊆ F := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hKsupport :
      H.1.support = (K : Set (Geometry.Position simulatorDim)) := by
    ext p
    simp only [Finset.mem_coe, K, Finset.mem_filter]
    constructor
    · intro hp
      have hpG : p ∈ G.1.support := hsub.support_mono hp
      rw [hsupport] at hpG
      exact ⟨hpG, hp⟩
    · exact fun hp => hp.2
  -- A finite window containing the entire support recovers the exact core.
  have hHfinite : simulator.FiniteProduces simulator.seedState H := by
    rcases simulator.finite_window K hHprod with
      ⟨fin, hfin, hfinSub, hagree⟩
    have hfinEq : fin = H := by
      apply Subtype.ext
      apply hfinSub.antisymm
      intro p tile htile
      have hpH : p ∈ H.1.support := by
        simp only [Configuration.mem_support, htile, ne_eq,
          reduceCtorEq, not_false_eq_true]
      have hpK : p ∈ K := by
        rw [hKsupport] at hpH
        exact hpH
      exact (hagree p hpK).trans htile
    rw [hfinEq] at hfin
    exact hfin
  -- Minimality and containment force equality of the finite supports.
  have hK_eq : K = F :=
    Finset.eq_of_subset_of_card_le hKF
      (hmin H K hHfinite hHdecode hKsupport (hKF.trans hFE))
  have hGH : Configuration.IsSubconfiguration G.1 H.1 := by
    intro p tile htile
    have hpG : p ∈ G.1.support := by
      simp only [Configuration.mem_support, htile, ne_eq,
        reduceCtorEq, not_false_eq_true]
    have hpH : p ∈ H.1.support := by
      rw [hKsupport, hK_eq, ← hsupport]
      exact hpG
    cases hHp : H.1 p with
    | none => exact (hpH hHp).elim
    | some value =>
        have hvalue : value = tile :=
          Configuration.value_unique (hsub p value hHp) htile
        exact congrArg some hvalue
  have hH_eq : H = G := Subtype.ext (hsub.antisymm hGH)
  rw [hH_eq] at hHmem
  exact hHmem

#print axioms minimal_realization_mem

/-- The corresponding hereditary tail basis, obtained from the same family's
reseeding invariant at the literal minimum selected by the search. -/
def tailBasis
    (fibers : CanonicalFiberFamily R slice simulator target)
    (invariant : CanonicalReseedInvariant R slice simulator target fibers)
    {alpha : target.State} (halpha : target.Producible alpha)
    {G : simulator.State}
    (hG : simulator.FiniteProduces simulator.seedState G)
    (hdecode : R.represented slice G.1 = alpha.1)
    (E F : Finset (Geometry.Position simulatorDim))
    (hsupport :
      G.1.support = (F : Set (Geometry.Position simulatorDim)))
    (hFE : F ⊆ E)
    (hmin :
      ∀ (H : simulator.State)
        (K : Finset (Geometry.Position simulatorDim)),
        simulator.FiniteProduces simulator.seedState H →
        R.represented slice H.1 = alpha.1 →
        H.1.support = (K : Set (Geometry.Position simulatorDim)) →
        K ⊆ E →
        F.card ≤ K.card) :
    CanonicalTailBasis R slice simulator target alpha G :=
  invariant.tailBasis halpha
    (minimal_realization_mem fibers halpha hG hdecode
      E F hsupport hFE hmin)

#print axioms tailBasis

end CanonicalMinimalSeed
end Simulation
end Tile
