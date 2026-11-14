/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.BFreeWitness
import Tile.MW17.Lemmas.AmbientReplay
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
WholeMismatchSeparator: Whole unlike set of a genuine full-typed source escape word
is a collective seed-to-root separator in the COMPLETE original
positive binding graph of the original finite-produced gamma.

The source fence is explicitly universal over ALL seed-produced source
states. No extra semantics, modified seed, inventory, or glue law.

CoreBFreeWitnessR2 supplies genuine B-free source reconstruction.
AmbientReplayR2 supplies exact vacant births / equal complete-type skips.
These are previously remotely checked auxiliary imports; this
new file awaits its own remote kernel check.
-/

namespace MW17
namespace WholeMismatchSeparator

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v
variable {Label : Type v} [DecidableEq Label]

/-- ALL unlike intersections of a fixed requested tail with the WHOLE
    initial gamma, including collisions later than the first stopping
    request. The test is equality of COMPLETE original tile types. -/
noncomputable def wholeUnlikePositions
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) : Finset Pos := by
  classical
  exact
    (tail.toFinset.filter
      (fun w => ∃ old, gamma.1 w.1 = some old ∧ old ≠ w.2)).image Prod.fst

/-- Membership is exactly an old, different FULL-type resident
    at one of the actual requested tail positions. -/
theorem mem_wholeUnlikePositions_iff
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) (p : Pos) :
    p ∈ wholeUnlikePositions S gamma tail ↔
      ∃ w ∈ tail, w.1 = p ∧
        ∃ old, gamma.1 p = some old ∧ old ≠ w.2 := by
  classical
  simp only [wholeUnlikePositions, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨w, ⟨hw, old, hvalue, hne⟩, rfl⟩
    exact ⟨w, hw, rfl, old, hvalue, hne⟩
  · rintro ⟨w, hw, rfl, old, hvalue, hne⟩
    exact ⟨w, ⟨hw, old, hvalue, hne⟩, rfl⟩

/-- Every B vertex really was occupied in the original whole gamma.
    Finiteness is structural: B is a Finset of an image of a finite list. -/
theorem wholeUnlike_old_resident
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) {p : Pos}
    (hp : p ∈ wholeUnlikePositions S gamma tail) :
    ∃ old, gamma.1 p = some old := by
  obtain ⟨_, _, _, old, hvalue, _⟩ :=
    (mem_wholeUnlikePositions_iff S gamma tail p).mp hp
  exact ⟨old, hvalue⟩

theorem wholeUnlike_subset_gamma_support
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) :
    ∀ p ∈ wholeUnlikePositions S gamma tail,
      p ∈ gamma.1.support := by
  intro p hp
  obtain ⟨old, hold⟩ :=
    wholeUnlike_old_resident S gamma tail hp
  change gamma.1 p ≠ none
  rw [hold]
  simp

/-- Because the parent-plus-tail physical footprint is simple, the
    advertised parent is NOT among requested positions, hence not in B.
    No assumption about disjointness between gamma and the tail. -/
theorem root_not_mem_wholeUnlike
    (S : System 2 Label) (gamma : S.State)
    (root : PTile Label) (tail : List (PTile Label))
    (hnodup : ((root :: tail).map Prod.fst).Nodup) :
    root.1 ∉ wholeUnlikePositions S gamma tail := by
  have hhead : (root.1 :: tail.map Prod.fst).Nodup := by
    simpa only [List.map_cons] using hnodup
  have hnot : root.1 ∉ tail.map Prod.fst :=
    (List.nodup_cons.mp hhead).1
  intro hbad
  obtain ⟨w, hw, hpos, _, _, _⟩ :=
    (mem_wholeUnlikePositions_iff S gamma tail root.1).mp hbad
  exact hnot (List.mem_map.mpr ⟨w, hw, hpos⟩)

/-- A stronger convenient source-level condition (every requested cell
    seed-vacant) implies that ALL B sites avoid the ENTIRE original seed.
    The main separator below needs only the weaker B-specific property. -/
theorem wholeUnlike_seed_avoid_of_tail_seed_fresh
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label))
    (hseedFresh : ∀ w ∈ tail, S.seed w.1 = none) :
    ∀ p ∈ wholeUnlikePositions S gamma tail,
      S.seed p = none := by
  intro p hp
  obtain ⟨w, hw, hpos, _, _, _⟩ :=
    (mem_wholeUnlikePositions_iff S gamma tail p).mp hp
  rw [← hpos]
  exact hseedFresh w hw

/-- Adding a full-type old mismatch at a known tail request inserts that
    position into the ENTIRE mismatch set. This is used contrapositively
    against the B-free reconstructed source state. -/
theorem mem_wholeUnlike_of_old_ne
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label))
    (w : PTile Label) (hw : w ∈ tail)
    (old : TileType 2 (GluePort Label))
    (hold : gamma.1 w.1 = some old)
    (hne : old ≠ w.2) :
    w.1 ∈ wholeUnlikePositions S gamma tail :=
  (mem_wholeUnlikePositions_iff S gamma tail w.1).mpr
    ⟨w, hw, rfl, old, hold, hne⟩

/-- The COMPLETE original positive-bond graph on gamma, with precisely
    the entire unlike set removed, does not connect any old seed tile to
    the fixed true full-typed root of a positive fence-escaping tail.

The global fence quantifies over EVERY source-producible state, not just
gamma. Its proof from the unchanged Core is a separate APPLICATION.
There is no assumption of nonreachability and no assumption that
individual B vertices are articulation points. -/
theorem whole_unlike_separates_escape_root
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (M : ℤ)
    (hsourceFence :
      ∀ state : S.State, S.Producible state →
        ∀ p : Pos, state.1 p ≠ none → p 0 ≤ M)
    (hescape : ∃ endpoint ∈ tail, M < endpoint.1 0)
    (hseedAvoid :
      ∀ p ∈ wholeUnlikePositions S gamma tail,
        S.seed p = none) :
    root.1 ∉ wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (wholeUnlikePositions S gamma tail) root.1 := by
  constructor
  · exact root_not_mem_wholeUnlike S gamma root tail hnodup
  · intro hreach
    have htyped :
        ∀ w ∈ ([root] : List (PTile Label)),
          gamma.1 w.1 = some w.2 := by
      intro w hw
      have heq : w = root := by simpa using hw
      subst w
      exact hroot
    have hreaches :
        ∀ w ∈ ([root] : List (PTile Label)),
          BFreeSeedReachable S gamma
            (wholeUnlikePositions S gamma tail) w.1 := by
      intro w hw
      have heq : w = root := by simpa using hw
      subst w
      exact hreach

    -- Actual finite source reconstruction FROM THE ENTIRE ORIGINAL SEED,
    -- retaining the specified old full-typed root, and avoiding ALL B.
    obtain ⟨kappa, hkappa, hkceil, htargets⟩ :=
      finite_BFree_witness_core S htemp gamma
        (wholeUnlikePositions S gamma tail)
        hgamma hseedAvoid [root] htyped hreaches
    have hkroot : kappa.1 root.1 = some root.2 :=
      htargets root (by simp)

    -- Crucial all-request compatibility argument. The imported B-free
    -- ceiling is a private implementation detail of CoreBFreeWitnessR2.
    -- We use its DEFINITIONAL raw value (if position belongs to B, none,
    -- otherwise original gamma value), not a new source model.
    have hcompatible :
        ∀ w ∈ tail, ∀ old,
          kappa.1 w.1 = some old → old = w.2 := by
      intro w hw old hcurrent
      have hceiling := hkceil w.1 old hcurrent
      change
        (if w.1 ∈ wholeUnlikePositions S gamma tail
          then none else gamma.1 w.1) = some old at hceiling
      by_cases hbad : w.1 ∈ wholeUnlikePositions S gamma tail
      · simp [hbad] at hceiling
      · have hgammaVal : gamma.1 w.1 = some old := by
          simpa only [if_neg hbad] using hceiling
        by_contra hne
        exact hbad
          (mem_wholeUnlike_of_old_ne S gamma tail
            w hw old hgammaVal hne)

    -- Real legal one-bond vacant births + exact complete-type skips.
    -- The simple footprint includes the ACTUAL ROOT, not an imagined
    -- predecessor in the B-free reconstructed assembly.
    obtain ⟨finish, hrun, _hraw, hplaced, _, _⟩ :=
      ambient_replay_if_compatible S htemp kappa root tail
        hkroot hchain hnodup hinventory hcompatible
    have hfromWholeSeed : S.FiniteProduces S.seedState finish :=
      hkappa.trans hrun
    have hfinishProd : S.Producible finish :=
      Or.inl hfromWholeSeed

    obtain ⟨endpoint, hendpoint, hxOutside⟩ := hescape
    have hendpointValue : finish.1 endpoint.1 = some endpoint.2 :=
      hplaced endpoint hendpoint
    have hendpointOcc : finish.1 endpoint.1 ≠ none := by
      rw [hendpointValue]
      simp

    -- This forbidden occupied physical source position is a REAL
    -- produced resident. The global source fence rules it out.
    have hinside :=
      hsourceFence finish hfinishProd endpoint.1 hendpointOcc
    exact (not_le_of_gt hxOutside) hinside

/-- Same collective separator with NO independently supplied B-specific
    seed freshness: every requested tail site is absent from the WHOLE
    original seed, so the exact required B-seed exclusion follows. -/
theorem whole_unlike_separates_escape_root_of_seed_fresh
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (M : ℤ)
    (hsourceFence :
      ∀ state : S.State, S.Producible state →
        ∀ p : Pos, state.1 p ≠ none → p 0 ≤ M)
    (hescape : ∃ endpoint ∈ tail, M < endpoint.1 0)
    (hseedFresh : ∀ w ∈ tail, S.seed w.1 = none) :
    root.1 ∉ wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (wholeUnlikePositions S gamma tail) root.1 := by
  exact whole_unlike_separates_escape_root S htemp gamma hgamma
    root tail hroot hchain hnodup hinventory
    M hsourceFence hescape
    (wholeUnlike_seed_avoid_of_tail_seed_fresh
      S gamma tail hseedFresh)

end WholeMismatchSeparator
end MW17

#print axioms MW17.WholeMismatchSeparator.mem_wholeUnlikePositions_iff
#print axioms MW17.WholeMismatchSeparator.wholeUnlike_old_resident
#print axioms MW17.WholeMismatchSeparator.wholeUnlike_subset_gamma_support
#print axioms MW17.WholeMismatchSeparator.root_not_mem_wholeUnlike
#print axioms MW17.WholeMismatchSeparator.wholeUnlike_seed_avoid_of_tail_seed_fresh
#print axioms MW17.WholeMismatchSeparator.mem_wholeUnlike_of_old_ne
#print axioms MW17.WholeMismatchSeparator.whole_unlike_separates_escape_root
#print axioms MW17.WholeMismatchSeparator.whole_unlike_separates_escape_root_of_seed_fresh
