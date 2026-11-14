/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.Fin.VecNotation
public import Tile.ATAM.Terminal
public import Tile.Movies.Splice

@[expose] public section


/-!
# A translated-seed counterexample to the printed second window splice

The published Window Movie Lemma (SODA 2014, Lemma 3.1, proceedings p. 759;
Lemma 3.3 in the longer authors' version) states its second hybrid after
translating the seed-side component of the second source assembly into the
first window's coordinate frame.  Producibility in a tile assembly system is
anchored at one fixed seed, so such a global translation is not sound.

This file records the smallest counterexample.  The system has one blank tile,
one seed cell, and no possible attachment.  Both source histories are the
reflexive seed history and hence have equal empty window movies.  Translating
the seed-side component nevertheless moves the only tile away from the
required seed coordinate, so the printed second hybrid is not producible.

The corrected theorem keeps each hybrid in the natural coordinate frame of
its retained seed-side source.  `finiteWindowMovieLemma` and its omega
extensions use precisely that formulation.
-/

namespace Tile
namespace Movies
namespace Counterexamples
namespace TranslatedSeed

open ATAM

/-! ## The terminal one-tile system -/

/-- The sole glue label is immaterial because every tile face is blank. -/
abbrev Label := Unit

/-- Arbitrary standard glue physics; no face carries the label. -/
def gluePhysics : GluePhysics Label where
  strength := fun _ => 1

/-- The only tile type has a blank port on every face. -/
def blankTile : TileType 2 (GluePort Label) := fun _ => none

/-- The fixed seed coordinate. -/
def origin : Geometry.Position 2 := ![0, 0]

/-- Translation separating the two congruent windows. -/
def shift : Geometry.Position 2 := ![2, 0]

/-- The singleton anchored seed. -/
def rawSeed : RawAssembly 2 (GluePort Label) := fun p =>
  if p = origin then some blankTile else none

/-- The seed places the blank tile at its anchored coordinate. -/
@[simp]
theorem rawSeed_origin : rawSeed origin = some blankTile := by
  simp [rawSeed]

/-- Every coordinate other than the anchor is empty in the seed. -/
theorem rawSeed_of_ne {p : Geometry.Position 2} (h : p ≠ origin) :
    rawSeed p = none := by
  simp [rawSeed, h]

/-- The seed support is exactly the anchored singleton. -/
theorem rawSeed_support : rawSeed.support = {origin} := by
  ext p
  simp [Configuration.support, rawSeed]

/-- A singleton support is a connected nonempty grid assembly. -/
theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  rw [IsAssembly, rawSeed_support]
  constructor
  · exact Set.singleton_nonempty origin
  · intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl

/-- A singleton is binding-connected, independently of its blank faces. -/
theorem rawSeed_bindingConnected :
    BindingConnected gluePhysics.interactionLaw rawSeed := by
  rw [BindingConnected, rawSeed_support]
  intro p hp q hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  exact Relation.ReflTransGen.refl

/-- The singleton seed is stable at temperature one. -/
theorem rawSeed_stable : Stable 1 gluePhysics.interactionLaw rawSeed :=
  stable_one_of_bindingConnected rawSeed_bindingConnected

/-- The fixed one-tile inventory. -/
def tileSet : Finset (TileType 2 (GluePort Label)) := {blankTile}

/-- Every occupied seed tile belongs to the singleton inventory. -/
theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro p tile hp
  by_cases h : p = origin
  · subst p
    rw [rawSeed_origin] at hp
    have : tile = blankTile := Option.some.inj hp.symm
    simp [tileSet, this]
  · rw [rawSeed_of_ne h] at hp
    contradiction

/-- The anchored temperature-one system used by the counterexample. -/
def system : System 2 Label where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [rawSeed_support]
    exact Set.finite_singleton origin
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := rawSeed_stable

/-- A blank candidate receives zero attachment strength in every state. -/
theorem attachmentStrength_blank (state : system.State)
    (p : Geometry.Position 2) :
    attachmentStrength system.glue.interactionLaw state.1 p blankTile = 0 := by
  unfold attachmentStrength
  apply Finset.sum_eq_zero
  intro direction _
  unfold contribution
  cases state.1 (Geometry.Position.translate direction.step p) <;>
    simp [bondStrength, blankTile, system, gluePhysics,
      GluePhysics.interactionLaw]

/-- No inventory tile can attach to any legal state of the system. -/
theorem not_canAttach (state : system.State) (p : Geometry.Position 2)
    (tile : TileType 2 (GluePort Label)) :
    ¬system.CanAttach state p tile := by
  intro hattach
  have htile : tile = blankTile := by
    simpa [system, tileSet] using hattach.1
  subst tile
  have hzero := attachmentStrength_blank state p
  have hstrength := hattach.2.2
  change 1 ≤
    attachmentStrength system.glue.interactionLaw state.1 p blankTile at hstrength
  rw [hzero] at hstrength
  exact (Nat.not_succ_le_zero 0 hstrength).elim

/-- Every legal state is terminal because the inventory contains only the
blank tile. -/
theorem terminal (state : system.State) : system.Terminal state :=
  (system.terminal_iff_no_canAttach state).2 (not_canAttach state)

/-- Every production from the anchored seed is reflexive.  The omega case is
impossible because an omega sequence requires a genuine first attachment. -/
theorem produces_eq_seed {finish : system.State}
    (hproduces : system.Produces system.seedState finish) :
    finish = system.seedState := by
  rcases hproduces with hfinite | homega
  · change Relation.ReflTransGen system.OneStep system.seedState finish at hfinite
    induction hfinite with
    | refl => rfl
    | @tail middle last _ hstep _ =>
        exact (terminal middle last hstep).elim
  · rcases homega with ⟨run, _⟩
    exact (terminal (run.state 0) (run.state 1) (run.step 0)).elim

/-! ## Equal source movies and the false translated conclusion -/

/-- A vertical halfspace whose boundary lies immediately east of the seed. -/
def window : Geometry.Window 2 := fun p => decide (1 ≤ p 0)

/-- Both source histories are the zero-placement seed history. -/
theorem seedRun : system.PlacementRun system.seedState [] system.seedState :=
  System.PlacementRun.nil system.seedState

/-- The two complete placement movies are equal after coordinate
normalization; both are empty. -/
theorem empty_movies_agree :
    movieOf ([] : List system.Placement) window =
      Movies.translate (-shift)
        (movieOf ([] : List system.Placement) (window.translate shift)) := by
  rfl

/-- The whole anchored seed lies on the retained shore of the first window. -/
theorem seed_on_left_shore : system.seed.support ⊆ window.shore false := by
  rw [show system.seed = rawSeed by rfl, rawSeed_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  simp [Geometry.Window.shore, window, origin]

/-- The same anchored seed also lies on the retained shore of the translated
window. -/
theorem seed_on_translated_left_shore :
    system.seed.support ⊆ (window.translate shift).shore false := by
  rw [show system.seed = rawSeed by rfl, rawSeed_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  simp [Geometry.Window.shore, Geometry.Window.translate, window, origin,
    shift]

/-- The raw assembly asserted by the printed second conclusion in this
instance: the seed-side component of the second source translated by
`-shift`, with an empty opposite component. -/
def printedSecondHybrid : RawAssembly 2 (GluePort Label) :=
  rawSeed.translate (-shift)

/-- Global translation moves the only seed tile away from its required
anchored coordinate. -/
theorem printedSecondHybrid_origin : printedSecondHybrid origin = none := by
  change rawSeed (origin - (-shift)) = none
  apply rawSeed_of_ne
  intro heq
  have hcoord := congrFun heq 0
  simp [origin, shift] at hcoord

/-- The printed second hybrid is not producible despite the equal source
movies.  This is a theorem-level counterexample, not merely a failure of the
paper's pseudocode. -/
theorem printed_second_hybrid_not_producible :
    ¬∃ finish : system.State,
      system.Produces system.seedState finish ∧
        finish.1 = printedSecondHybrid := by
  rintro ⟨finish, hproduces, hraw⟩
  have hfinish := produces_eq_seed hproduces
  subst finish
  have horigin := congrFun hraw origin
  rw [show system.seedState.1 = rawSeed by rfl, rawSeed_origin,
    printedSecondHybrid_origin] at horigin
  contradiction

/-- In the repaired natural coordinate frame, the second hybrid is simply the
anchored seed and is therefore producible. -/
theorem repaired_second_hybrid_producible :
    ∃ finish : system.State,
      system.Produces system.seedState finish ∧ finish.1 = rawSeed :=
  ⟨system.seedState, system.seed_produces_self, rfl⟩

/-! ## Packaged refutation of the printed second conclusion

The printed Window Movie Lemma (SODA 2014 proceedings p. 759, Lemma 3.1(2);
authors' long version p. 15, Lemma 3.3) asserts, for two histories with equal
window movies, that the second hybrid `β'_L ∪ α_R` with `β'_L = β_L - c` is
producible in the same fixed-seed system.  The theorem below bundles the
already-checked hypotheses of that lemma for the one-tile terminal system
(both histories are the seed history, the two movies agree up to the
translation `shift`, and the seed lies on the left shore of both windows) with
the failure of its printed conclusion.  Every ingredient is stated over the
repository's own definitions: one `ATAM.System`, its anchored seed,
`System.Produces`, `Geometry.Window`, `movieOf` and `Movies.translate`. -/

/-- The printed second conclusion of the Window Movie Lemma fails: all of its
hypotheses hold for the one-tile terminal system, yet the translated seed-side
hybrid it names is not producible from the anchored seed. -/
theorem printed_window_movie_lemma_second_counterexample :
    system.PlacementRun system.seedState [] system.seedState ∧
    movieOf ([] : List system.Placement) window =
      Movies.translate (-shift)
        (movieOf ([] : List system.Placement) (window.translate shift)) ∧
    system.seed.support ⊆ window.shore false ∧
    system.seed.support ⊆ (window.translate shift).shore false ∧
    ¬∃ finish : system.State,
      system.Produces system.seedState finish ∧
        finish.1 = printedSecondHybrid :=
  ⟨seedRun, empty_movies_agree, seed_on_left_shore,
    seed_on_translated_left_shore, printed_second_hybrid_not_producible⟩

end TranslatedSeed
end Counterexamples
end Movies
end Tile
