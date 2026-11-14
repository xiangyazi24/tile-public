/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Movies.SeededSplice
import Tile.Movies.OmegaMixed

/-!
# Time-zero-inclusive mixed finite/omega Window Movie Lemmas

This module proves the two strongest mixed finite/omega Window Movie Lemmas,
removing every `SeedBondClear` hypothesis: a positive boundary bond of either
source may be owned by a seed tile when the two located time-zero interfaces
agree under the same translation as the eventual chronological movie.

One source history is a finite `PlacementRun`; the other is an omega assembly
sequence whose observable movie eventually equals the translated finite
movie.  Complete agreement of the two window observations therefore has two
components: eventual equality of the chronological placement movies, exactly
as in the clear-based mixed lemmas, together with inversely translated
equality of the two unordered time-zero seed-event `Finset`s.  No order is
invented among distinct seed tiles.

At each stabilized omega stage the two complete finite `seededMovieOf`
observations are equal, so full bond filtering and both time-zero endpoint
matches follow from the seeded finite machinery, and every initial target and
one-step advance block is scheduled by the unique verified scheduler
`finiteSplice_from_with_seedInterface`.  Post-stabilization omega segments
are observably empty, hence bond-empty, by the public stable-segment lemmas.
The public `MixedSchedule` interface and `FiniteBlockChain` then compress
empty rounds: an omega source whose movie stabilizes may keep growing away
from the window, so each conclusion is a genuine finite-or-strict-omega
`S.Produces` production, never merely a finite one.  No fairness premise
appears anywhere.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

/-! ## Complete mixed seeded agreement

The complete observation of the finite source is its `seededMovieOf`: the
unordered time-zero seed events of its window plus its chronological batched
movie.  The complete observation of the omega source is its seed-event
`Finset` plus all finite prefixes of its compressed movie.  Mixed agreement
states that the omega movie eventually stabilizes to the translated finite
movie and that the two time-zero interfaces are translates of each other. -/

/-- Complete time-zero-inclusive agreement between one finite and one omega
window observation.  Parameters follow the order finite history, finite
window, omega history, omega window, and the translation carrying the finite
window onto the omega window.  The `movie_eventually_eq` field says every
sufficiently late omega stage shows exactly the translated finite movie; the
omega assembly may still grow forever away from its window.  The `seed_eq`
field identifies the unordered time-zero seed events of the finite window
with the inversely translated seed events of the omega window; it is a
`Finset` equality, so no chronology among seed tiles is invented.  Both mixed
orientations instantiate this one relation. -/
structure MixedSeededMoviesAgreeUpToTranslation (S : System d Label)
    (finitePlacements : List S.Placement)
    (finiteWindow : Geometry.Window d)
    {omegaInitial : S.State}
    (omegaRun : S.OmegaSequence omegaInitial)
    (omegaWindow : Geometry.Window d)
    (translation : Geometry.Position d) : Prop where
  /-- Chronological component: the compressed omega movie is eventually
  exactly the translated finite movie. -/
  movie_eventually_eq : OmegaMovieEventuallyEq S omegaRun omegaWindow
    (translate translation (movieOf finitePlacements finiteWindow))
  /-- Time-zero component: inversely translated equality of the two
  unordered seed-event `Finset`s. -/
  seed_eq : seedEvents S.seed S.seed_finite finiteWindow =
    (seedEvents S.seed S.seed_finite omegaWindow).image
      (Event.translate (-translation))

/-! ## Assembling complete seeded movies from their two components -/

/-- A complete `seededMovieOf` equality is exactly the conjunction of its
unordered seed-event component and its chronological movie component.  This
is the assembly step shared by both mixed orientations. -/
theorem seededMovieOf_eq_translate_of_components
    (S : System d Label)
    (leftPlacements rightPlacements : List S.Placement)
    (leftWindow rightWindow : Geometry.Window d)
    (v : Geometry.Position d)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate v))
    (hplacements : movieOf leftPlacements leftWindow =
      translate v (movieOf rightPlacements rightWindow)) :
    seededMovieOf S leftPlacements leftWindow =
      (seededMovieOf S rightPlacements rightWindow).translate v := by
  refine SeededMovie.ext ?_ ?_
  · rw [SeededMovie.translate_seed]
    exact hseed
  · rw [SeededMovie.translate_placements]
    exact hplacements

/-! ## A finite left history spliced with an omega right history

The finite source owns the false shore of the base window; the omega source
owns the true shore in the translated window.  At every stabilized right
stage the two complete finite seeded observations agree, so each mixed
target and each one-step advance is one certified seeded splice block. -/

/-- At a stabilized right stage, the complete finite seeded observation of
the left source equals the inversely translated seeded observation of the
omega source's placement prefix.  The seed components agree by hypothesis and
the chronological components agree by stabilization. -/
theorem finiteLeftOmegaRight_seededMovie_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftPlacements : List S.Placement}
    (right : S.OmegaSequence S.seedState) (rightIndex : ℕ)
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hmovie : omegaMoviePrefix S right (window.translate translation)
        rightIndex = translate translation (movieOf leftPlacements window)) :
    seededMovieOf S leftPlacements window =
      (seededMovieOf S (omegaPlacementPrefix S right rightIndex)
        (window.translate translation)).translate (-translation) := by
  have hinverse : movieOf leftPlacements window =
      translate (-translation)
        (omegaMoviePrefix S right (window.translate translation)
          rightIndex) := by
    have h := congrArg (translate (-translation)) hmovie
    simpa using h.symm
  exact seededMovieOf_eq_translate_of_components S leftPlacements
    (omegaPlacementPrefix S right rightIndex) window
    (window.translate translation) (-translation) hseed hinverse

/-- Every post-stabilization mixed target with the complete finite left
shore and a finite right omega stage is finitely produced from the seed.
Both time-zero endpoint matches come from the one complete seeded equality,
and both current states are the seed itself. -/
theorem exists_finiteLeftOmegaRight_seededTarget
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.state (start + n)).1 := by
  let rightRun := omegaPlacementPrefix_isRun S right (start + n)
  have hseeded := finiteLeftOmegaRight_seededMovie_eq S window translation
    right (start + n) hseed (hstable (start + n) (by omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftRun rightRun hseeded
  have hmatchLeft : SeedEndpointMatch S window translation leftFinal :=
    seedEndpointMatch_of_seedEvents_eq S window translation leftFinal hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) (right.state (start + n)) :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) (right.state (start + n)) (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed hseedLeft hseedRight).symm
  exact finiteSplice_from_with_seedInterface S window translation leftRun
    rightRun leftRun rightRun hglobal hglobal hmatchLeft hmatchRight
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
      leftFinal _ hsub)
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
      (window.translate translation) (-translation)
      (right.state (start + n)) _ hsub)
    (Configuration.isSubconfiguration_refl S.seed)
    (Configuration.isSubconfiguration_refl S.seed) hinitial

/-- Consecutive right omega stages after stabilization extend the current
mixed hybrid by one seeded splice block.  The left suffix is empty and the
right one-step segment has empty observable, hence empty bond, movie by the
public stable-segment lemmas; seed containment of the two current states
comes from the finite run and from `OmegaSequence.initial_le_state`. -/
theorem finiteLeftOmegaRight_seededAdvance
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    {current : S.State}
    (hcurrent : current.1 = hybridRaw window translation leftFinal.1
      (right.state (start + n)).1) :
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.state (start + (n + 1))).1 := by
  let later := start + n + 1
  let rightOriginal := omegaPlacementPrefix_isRun S right later
  let rightSuffix := omegaPlacementSegment_to_isRun S right
    (Nat.le_succ (start + n))
  have hseeded := finiteLeftOmegaRight_seededMovie_eq S window translation
    right later hseed (hstable later (by simp [later]; omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftRun rightOriginal hseeded
  have hsegmentMovie : movieOf
      (omegaPlacementSegment S right (start + n) 1)
        (window.translate translation) = [] :=
    omegaPlacementSegment_movie_eq_nil_of_stable S right
      (window.translate translation)
      (translate translation (movieOf leftPlacements window)) start n hstable
  have hsegmentBond : bondMovieOf S.glue (right.state later).1
      (window.translate translation)
      (omegaPlacementSegment S right (start + n) 1) = [] :=
    bondMovieOf_eq_nil_of_movieOf_eq_nil S.glue (right.state later).1
      (window.translate translation) _ hsegmentMovie
  have hremaining : bondMovieOf S.glue leftFinal.1 window
      ([] : List S.Placement) =
      normalizedBondMovie S.glue (right.state later).1 window translation
        (omegaPlacementSegment S right (start + n) 1) := by
    unfold normalizedBondMovie
    rw [hsegmentBond]
    rfl
  have hmatchLeft : SeedEndpointMatch S window translation leftFinal :=
    seedEndpointMatch_of_seedEvents_eq S window translation leftFinal hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) (right.state later) :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) (right.state later) (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hrightSuffix : S.PlacementRun (right.state (start + n))
      (omegaPlacementSegment S right (start + n) 1)
      (right.state later) := by
    simpa [later] using rightSuffix
  have htarget : right.state (start + (n + 1)) = right.state later := by
    simp [later, Nat.add_assoc]
  rcases finiteSplice_from_with_seedInterface S window translation leftRun
      rightOriginal (System.PlacementRun.nil leftFinal) hrightSuffix hglobal
      hremaining hmatchLeft hmatchRight
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
        leftFinal _ hsub)
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
        (window.translate translation) (-translation) (right.state later) _
          hsub)
      (leftRun.isSubconfiguration S)
      (right.initial_le_state S (start + n)) hcurrent with
    ⟨finish, hproduces, hraw⟩
  exact ⟨finish, hproduces, by simpa [htarget] using hraw⟩

/-- The stabilized finite-left/omega-right targets and their seeded splice
extensions form the public generic mixed schedule. -/
noncomputable def finiteLeftOmegaRightSeededSchedule
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) : MixedSchedule S where
  target n := hybridRaw window translation leftFinal.1
    (right.state (start + n)).1
  reaches n := exists_finiteLeftOmegaRight_seededTarget S window translation
    leftRun right start n hstable hseed hseedLeft hseedRight
  advance n := finiteLeftOmegaRight_seededAdvance S window translation leftRun
    right start n hstable hseed

/-- The union of the finite-left/omega-right seeded splice blocks is exactly
the hybrid of the finite final assembly and the omega limit.  A late
right-shore tile enters some boundary by finite birth and the cofinal stage
indices `start + n`; the fixed left shore is already complete at the first
boundary.  No fairness of the omega source is assumed. -/
theorem finiteLeftOmegaRightSeeded_limitRaw_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ((finiteLeftOmegaRightSeededSchedule S window translation leftRun right
      start hstable hseed hseedLeft hseedRight).toBlockChain S).limitRaw =
      hybridRaw window translation leftFinal.1 (right.limitRaw S) := by
  let schedule := finiteLeftOmegaRightSeededSchedule S window translation
    leftRun right start hstable hseed hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.toOmegaChain.limit_least
    intro n
    cases n with
    | zero =>
        change Configuration.IsSubconfiguration S.seed
          (hybridRaw window translation leftFinal.1 (right.limitRaw S))
        rw [← hybridRaw_seed window translation S.seed hseedLeft hseedRight]
        apply hybridRaw_mono
        · exact leftRun.isSubconfiguration S
        · have hrightSeed := right.stage_le_limitRaw S 0
          rw [right.start] at hrightSeed
          exact hrightSeed
    | succ n =>
        change Configuration.IsSubconfiguration
          (schedule.boundary S (n + 1)).1 _
        rw [schedule.boundary_raw S n]
        change Configuration.IsSubconfiguration
          (hybridRaw window translation leftFinal.1
            (right.state (start + n)).1)
          (hybridRaw window translation leftFinal.1 (right.limitRaw S))
        exact hybridRaw_mono
          (Configuration.isSubconfiguration_refl leftFinal.1)
          (right.stage_le_limitRaw S (start + n))
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        apply chain.toOmegaChain.stage_le_limit 1 p tile
        change (schedule.boundary S 1).1 p = some tile
        rw [schedule.boundary_raw S 0]
        exact (hybridRaw_of_false _ _ _ _ hside).trans htile
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        rcases (right.limitRaw_eq_some_iff S (p - (-translation)) tile).mp
            htile with ⟨k, hk⟩
        apply chain.toOmegaChain.stage_le_limit (k + 1) p tile
        change (schedule.boundary S (k + 1)).1 p = some tile
        rw [schedule.boundary_raw S k]
        change (hybridRaw window translation leftFinal.1
          (right.state (start + k)).1) p = some tile
        rw [hybridRaw_of_true _ _ _ _ hside]
        exact right.state_mono S (by omega) (p - (-translation)) tile hk

/-! ## An omega left history spliced with a finite right history

The omega source owns the false shore of the base window; the finite source
owns the true shore in the translated window.  The same agreement relation is
instantiated with the finite right source first and translation
`-translation`; only its seed component needs the explicit inverse-frame
transport proved above. -/

/-- At a stabilized left stage, the complete seeded observation of the omega
prefix equals the inversely translated seeded observation of the finite right
source.  This is the orientation consumed directly by the splice scheduler at
the base window. -/
theorem omegaLeftFiniteRight_seededMovie_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState) (leftIndex : ℕ)
    {rightPlacements : List S.Placement}
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hmovie : omegaMoviePrefix S left window leftIndex =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation))) :
    seededMovieOf S (omegaPlacementPrefix S left leftIndex) window =
      (seededMovieOf S rightPlacements
        (window.translate translation)).translate (-translation) := by
  exact seededMovieOf_eq_translate_of_components S
    (omegaPlacementPrefix S left leftIndex) rightPlacements window
    (window.translate translation) (-translation) hseed hmovie

/-- Every post-stabilization mixed target with a finite left omega stage and
the complete finite right shore is finitely produced from the seed. -/
theorem exists_omegaLeftFiniteRight_seededTarget
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start n : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation
          (left.state (start + n)).1 rightFinal.1 := by
  let leftRun := omegaPlacementPrefix_isRun S left (start + n)
  have hseeded := omegaLeftFiniteRight_seededMovie_eq S window translation
    left (start + n) hseed (hstable (start + n) (by omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftRun rightRun hseeded
  have hmatchLeft : SeedEndpointMatch S window translation
      (left.state (start + n)) :=
    seedEndpointMatch_of_seedEvents_eq S window translation
      (left.state (start + n)) hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) rightFinal (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed hseedLeft hseedRight).symm
  exact finiteSplice_from_with_seedInterface S window translation leftRun
    rightRun leftRun rightRun hglobal hglobal hmatchLeft hmatchRight
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
      (left.state (start + n)) _ hsub)
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
      (window.translate translation) (-translation) rightFinal _ hsub)
    (Configuration.isSubconfiguration_refl S.seed)
    (Configuration.isSubconfiguration_refl S.seed) hinitial

/-- Consecutive left omega stages after stabilization extend the current
mixed hybrid by one seeded splice block.  The right suffix is empty and the
left one-step segment is observably, hence bond, empty; seed containment of
the two current states comes from `OmegaSequence.initial_le_state` and the
finite right run. -/
theorem omegaLeftFiniteRight_seededAdvance
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start n : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    {current : S.State}
    (hcurrent : current.1 = hybridRaw window translation
      (left.state (start + n)).1 rightFinal.1) :
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        finish.1 = hybridRaw window translation
          (left.state (start + (n + 1))).1 rightFinal.1 := by
  let later := start + n + 1
  let leftOriginal := omegaPlacementPrefix_isRun S left later
  let leftSuffix := omegaPlacementSegment_to_isRun S left
    (Nat.le_succ (start + n))
  have hseeded := omegaLeftFiniteRight_seededMovie_eq S window translation
    left later hseed (hstable later (by simp [later]; omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftOriginal rightRun hseeded
  have hsegmentMovie : movieOf
      (omegaPlacementSegment S left (start + n) 1) window = [] :=
    omegaPlacementSegment_movie_eq_nil_of_stable S left window
      (translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
      start n hstable
  have hsegmentBond : bondMovieOf S.glue (left.state later).1 window
      (omegaPlacementSegment S left (start + n) 1) = [] :=
    bondMovieOf_eq_nil_of_movieOf_eq_nil S.glue (left.state later).1 window
      _ hsegmentMovie
  have hremaining : bondMovieOf S.glue (left.state later).1 window
      (omegaPlacementSegment S left (start + n) 1) =
      normalizedBondMovie S.glue rightFinal.1 window translation
        ([] : List S.Placement) := by
    rw [hsegmentBond]
    rfl
  have hmatchLeft : SeedEndpointMatch S window translation
      (left.state later) :=
    seedEndpointMatch_of_seedEvents_eq S window translation
      (left.state later) hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) rightFinal (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hleftSuffix : S.PlacementRun (left.state (start + n))
      (omegaPlacementSegment S left (start + n) 1)
      (left.state later) := by
    simpa [later] using leftSuffix
  have htarget : left.state (start + (n + 1)) = left.state later := by
    simp [later, Nat.add_assoc]
  rcases finiteSplice_from_with_seedInterface S window translation
      leftOriginal rightRun hleftSuffix (System.PlacementRun.nil rightFinal)
      hglobal hremaining hmatchLeft hmatchRight
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
        (left.state later) _ hsub)
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
        (window.translate translation) (-translation) rightFinal _ hsub)
      (left.initial_le_state S (start + n))
      (rightRun.isSubconfiguration S) hcurrent with
    ⟨finish, hproduces, hraw⟩
  exact ⟨finish, hproduces, by simpa [htarget] using hraw⟩

/-- The stabilized omega-left/finite-right targets and their seeded splice
extensions form the public generic mixed schedule. -/
noncomputable def omegaLeftFiniteRightSeededSchedule
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) : MixedSchedule S where
  target n := hybridRaw window translation (left.state (start + n)).1
    rightFinal.1
  reaches n := exists_omegaLeftFiniteRight_seededTarget S window translation
    left rightRun start n hstable hseed hseedLeft hseedRight
  advance n := omegaLeftFiniteRight_seededAdvance S window translation left
    rightRun start n hstable hseed

/-- The union of the omega-left/finite-right seeded splice blocks is exactly
the hybrid of the omega limit and the finite final assembly.  Finite birth on
the moving left shore meets the cofinal stage indices; the fixed right shore
is complete at the first boundary. -/
theorem omegaLeftFiniteRightSeeded_limitRaw_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ((omegaLeftFiniteRightSeededSchedule S window translation left rightRun
      start hstable hseed hseedLeft hseedRight).toBlockChain S).limitRaw =
      hybridRaw window translation (left.limitRaw S) rightFinal.1 := by
  let schedule := omegaLeftFiniteRightSeededSchedule S window translation left
    rightRun start hstable hseed hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.toOmegaChain.limit_least
    intro n
    cases n with
    | zero =>
        change Configuration.IsSubconfiguration S.seed
          (hybridRaw window translation (left.limitRaw S) rightFinal.1)
        rw [← hybridRaw_seed window translation S.seed hseedLeft hseedRight]
        apply hybridRaw_mono
        · have hleftSeed := left.stage_le_limitRaw S 0
          rw [left.start] at hleftSeed
          exact hleftSeed
        · exact rightRun.isSubconfiguration S
    | succ n =>
        change Configuration.IsSubconfiguration
          (schedule.boundary S (n + 1)).1 _
        rw [schedule.boundary_raw S n]
        change Configuration.IsSubconfiguration
          (hybridRaw window translation (left.state (start + n)).1
            rightFinal.1)
          (hybridRaw window translation (left.limitRaw S) rightFinal.1)
        exact hybridRaw_mono (left.stage_le_limitRaw S (start + n))
          (Configuration.isSubconfiguration_refl rightFinal.1)
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        rcases (left.limitRaw_eq_some_iff S p tile).mp htile with ⟨k, hk⟩
        apply chain.toOmegaChain.stage_le_limit (k + 1) p tile
        change (schedule.boundary S (k + 1)).1 p = some tile
        rw [schedule.boundary_raw S k]
        change (hybridRaw window translation (left.state (start + k)).1
          rightFinal.1) p = some tile
        rw [hybridRaw_of_false _ _ _ _ hside]
        exact left.state_mono S (by omega) p tile hk
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        apply chain.toOmegaChain.stage_le_limit 1 p tile
        change (schedule.boundary S 1).1 p = some tile
        rw [schedule.boundary_raw S 0]
        change (hybridRaw window translation (left.state start).1
          rightFinal.1) p = some tile
        exact (hybridRaw_of_true _ _ _ _ hside).trans htile

/-! ## Strongest mixed Window Movie Lemmas

The public statements assume only decidable glue labels, the two source
histories, whole-seed shore containment for the two natural frames, and one
complete mixed seeded agreement.  There is no `SeedBondClear`, no label
finiteness, no flatness, no fairness, no scheduler axiom, and no hidden
terminality assumption on either source.  Each conclusion is `S.Produces`:
the omega source may continue infinitely away from the window even after its
observable movie stabilizes. -/

/-- One-sided mixed seeded Window Movie Lemma with a finite left source and
an omega right source.  Complete mixed seeded agreement produces the hybrid
of the finite final assembly and the omega limit in the base window's
seed-aligned frame, as a genuine finite-or-strict-omega production.  Seed
tiles may own positive boundary bonds; their mates are matched through the
equal unordered time-zero interfaces. -/
theorem finiteLeftOmegaRightSeededWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S leftPlacements window
      right (window.translate translation) translation) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.limitRaw S) := by
  rcases hagrees.movie_eventually_eq with ⟨start, hstable⟩
  let schedule := finiteLeftOmegaRightSeededSchedule S window translation
    leftRun right start hstable hagrees.seed_eq hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact finiteLeftOmegaRightSeeded_limitRaw_eq S window translation leftRun
    right start hstable hagrees.seed_eq hseedLeft hseedRight

/-- One-sided mixed seeded Window Movie Lemma with an omega left source and a
finite right source.  The one agreement relation is instantiated with the
finite right source first and translation `-translation`; its seed component
is transported to the base window's frame by the explicit inverse-frame
theorem, not by a second relation. -/
theorem omegaLeftFiniteRightSeededWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S rightPlacements
      (window.translate translation) left window (-translation)) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw window translation
          (left.limitRaw S) rightFinal.1 := by
  have hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)) :=
    seedEvents_image_translate_symm S.seed S.seed_finite
      (window.translate translation) window (-translation) hagrees.seed_eq
  rcases hagrees.movie_eventually_eq with ⟨start, hstable⟩
  let schedule := omegaLeftFiniteRightSeededSchedule S window translation left
    rightRun start hstable hseed hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact omegaLeftFiniteRightSeeded_limitRaw_eq S window translation left
    rightRun start hstable hseed hseedLeft hseedRight

/-- Two-sided mixed seeded Window Movie Lemma for a finite left source and an
omega right source.  The second hybrid is reconstructed afresh in the
translated window's own anchored seed frame by the opposite one-sided
theorem; no completed producible assembly is translated globally. -/
theorem finiteLeftOmegaRightSeededWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S leftPlacements window
      right (window.translate translation) translation) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw window translation leftFinal.1
            (right.limitRaw S)) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (window.translate translation) (-translation)
            (right.limitRaw S) leftFinal.1) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := Geometry.Window.translate_neg translation window
  have hagreesMirror : MixedSeededMoviesAgreeUpToTranslation S leftPlacements
      ((window.translate translation).translate (-translation)) right
      (window.translate translation) (-(-translation)) := by
    rw [hwindow, neg_neg]
    exact hagrees
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  exact ⟨finiteLeftOmegaRightSeededWindowSplice S window translation leftRun
      right hseedLeft hseedRight hagrees,
    omegaLeftFiniteRightSeededWindowSplice S (window.translate translation)
      (-translation) right leftRun hseedRight hseedMirror hagreesMirror⟩

/-- Two-sided mixed seeded Window Movie Lemma for an omega left source and a
finite right source.  As in the preceding theorem, each natural coordinate
frame is seed anchored and receives its own verified production. -/
theorem omegaLeftFiniteRightSeededWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S rightPlacements
      (window.translate translation) left window (-translation)) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw window translation
            (left.limitRaw S) rightFinal.1) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (window.translate translation) (-translation)
            rightFinal.1 (left.limitRaw S)) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := Geometry.Window.translate_neg translation window
  have hagreesMirror : MixedSeededMoviesAgreeUpToTranslation S rightPlacements
      (window.translate translation) left
      ((window.translate translation).translate (-translation))
      (-translation) := by
    rw [hwindow]
    exact hagrees
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  exact ⟨omegaLeftFiniteRightSeededWindowSplice S window translation left
      rightRun hseedLeft hseedRight hagrees,
    finiteLeftOmegaRightSeededWindowSplice S (window.translate translation)
      (-translation) rightRun left hseedRight hseedMirror hagreesMirror⟩

end

end Movies
end Tile
