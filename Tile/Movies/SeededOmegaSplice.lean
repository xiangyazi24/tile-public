/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Movies.SeededSplice
import Tile.Movies.OmegaSplice

/-!
# Time-zero-inclusive omega Window Movie splicing

This module proves the strongest omega/omega Window Movie Lemma: both
seed-aligned hybrid limits are genuine finite-or-strict-omega productions
under complete time-zero-inclusive movie agreement, with no `SeedBondClear`
hypothesis anywhere.  A positive boundary bond may therefore be owned by a
seed tile, provided the two located time-zero interfaces agree under the same
translation as the chronological movie; `seedEvents_eq_iff` exposes this
geometric premise pointwise.

The complete observation of one omega source is its unordered `Finset` of
time-zero seed events together with all finite prefixes of its compressed
chronological placement movie.  Agreement of two such observations up to one
translation combines the existing placement-prefix agreement of `OmegaTrace`
with translated equality of the seed-event `Finset`s; no order is invented
among distinct seed tiles.

Each synchronized stage of the productive two-cursor scheduler then carries
equality of complete finite `seededMovieOf` prefixes.  The seeded mate
theorem replaces boundary clearance in the prefix bond-filtering argument,
prefix cancellation yields segment bond equality, and each stage advances the
hybrid through the single verified attachment scheduler
`finiteSplice_from_with_seedInterface`.  Empty synchronized rounds are
compressed by `FiniteBlockChain`, and cofinality of both stage cursors gives
the exact hybrid limit.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

/-! ## Complete omega seeded-movie agreement

The finite seeded Window Movie Lemma consumes one equality of complete
`SeededMovie`s.  Its omega analogue splits into the two components below: the
time-zero component is a single translated `Finset` equality, because both
sources share the one system seed, while the chronological component is the
extensional prefix agreement already used by the clear-based omega lemma. -/

/-- Complete agreement of two omega window observations up to one
translation, including time zero.  The `placements_agree` field states that
translating any finite compressed movie prefix of the left source gives
exactly a finite prefix of the right source and conversely; the `seed_eq`
field states that the unordered time-zero seed events of the left window are
exactly the inversely translated seed events of the right window.  Keeping
the seed component as a `Finset` equality invents no chronology among
distinct seed tiles. -/
structure OmegaSeededMoviesAgreeUpToTranslation (S : System d Label)
    {leftInitial rightInitial : S.State}
    (left : S.OmegaSequence leftInitial)
    (right : S.OmegaSequence rightInitial)
    (leftWindow rightWindow : Geometry.Window d)
    (translation : Geometry.Position d) : Prop where
  /-- Chronological component: extensional prefix agreement of the two
  compressed placement movies under `translation`. -/
  placements_agree : OmegaMoviesAgreeUpToTranslation S left right leftWindow
    rightWindow translation
  /-- Time-zero component: translated equality of the two unordered
  seed-event `Finset`s. -/
  seed_eq : seedEvents S.seed S.seed_finite leftWindow =
    (seedEvents S.seed S.seed_finite rightWindow).image
      (Event.translate (-translation))

/-- Complete seeded omega agreement is symmetric after reversing the
translation vector.  The chronological component reuses the clear-based
symmetry theorem; the time-zero component transports the `Finset` equality
through the bijective event translation. -/
theorem OmegaSeededMoviesAgreeUpToTranslation.symm
    (S : System d Label) {leftInitial rightInitial : S.State}
    {left : S.OmegaSequence leftInitial}
    {right : S.OmegaSequence rightInitial}
    {leftWindow rightWindow : Geometry.Window d}
    {translation : Geometry.Position d}
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) :
    OmegaSeededMoviesAgreeUpToTranslation S right left rightWindow leftWindow
      (-translation) := by
  refine ⟨hagrees.placements_agree.symm S, ?_⟩
  rw [hagrees.seed_eq, Finset.image_image]
  ext event
  simp [Function.comp_def]

/-! ## Prefix bond filtering through the seeded mate theorem

Bond filtering of an aligned finite movie prefix must be evaluated against a
strictly later final assembly, because a mate of a prefix event may be placed
after the prefix ends.  The clear-based omega development discharged this with
`SeedBondClear`; here the seeded mate theorem decides eventual bonding from
the complete generated seeded movies, so seed-owned endpoints are matched
instead of forbidden. -/

/-- Filtering two aligned finite movie prefixes against the two final
assemblies of complete equal seeded movies preserves their translated
equality.  Eventual bond status of every prefix event is decided by the
seeded movie-internal mate test on the complete observations, so a mate that
occurs in the seed snapshot or after the selected prefix is never lost, and
no seed-bond clearance is assumed. -/
theorem bondTrace_seededMoviePrefix_eq_translate
    (S : System d Label) {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window d)
    (v : Geometry.Position d)
    (leftPrefix rightPrefix : List (Batch d Label))
    (hrightPrefix : rightPrefix <+: movieOf rightPlacements rightWindow)
    (hmovie : seededMovieOf S leftPlacements leftWindow =
      (seededMovieOf S rightPlacements rightWindow).translate v)
    (hprefix : leftPrefix = translate v rightPrefix) :
    bondTrace S.glue leftFinal.1 leftPrefix =
      translate v (bondTrace S.glue rightFinal.1 rightPrefix) := by
  rw [hprefix]
  apply bondTrace_eq_translate_of_eventuallyBonded_iff
  intro batch hbatch event hevent
  have hplacements : movieOf leftPlacements leftWindow =
      Movies.translate v (movieOf rightPlacements rightWindow) :=
    congrArg SeededMovie.placements hmovie
  have hrightBatch : batch ∈ movieOf rightPlacements rightWindow :=
    hrightPrefix.sublist.subset hbatch
  have hleftBatch : batch.translate v ∈
      movieOf leftPlacements leftWindow := by
    rw [hplacements]
    unfold Movies.translate
    exact List.mem_map.mpr ⟨batch, hrightBatch, rfl⟩
  have hleftEvent : event.translate v ∈ (batch.translate v).events := by
    rw [Batch.translate_events]
    exact List.mem_map.mpr ⟨event, hevent, rfl⟩
  calc
    EventuallyBonded S.glue leftFinal.1 (event.translate v) ↔
        (seededMovieOf S leftPlacements leftWindow).HasMateEvent S.glue
          (event.translate v) :=
      eventuallyBonded_iff_seededMovie_hasMateEvent S leftRun leftWindow
        hleftBatch hleftEvent
    _ ↔ ((seededMovieOf S rightPlacements rightWindow).translate v).HasMateEvent
        S.glue (event.translate v) := by rw [hmovie]
    _ ↔ (seededMovieOf S rightPlacements rightWindow).HasMateEvent S.glue
        event := SeededMovie.hasMateEvent_translate_iff S.glue v _ event
    _ ↔ EventuallyBonded S.glue rightFinal.1 event :=
      (eventuallyBonded_iff_seededMovie_hasMateEvent S rightRun rightWindow
        hrightBatch hevent).symm

namespace OmegaSynchronization

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

/-! ## Complete seeded prefixes at synchronized stages

A synchronized `Stage` stores equality of the two compressed chronological
movie prefixes.  Under the time-zero component of complete seeded agreement,
this upgrades to equality of the two complete finite `seededMovieOf`
prefixes, which is exactly the hypothesis of the finite seeded splice
machinery. -/

/-- At every synchronized stage, the two complete finite seeded movies are
equal up to the inverse translation.  The unordered seed components agree by
the time-zero hypothesis, and the chronological components agree by the
stage's stored compressed-movie equality. -/
theorem Stage.seededMovie_eq
    (stage : Stage S left right leftWindow rightWindow translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    seededMovieOf S (omegaPlacementPrefix S left stage.leftIndex) leftWindow =
      (seededMovieOf S (omegaPlacementPrefix S right stage.rightIndex)
        rightWindow).translate (-translation) := by
  refine SeededMovie.ext ?_ ?_
  · rw [SeededMovie.translate_seed]
    exact hseed
  · rw [SeededMovie.translate_placements]
    exact stage.movies_eq_inverse S left right leftWindow rightWindow
      translation

/-- Full bond movies at a synchronized stage agree after filtering against
that stage's two final source assemblies.  Unlike the clear-based version,
positive boundary bonds owned by seed tiles are permitted: their mates are
matched inside the equal complete seeded movies. -/
theorem Stage.seededFullBondMovie_eq
    (stage : Stage S left right leftWindow rightWindow translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    bondMovieOf S.glue (left.state stage.leftIndex).1 leftWindow
        (omegaPlacementPrefix S left stage.leftIndex) =
      translate (-translation)
        (bondMovieOf S.glue (right.state stage.rightIndex).1 rightWindow
          (omegaPlacementPrefix S right stage.rightIndex)) := by
  rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
  exact bondTrace_seededMovieOf_eq_translate S
    (omegaPlacementPrefix_isRun S left stage.leftIndex)
    (omegaPlacementPrefix_isRun S right stage.rightIndex)
    leftWindow rightWindow (-translation)
    (stage.seededMovie_eq S left right leftWindow rightWindow translation
      hseed)

/-- Bond filtering of an earlier synchronized prefix remains aligned when it
is evaluated against the later stage's final assemblies.  This is the
prefix-at-later-final filtering step: it applies the seeded mate theorem to
the later complete seeded movies, so a mate born between the two stages, or
exposed by the seed itself, still witnesses the earlier prefix bond. -/
theorem Stage.seededPrefixBondMovie_eq_atLater
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    bondMovieOf S.glue (left.state later.leftIndex).1 leftWindow
        (omegaPlacementPrefix S left earlier.leftIndex) =
      translate (-translation)
        (bondMovieOf S.glue (right.state later.rightIndex).1 rightWindow
          (omegaPlacementPrefix S right earlier.rightIndex)) := by
  rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
  apply bondTrace_seededMoviePrefix_eq_translate S
    (omegaPlacementPrefix_isRun S left later.leftIndex)
    (omegaPlacementPrefix_isRun S right later.rightIndex)
    leftWindow rightWindow (-translation)
    (omegaMoviePrefix S left leftWindow earlier.leftIndex)
    (omegaMoviePrefix S right rightWindow earlier.rightIndex)
  · exact omegaMoviePrefix_mono S right rightWindow hright
  · exact later.seededMovie_eq S left right leftWindow rightWindow translation
      hseed
  · exact earlier.movies_eq_inverse S left right leftWindow rightWindow
      translation

/-- Cancelling the already processed bond-movie prefix leaves aligned bond
movies for the two source segments consumed by one finite splice block.  Both
the full and the prefix equality are filtered against the same later final
assemblies, so left cancellation in the append decomposition is exact. -/
theorem Stage.seededSegmentBondMovie_eq
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hleft : earlier.leftIndex ≤ later.leftIndex)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    bondMovieOf S.glue (left.state later.leftIndex).1 leftWindow
        (omegaPlacementSegment S left earlier.leftIndex
          (later.leftIndex - earlier.leftIndex)) =
      translate (-translation)
        (bondMovieOf S.glue (right.state later.rightIndex).1 rightWindow
          (omegaPlacementSegment S right earlier.rightIndex
            (later.rightIndex - earlier.rightIndex))) := by
  have hleftSplit := omegaPlacementPrefix_eq_append_segment_of_le S left hleft
  have hrightSplit := omegaPlacementPrefix_eq_append_segment_of_le S right
    hright
  have hfull := later.seededFullBondMovie_eq S left right leftWindow
    rightWindow translation hseed
  have hprefix := earlier.seededPrefixBondMovie_eq_atLater S left right
    leftWindow rightWindow translation later hright hseed
  rw [hleftSplit, hrightSplit] at hfull
  simp only [bondMovieOf, List.filterMap_append, translate, List.map_append]
    at hfull hprefix
  rw [hprefix] at hfull
  have hsegments := List.append_right_injective _ hfull
  simpa [bondMovieOf, translate] using hsegments

/-! ## Seeded finite splice blocks

Each monotone pair of synchronized stages is joined by the unique verified
attachment scheduler.  Time-zero endpoint matching is derived from the
complete seeded movie equality at the later stage, and endpoint persistence
is derived from seed containment in every omega stage; no second
attachment-legality argument and no clearance hypothesis appear. -/

/-- One monotone synchronized stage pair extends its current hybrid to the
next exact source hybrid through `finiteSplice_from_with_seedInterface`.
The global and remaining bond-movie invariants come from the seeded full and
segment equalities, both seed-endpoint matches come from the complete seeded
movie equality at the later stage, and the two transfer builders persist
matched seed tiles because every omega stage contains the anchored seed by
`OmegaSequence.initial_le_state`. -/
theorem Stage.seededFiniteSplice_to
    (earlier later : Stage S left right leftWindow
      (leftWindow.translate translation) translation)
    (hleft : earlier.leftIndex ≤ later.leftIndex)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    {hybrid : S.State}
    (hhybrid : hybrid.1 = hybridRaw leftWindow translation
      (left.state earlier.leftIndex).1
      (right.state earlier.rightIndex).1) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw leftWindow translation
          (left.state later.leftIndex).1
          (right.state later.rightIndex).1 := by
  let leftOriginal := omegaPlacementPrefix_isRun S left later.leftIndex
  let rightOriginal := omegaPlacementPrefix_isRun S right later.rightIndex
  let leftSuffix := earlier.leftSegment_isRun S left right leftWindow
    (leftWindow.translate translation) translation later hleft
  let rightSuffix := earlier.rightSegment_isRun S left right leftWindow
    (leftWindow.translate translation) translation later hright
  have hseededLater := later.seededMovie_eq S left right leftWindow
    (leftWindow.translate translation) translation hseed
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S leftWindow
    translation leftOriginal rightOriginal hseededLater
  have hremaining := earlier.seededSegmentBondMovie_eq S left right leftWindow
    (leftWindow.translate translation) translation later hleft hright hseed
  have hmatchLeft : SeedEndpointMatch S leftWindow translation
      (left.state later.leftIndex) :=
    seedEndpointMatch_of_seedEvents_eq S leftWindow translation
      (left.state later.leftIndex) hseed
  have hmatchRight : SeedEndpointMatch S (leftWindow.translate translation)
      (-translation) (right.state later.rightIndex) :=
    seedEndpointMatch_of_seedEvents_eq S (leftWindow.translate translation)
      (-translation) (right.state later.rightIndex) (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          leftWindow (leftWindow.translate translation) translation hseed
        simpa using hinverse)
  exact finiteSplice_from_with_seedInterface S leftWindow translation
    leftOriginal rightOriginal leftSuffix rightSuffix hglobal hremaining
    hmatchLeft hmatchRight
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S leftWindow
      translation (left.state later.leftIndex) _ hsub)
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
      (leftWindow.translate translation) (-translation)
      (right.state later.rightIndex) _ hsub)
    (left.initial_le_state S earlier.leftIndex)
    (right.initial_le_state S earlier.rightIndex) hhybrid

/-! ## Seeded hybrid cursors and their compressed limit

The cursor and successor packaging of the clear-based construction is reused
verbatim; only the advancing step changes, because each finite splice block
is now certified by the seeded interface.  Empty rounds are still compressed
by the generic `FiniteBlockChain`, and the exact limit identity still follows
from cofinality of both synchronized stage cursors. -/

/-- Advance one synchronized round by the seeded finite splice block.  The
time-zero `Finset` equality replaces the two limit clearance hypotheses of
the clear-based `HybridCursor.advance`; choice selects only a witness already
certified by `Stage.seededFiniteSplice_to`. -/
noncomputable def HybridCursor.seededAdvance
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    {n : ℕ}
    (cursor : HybridCursor S left right leftWindow translation hagrees n) :
    HybridSuccessor S left right leftWindow translation cursor := by
  let earlier := stages S left right leftWindow
    (leftWindow.translate translation) translation hagrees n
  let later := stages S left right leftWindow
    (leftWindow.translate translation) translation hagrees (n + 1)
  have hleft : earlier.leftIndex ≤ later.leftIndex := by
    exact (Nat.le_succ earlier.leftIndex).trans (by
      simpa [earlier, later] using
        stages_leftIndex_succ_lower S left right leftWindow
          (leftWindow.translate translation) translation hagrees n)
  have hright : earlier.rightIndex ≤ later.rightIndex := by
    exact (Nat.le_succ earlier.rightIndex).trans (by
      simpa [earlier, later] using
        stages_rightIndex_succ_lower S left right leftWindow
          (leftWindow.translate translation) translation hagrees n)
  let witness := earlier.seededFiniteSplice_to S left right leftWindow
    translation later hleft hright hseed cursor.raw_eq
  let finish := Classical.choose witness
  have hspec := Classical.choose_spec witness
  exact ⟨⟨finish, by simpa [finish, earlier, later] using hspec.2⟩,
    by simpa [finish] using hspec.1⟩

/-- The recursively selected legal hybrid cursor of the seeded construction
at synchronization round `n`.  Round zero is the anchored seed hybrid, which
requires only the two whole-seed shore hypotheses; every later round is one
seeded finite splice block. -/
noncomputable def seededHybridCursors
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (n : ℕ) → HybridCursor S left right leftWindow translation hagrees n
  | 0 => HybridCursor.initial S left right leftWindow translation hagrees
      hseedLeft hseedRight
  | n + 1 => (HybridCursor.seededAdvance S left right leftWindow translation
      hagrees hseed
      (seededHybridCursors hagrees hseed hseedLeft hseedRight n)).next

/-- Consecutive seeded hybrid boundaries are connected by the exact finite
splice block stored by their recursive construction. -/
theorem seededHybridCursors_finiteProduces_succ
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) (n : ℕ) :
    S.FiniteProduces
      (seededHybridCursors S left right leftWindow translation hagrees hseed
        hseedLeft hseedRight n).state
      (seededHybridCursors S left right leftWindow translation hagrees hseed
        hseedLeft hseedRight (n + 1)).state := by
  rw [seededHybridCursors]
  exact (HybridCursor.seededAdvance S left right leftWindow translation
    hagrees hseed
    (seededHybridCursors S left right leftWindow translation hagrees hseed
      hseedLeft hseedRight n)).produces

/-- Forget the legal-state packaging of the seeded hybrids and retain their
immutable raw-assembly chain.  Monotonicity is derived from each finite
splice block, not postulated from the pointwise hybrid formula. -/
noncomputable def seededHybridCursorChain
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (seededHybridCursors S left right leftWindow translation hagrees
    hseed hseedLeft hseedRight n).state.1
  mono_succ n := System.FiniteProduces.isSubconfiguration S
    (seededHybridCursors_finiteProduces_succ S left right leftWindow
      translation hagrees hseed hseedLeft hseedRight n)

/-- The pointwise union of all seeded hybrid cursors is exactly the hybrid of
the two complete omega source results.  Productivity of both synchronized
stage indices supplies the cofinality that rules out a missing late-born tile
on either shore; no fairness premise is used. -/
theorem seededHybridCursorChain_limit_eq
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (seededHybridCursorChain S left right leftWindow translation hagrees
      hseed hseedLeft hseedRight).limit =
        hybridRaw leftWindow translation (left.limitRaw S)
          (right.limitRaw S) := by
  apply omegaChain_limit_eq_hybridRaw_of_cofinal S left right leftWindow
    translation _
    (fun n => (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).leftIndex)
    (fun n => (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).rightIndex)
  · intro n
    exact (seededHybridCursors S left right leftWindow translation hagrees
      hseed hseedLeft hseedRight n).raw_eq
  · intro k
    exact ⟨k, (stages_indices_lower S left right leftWindow
      (leftWindow.translate translation) translation hagrees k).1⟩
  · intro k
    exact ⟨k, (stages_indices_lower S left right leftWindow
      (leftWindow.translate translation) translation hagrees k).2⟩

/-- The seeded hybrid cursors, retaining their finite legal production
blocks, form a generic finite-block chain from the system seed.  This is the
input of the empty-round compressor. -/
noncomputable def seededHybridBlockChain
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    S.FiniteBlockChain S.seedState where
  boundary n := (seededHybridCursors S left right leftWindow translation
    hagrees hseed hseedLeft hseedRight n).state
  boundary_zero := by
    change (HybridCursor.initial S left right leftWindow translation hagrees
      hseedLeft hseedRight).state = S.seedState
    rfl
  block n := seededHybridCursors_finiteProduces_succ S left right leftWindow
    translation hagrees hseed hseedLeft hseedRight n

/-- The generic finite-block-chain union for seeded synchronized splicing is
exactly the intended hybrid of the two complete omega source assemblies. -/
theorem seededHybridBlockChain_limitRaw_eq
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (seededHybridBlockChain S left right leftWindow translation hagrees hseed
      hseedLeft hseedRight).limitRaw =
        hybridRaw leftWindow translation (left.limitRaw S)
          (right.limitRaw S) := by
  exact seededHybridCursorChain_limit_eq S left right leftWindow translation
    hagrees hseed hseedLeft hseedRight

/-! ## Strongest omega Window Movie Lemma

The public statements assume only decidable glue labels, whole-seed shore
containment for the two natural frames, and complete seeded omega agreement.
There is no `SeedBondClear`, no label finiteness, no flatness, no fairness,
and no scheduler axiom.  Both conclusions are stated in the two natural
seed-aligned frames; no completed producible assembly is globally
translated. -/

/-- One-sided time-zero-inclusive omega Window Movie Lemma.  Complete seeded
movie agreement produces a genuine finite-or-strict-omega production whose
result is exactly the hybrid of the two complete omega source assemblies in
the first window's seed-aligned frame.  Positive boundary bonds owned by
seed tiles are matched through the equal unordered time-zero interfaces
rather than excluded. -/
theorem omegaSeededWindowSplice
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw leftWindow translation
          (left.limitRaw S) (right.limitRaw S) := by
  let chain := seededHybridBlockChain S left right leftWindow translation
    hagrees.placements_agree hagrees.seed_eq hseedLeft hseedRight
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact seededHybridBlockChain_limitRaw_eq S left right leftWindow translation
    hagrees.placements_agree hagrees.seed_eq hseedLeft hseedRight

/-- Mirror seeded omega splice in the translated window's natural coordinate
frame.  It is proved by swapping the two source histories and reversing the
translation; the finished production remains anchored at the fixed seed and
is never translated globally. -/
theorem omegaSeededWindowSplice_mirror
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw (leftWindow.translate translation) (-translation)
          (right.limitRaw S) (left.limitRaw S) := by
  have hwindow : (leftWindow.translate translation).translate (-translation) =
      leftWindow := Geometry.Window.translate_neg translation leftWindow
  have hagreesMirror : OmegaSeededMoviesAgreeUpToTranslation S right left
      (leftWindow.translate translation)
      ((leftWindow.translate translation).translate (-translation))
      (-translation) := by
    rw [hwindow]
    exact hagrees.symm S
  have hseedMirror : S.seed.support ⊆
      ((leftWindow.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  exact omegaSeededWindowSplice S right left
    (leftWindow.translate translation) (-translation) hagreesMirror
      hseedRight hseedMirror

/-- Two-sided time-zero-inclusive omega Window Movie Lemma.  Under complete
seeded omega agreement, both seed-aligned hybrid limits are produced from the
anchored seed.  This removes every `SeedBondClear` hypothesis from the omega
Window Movie Lemma while covering finite multi-tile seeds whose boundary
bonds may be seed-owned. -/
theorem omegaSeededWindowMovieLemma
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw leftWindow translation
            (left.limitRaw S) (right.limitRaw S)) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (leftWindow.translate translation)
            (-translation) (right.limitRaw S) (left.limitRaw S)) := by
  exact ⟨omegaSeededWindowSplice S left right leftWindow translation hagrees
      hseedLeft hseedRight,
    omegaSeededWindowSplice_mirror S left right leftWindow translation
      hagrees hseedLeft hseedRight⟩

end OmegaSynchronization

end

end Movies
end Tile
