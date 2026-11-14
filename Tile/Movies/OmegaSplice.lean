/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteBlockChain
import Tile.Movies.OmegaTrace
import Tile.Movies.Splice

/-!
# Finite splice blocks between synchronized omega stages

The productive source scheduler in `OmegaTrace` chooses cofinal pairs of
finite stages with exactly matching compressed movies.  This module proves
that each consecutive pair can be joined by the existing finite Window Movie
Lemma scheduler.  No second attachment-legality argument is introduced: the
source segments are genuine `PlacementRun`s and are passed to
`finiteSplice_from`.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

/-- Pointwise extension of both source assemblies extends their two-shore
hybrid.  The proof is deliberately shore-local: a false-shore value is
transported through the left inclusion, while a true-shore value is
transported through the right inclusion at the normalized coordinate. -/
theorem hybridRaw_mono {window : Geometry.Window d}
    {translation : Geometry.Position d}
    {leftEarlier leftLater rightEarlier rightLater :
      RawAssembly d (GluePort Label)}
    (hleft : Configuration.IsSubconfiguration leftEarlier leftLater)
    (hright : Configuration.IsSubconfiguration rightEarlier rightLater) :
    Configuration.IsSubconfiguration
      (hybridRaw window translation leftEarlier rightEarlier)
      (hybridRaw window translation leftLater rightLater) := by
  intro p tile htile
  cases hside : window p with
  | false =>
      rw [hybridRaw_of_false _ _ _ _ hside] at htile ⊢
      exact hleft p tile htile
  | true =>
      rw [hybridRaw_of_true _ _ _ _ hside] at htile ⊢
      exact hright (p - (-translation)) tile htile

variable [DecidableEq Label]

/-- Seed-boundary clearance descends from a later assembly to any of its
subconfigurations. -/
theorem SeedBondClear.of_subconfiguration (S : System d Label)
    {earlier later : S.State} {window : Geometry.Window d}
    (hclear : SeedBondClear S later window)
    (hsub : Configuration.IsSubconfiguration earlier.1 later.1) :
    SeedBondClear S earlier window := by
  intro face hboundary hpositive
  exact hclear face hboundary (hpositive.mono hsub)

/-- Cofinal finite source approximations commute with the pointwise two-shore
hybrid.  This is the limit theorem behind the omega Window Movie Lemma: it
uses finite birth in each source chain, not a fairness premise or a visual
continuity assumption about the separating window. -/
theorem omegaChain_limit_eq_hybridRaw_of_cofinal
    (S : System d Label)
    {leftInitial rightInitial : S.State}
    (left : S.OmegaSequence leftInitial)
    (right : S.OmegaSequence rightInitial)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (chain : Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)))
    (leftIndex rightIndex : ℕ → ℕ)
    (hraw : ∀ n, chain.state n =
      hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1)
    (hleftCofinal : ∀ k, ∃ n, k ≤ leftIndex n)
    (hrightCofinal : ∀ k, ∃ n, k ≤ rightIndex n) :
    chain.limit = hybridRaw window translation
      (left.limitRaw S) (right.limitRaw S) := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.limit_least
    intro n p tile htile
    rw [hraw n] at htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile ⊢
        exact left.stage_le_limitRaw S (leftIndex n) p tile htile
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile ⊢
        exact right.stage_le_limitRaw S (rightIndex n)
          (p - (-translation)) tile htile
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        rcases (left.limitRaw_eq_some_iff S p tile).mp htile with ⟨k, hk⟩
        rcases hleftCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_false _ _ _ _ hside]
        exact left.state_mono S hn p tile hk
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        rcases (right.limitRaw_eq_some_iff S (p - (-translation)) tile).mp
            htile with ⟨k, hk⟩
        rcases hrightCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_true _ _ _ _ hside]
        exact right.state_mono S hn (p - (-translation)) tile hk

/-- Filtering two aligned finite movie prefixes against the same two final
assemblies preserves their translated equality.  Eventual bond status is
decided from the complete generated movies, so a mate may occur after the
selected prefix without being lost. -/
theorem bondTrace_moviePrefix_eq_translate
    (S : System d Label) {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window d)
    (v : Geometry.Position d)
    (leftPrefix rightPrefix : List (Batch d Label))
    (hrightPrefix : rightPrefix <+: movieOf rightPlacements rightWindow)
    (hseedClearLeft : SeedBondClear S leftFinal leftWindow)
    (hseedClearRight : SeedBondClear S rightFinal rightWindow)
    (hmovie : movieOf leftPlacements leftWindow =
      translate v (movieOf rightPlacements rightWindow))
    (hprefix : leftPrefix = translate v rightPrefix) :
    bondTrace S.glue leftFinal.1 leftPrefix =
      translate v (bondTrace S.glue rightFinal.1 rightPrefix) := by
  rw [hprefix]
  apply bondTrace_eq_translate_of_eventuallyBonded_iff
  intro batch hbatch event hevent
  have hrightBatch : batch ∈ movieOf rightPlacements rightWindow :=
    hrightPrefix.sublist.subset hbatch
  have hleftBatch : batch.translate v ∈
      movieOf leftPlacements leftWindow := by
    rw [hmovie]
    unfold translate
    exact List.mem_map.mpr ⟨batch, hrightBatch, rfl⟩
  have hleftEvent : event.translate v ∈ (batch.translate v).events := by
    rw [Batch.translate_events]
    exact List.mem_map.mpr ⟨event, hevent, rfl⟩
  calc
    EventuallyBonded S.glue leftFinal.1 (event.translate v) ↔
        HasMateEvent S.glue (movieOf leftPlacements leftWindow)
          (event.translate v) :=
      eventuallyBonded_iff_hasMateEvent S leftRun leftWindow hseedClearLeft
        hleftBatch hleftEvent
    _ ↔ HasMateEvent S.glue
        (translate v (movieOf rightPlacements rightWindow))
          (event.translate v) := by rw [hmovie]
    _ ↔ HasMateEvent S.glue (movieOf rightPlacements rightWindow) event :=
      hasMateEvent_translate_iff S.glue v
        (movieOf rightPlacements rightWindow) event
    _ ↔ EventuallyBonded S.glue rightFinal.1 event :=
      (eventuallyBonded_iff_hasMateEvent S rightRun rightWindow
        hseedClearRight hrightBatch hevent).symm

namespace OmegaSynchronization

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

/-- Inverse-frame form of a synchronized stage's stored movie equality. -/
theorem Stage.movies_eq_inverse
    (stage : Stage S left right leftWindow rightWindow translation) :
    omegaMoviePrefix S left leftWindow stage.leftIndex =
      translate (-translation)
        (omegaMoviePrefix S right rightWindow stage.rightIndex) := by
  have hinverse := congrArg (translate (-translation)) stage.movies_eq
  simpa using hinverse.symm

/-- The source placements consumed between two monotone synchronized stages
form an exact finite run on the left. -/
theorem Stage.leftSegment_isRun
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hindex : earlier.leftIndex ≤ later.leftIndex) :
    S.PlacementRun (left.state earlier.leftIndex)
      (omegaPlacementSegment S left earlier.leftIndex
        (later.leftIndex - earlier.leftIndex))
      (left.state later.leftIndex) :=
  omegaPlacementSegment_to_isRun S left hindex

/-- The source placements consumed between two monotone synchronized stages
form an exact finite run on the right. -/
theorem Stage.rightSegment_isRun
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hindex : earlier.rightIndex ≤ later.rightIndex) :
    S.PlacementRun (right.state earlier.rightIndex)
      (omegaPlacementSegment S right earlier.rightIndex
        (later.rightIndex - earlier.rightIndex))
      (right.state later.rightIndex) :=
  omegaPlacementSegment_to_isRun S right hindex

/-- Cancelling the common synchronized prefix leaves equal translated movies
for the two finite intervening source segments. -/
theorem Stage.segmentMovie_eq
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hleft : earlier.leftIndex ≤ later.leftIndex)
    (hright : earlier.rightIndex ≤ later.rightIndex) :
    movieOf (omegaPlacementSegment S left earlier.leftIndex
        (later.leftIndex - earlier.leftIndex)) leftWindow =
      translate (-translation)
        (movieOf (omegaPlacementSegment S right earlier.rightIndex
          (later.rightIndex - earlier.rightIndex)) rightWindow) := by
  let leftEarlier := omegaMoviePrefix S left leftWindow earlier.leftIndex
  let leftLater := omegaMoviePrefix S left leftWindow later.leftIndex
  let rightEarlier := omegaMoviePrefix S right rightWindow earlier.rightIndex
  let rightLater := omegaMoviePrefix S right rightWindow later.rightIndex
  let leftSegment := movieOf (omegaPlacementSegment S left earlier.leftIndex
    (later.leftIndex - earlier.leftIndex)) leftWindow
  let rightSegment := movieOf (omegaPlacementSegment S right earlier.rightIndex
    (later.rightIndex - earlier.rightIndex)) rightWindow
  have hleftSplit : leftLater = leftEarlier ++ leftSegment := by
    exact omegaMoviePrefix_eq_append_segment_of_le S left leftWindow hleft
  have hrightSplit : rightLater = rightEarlier ++ rightSegment := by
    exact omegaMoviePrefix_eq_append_segment_of_le S right rightWindow hright
  have hearlier : leftEarlier = translate (-translation) rightEarlier := by
    exact earlier.movies_eq_inverse S left right leftWindow rightWindow
      translation
  have hlater : leftLater = translate (-translation) rightLater := by
    exact later.movies_eq_inverse S left right leftWindow rightWindow
      translation
  have happend : leftEarlier ++ leftSegment =
      leftEarlier ++ translate (-translation) rightSegment := by
    calc
      leftEarlier ++ leftSegment = leftLater := hleftSplit.symm
      _ = translate (-translation) rightLater := hlater
      _ = translate (-translation) (rightEarlier ++ rightSegment) := by
        rw [hrightSplit]
      _ = translate (-translation) rightEarlier ++
          translate (-translation) rightSegment := by
        simp [translate, List.map_append]
      _ = leftEarlier ++ translate (-translation) rightSegment := by
        rw [← hearlier]
  exact List.append_right_injective leftEarlier happend

/-- Full bond movies at a synchronized finite stage agree after filtering
against that stage's two final source assemblies. -/
theorem Stage.fullBondMovie_eq
    (stage : Stage S left right leftWindow rightWindow translation)
    (hseedClearLeft : SeedBondClear S (left.state stage.leftIndex) leftWindow)
    (hseedClearRight : SeedBondClear S (right.state stage.rightIndex)
      rightWindow) :
    bondMovieOf S.glue (left.state stage.leftIndex).1 leftWindow
        (omegaPlacementPrefix S left stage.leftIndex) =
      translate (-translation)
        (bondMovieOf S.glue (right.state stage.rightIndex).1 rightWindow
          (omegaPlacementPrefix S right stage.rightIndex)) := by
  let leftRun := omegaPlacementPrefix_isRun S left stage.leftIndex
  let rightRun := omegaPlacementPrefix_isRun S right stage.rightIndex
  rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
  exact bondTrace_movieOf_eq_translate S leftRun rightRun leftWindow
    rightWindow (-translation) hseedClearLeft hseedClearRight
      (stage.movies_eq_inverse S left right leftWindow rightWindow translation)

/-- Bond filtering of an earlier synchronized prefix remains aligned when it
is evaluated against the later stage's final assemblies. -/
theorem Stage.prefixBondMovie_eq_atLater
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseedClearLeft : SeedBondClear S (left.state later.leftIndex) leftWindow)
    (hseedClearRight : SeedBondClear S (right.state later.rightIndex)
      rightWindow) :
    bondMovieOf S.glue (left.state later.leftIndex).1 leftWindow
        (omegaPlacementPrefix S left earlier.leftIndex) =
      translate (-translation)
        (bondMovieOf S.glue (right.state later.rightIndex).1 rightWindow
          (omegaPlacementPrefix S right earlier.rightIndex)) := by
  let leftRun := omegaPlacementPrefix_isRun S left later.leftIndex
  let rightRun := omegaPlacementPrefix_isRun S right later.rightIndex
  rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
  apply bondTrace_moviePrefix_eq_translate S leftRun rightRun leftWindow
    rightWindow (-translation)
      (omegaMoviePrefix S left leftWindow earlier.leftIndex)
      (omegaMoviePrefix S right rightWindow earlier.rightIndex)
  · exact omegaMoviePrefix_mono S right rightWindow hright
  · exact hseedClearLeft
  · exact hseedClearRight
  · exact later.movies_eq_inverse S left right leftWindow rightWindow
      translation
  · exact earlier.movies_eq_inverse S left right leftWindow rightWindow
      translation

/-- Cancelling the already processed bond-movie prefix leaves aligned bond
movies for the two source segments consumed by this finite splice block. -/
theorem Stage.segmentBondMovie_eq
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hleft : earlier.leftIndex ≤ later.leftIndex)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseedClearLeft : SeedBondClear S (left.state later.leftIndex) leftWindow)
    (hseedClearRight : SeedBondClear S (right.state later.rightIndex)
      rightWindow) :
    bondMovieOf S.glue (left.state later.leftIndex).1 leftWindow
        (omegaPlacementSegment S left earlier.leftIndex
          (later.leftIndex - earlier.leftIndex)) =
      translate (-translation)
        (bondMovieOf S.glue (right.state later.rightIndex).1 rightWindow
          (omegaPlacementSegment S right earlier.rightIndex
            (later.rightIndex - earlier.rightIndex))) := by
  have hleftSplit := omegaPlacementPrefix_eq_append_segment_of_le S left hleft
  have hrightSplit := omegaPlacementPrefix_eq_append_segment_of_le S right hright
  have hfull := later.fullBondMovie_eq S left right leftWindow rightWindow
    translation hseedClearLeft hseedClearRight
  have hprefix := earlier.prefixBondMovie_eq_atLater S left right leftWindow
    rightWindow translation later hright hseedClearLeft hseedClearRight
  rw [hleftSplit, hrightSplit] at hfull
  simp only [bondMovieOf, List.filterMap_append, translate, List.map_append]
    at hfull hprefix
  rw [hprefix] at hfull
  have hsegments := List.append_right_injective _ hfull
  simpa [bondMovieOf, translate] using hsegments

/-- One monotone synchronized stage pair extends its current hybrid to the
next exact source hybrid by the already verified finite splice scheduler. -/
theorem Stage.finiteSplice_to
    (earlier later : Stage S left right leftWindow
      (leftWindow.translate translation) translation)
    (hleft : earlier.leftIndex ≤ later.leftIndex)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseedClearLeft : SeedBondClear S (left.state later.leftIndex) leftWindow)
    (hseedClearRight : SeedBondClear S (right.state later.rightIndex)
      (leftWindow.translate translation))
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
  have hglobal := later.fullBondMovie_eq S left right leftWindow
    (leftWindow.translate translation) translation hseedClearLeft
      hseedClearRight
  have hremaining := earlier.segmentBondMovie_eq S left right leftWindow
    (leftWindow.translate translation) translation later hleft hright
      hseedClearLeft hseedClearRight
  exact finiteSplice_from S leftWindow translation leftOriginal rightOriginal
    leftSuffix rightSuffix hglobal hremaining hseedClearLeft hseedClearRight
      (left.initial_le_state S earlier.leftIndex)
      (right.initial_le_state S earlier.rightIndex) hhybrid

/-- A legal hybrid state attached to one stage of the productive movie
synchronization.  Keeping the raw-assembly equation in the cursor prevents
later scheduler arguments from silently replacing the constructed assembly
by an unverified pointwise picture. -/
structure HybridCursor
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (n : ℕ) where
  state : S.State
  raw_eq : state.1 = hybridRaw leftWindow translation
    (left.state (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).leftIndex).1
    (right.state (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).rightIndex).1

/-- The empty synchronized prefixes yield the anchored seed hybrid.  The two
shore hypotheses apply to the whole seed, so this remains valid for finite
multi-tile seeds and does not smuggle in a singleton-seed assumption. -/
def HybridCursor.initial
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    HybridCursor S left right leftWindow translation hagrees 0 where
  state := S.seedState
  raw_eq := by
    rw [stages_zero]
    change S.seed = hybridRaw leftWindow translation
      (left.state 0).1 (right.state 0).1
    rw [left.start, right.start]
    exact (hybridRaw_seed leftWindow translation S.seed hseedLeft
      hseedRight).symm

/-- A cursor successor records both the next stage-accurate hybrid and the
finite legal production block that reaches it.  The block may be empty;
strict omega production is obtained only after empty blocks are compressed. -/
structure HybridSuccessor
    {hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation}
    {n : ℕ} (cursor : HybridCursor S left right leftWindow translation
      hagrees n) where
  next : HybridCursor S left right leftWindow translation hagrees (n + 1)
  produces : S.FiniteProduces cursor.state next.state

/-- Advance one synchronized round by the finite splice scheduler.  Boundary
clearance is inherited from the complete source limits, while cofinal source
indices supply the monotone finite segments consumed in this round. -/
noncomputable def HybridCursor.advance
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation))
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
  have hclearLeft : SeedBondClear S (left.state later.leftIndex)
      leftWindow :=
    SeedBondClear.of_subconfiguration S hseedClearLeft
      (left.stage_le_limitRaw S later.leftIndex)
  have hclearRight : SeedBondClear S (right.state later.rightIndex)
      (leftWindow.translate translation) :=
    SeedBondClear.of_subconfiguration S hseedClearRight
      (right.stage_le_limitRaw S later.rightIndex)
  let witness := earlier.finiteSplice_to S left right leftWindow translation
    later hleft hright hclearLeft hclearRight cursor.raw_eq
  let finish := Classical.choose witness
  have hspec := Classical.choose_spec witness
  exact ⟨⟨finish, by simpa [finish, earlier, later] using hspec.2⟩,
    by simpa [finish] using hspec.1⟩

/-- The recursively selected legal hybrid cursor at synchronization round
`n`.  Choice selects only a witness already certified by `finiteSplice_to`;
it does not choose an attachment that lacks a local legality proof. -/
noncomputable def hybridCursors
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    (n : ℕ) → HybridCursor S left right leftWindow translation hagrees n
  | 0 => HybridCursor.initial S left right leftWindow translation hagrees
      hseedLeft hseedRight
  | n + 1 => (HybridCursor.advance S left right leftWindow translation hagrees
      hseedClearLeft hseedClearRight
      (hybridCursors hagrees hseedLeft hseedRight hseedClearLeft
        hseedClearRight n)).next

/-- Consecutive selected hybrid boundaries are connected by the exact finite
splice block stored by their recursive construction. -/
theorem hybridCursors_finiteProduces_succ
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) (n : ℕ) :
    S.FiniteProduces
      (hybridCursors S left right leftWindow translation hagrees hseedLeft
        hseedRight hseedClearLeft hseedClearRight n).state
      (hybridCursors S left right leftWindow translation hagrees hseedLeft
        hseedRight hseedClearLeft hseedClearRight (n + 1)).state := by
  rw [hybridCursors]
  exact (HybridCursor.advance S left right leftWindow translation hagrees
    hseedClearLeft hseedClearRight
    (hybridCursors S left right leftWindow translation hagrees hseedLeft
      hseedRight hseedClearLeft hseedClearRight n)).produces

/-- Forget the legal-state packaging of the synchronized hybrids and retain
their immutable raw-assembly chain.  Monotonicity is derived from each finite
splice block, not postulated from the pointwise hybrid formula. -/
noncomputable def hybridCursorChain
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (hybridCursors S left right leftWindow translation hagrees
    hseedLeft hseedRight hseedClearLeft hseedClearRight n).state.1
  mono_succ n := System.FiniteProduces.isSubconfiguration S
    (hybridCursors_finiteProduces_succ S left right leftWindow translation
      hagrees hseedLeft hseedRight hseedClearLeft hseedClearRight n)

/-- The pointwise union of all synchronized legal hybrids is exactly the
hybrid of the two complete source omega results.  Productivity of both source
indices is the cofinality input that rules out a missing late-born tile on
either shore. -/
theorem hybridCursorChain_limit_eq
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    (hybridCursorChain S left right leftWindow translation hagrees hseedLeft
      hseedRight hseedClearLeft hseedClearRight).limit =
        hybridRaw leftWindow translation (left.limitRaw S)
          (right.limitRaw S) := by
  apply omegaChain_limit_eq_hybridRaw_of_cofinal S left right leftWindow
    translation _
    (fun n => (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).leftIndex)
    (fun n => (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).rightIndex)
  · intro n
    exact (hybridCursors S left right leftWindow translation hagrees hseedLeft
      hseedRight hseedClearLeft hseedClearRight n).raw_eq
  · intro k
    exact ⟨k, (stages_indices_lower S left right leftWindow
      (leftWindow.translate translation) translation hagrees k).1⟩
  · intro k
    exact ⟨k, (stages_indices_lower S left right leftWindow
      (leftWindow.translate translation) translation hagrees k).2⟩

/-- The synchronized hybrid cursors, retaining their finite legal production
blocks, form a generic finite-block chain from the system seed. -/
noncomputable def hybridBlockChain
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    S.FiniteBlockChain S.seedState where
  boundary n := (hybridCursors S left right leftWindow translation hagrees
    hseedLeft hseedRight hseedClearLeft hseedClearRight n).state
  boundary_zero := by
    change (HybridCursor.initial S left right leftWindow translation hagrees
      hseedLeft hseedRight).state = S.seedState
    rfl
  block n := hybridCursors_finiteProduces_succ S left right leftWindow
    translation hagrees hseedLeft hseedRight hseedClearLeft hseedClearRight n

/-- The generic finite-block-chain union for synchronized splicing is exactly
the intended hybrid of the two complete omega source assemblies. -/
theorem hybridBlockChain_limitRaw_eq
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    (hybridBlockChain S left right leftWindow translation hagrees hseedLeft
      hseedRight hseedClearLeft hseedClearRight).limitRaw =
        hybridRaw leftWindow translation (left.limitRaw S)
          (right.limitRaw S) := by
  exact hybridCursorChain_limit_eq S left right leftWindow translation hagrees
    hseedLeft hseedRight hseedClearLeft hseedClearRight

/-- One-sided omega Window Movie Lemma for full oriented batched movies.
The output is a genuine finite-or-strict-omega production; empty synchronized
rounds are removed by `FiniteBlockChain` rather than accepted as stuttering
assembly steps. -/
theorem omegaWindowSplice
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw leftWindow translation
          (left.limitRaw S) (right.limitRaw S) := by
  let chain := hybridBlockChain S left right leftWindow translation hagrees
    hseedLeft hseedRight hseedClearLeft hseedClearRight
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact hybridBlockChain_limitRaw_eq S left right leftWindow translation
    hagrees hseedLeft hseedRight hseedClearLeft hseedClearRight

/-- Mirror omega splice in the translated window's natural coordinate frame.
This is proved by swapping the source histories; it does not translate a
seed-anchored producible assembly globally. -/
theorem omegaWindowSplice_mirror
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw (leftWindow.translate translation) (-translation)
          (right.limitRaw S) (left.limitRaw S) := by
  have hwindow : (leftWindow.translate translation).translate (-translation) =
      leftWindow := by
    ext p
    simp [Geometry.Window.translate]
  have hagreesMirror : OmegaMoviesAgreeUpToTranslation S right left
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
  have hclearMirror : SeedBondClear S (left.limitState S)
      ((leftWindow.translate translation).translate (-translation)) := by
    rw [hwindow]
    exact hseedClearLeft
  exact omegaWindowSplice S right left
    (leftWindow.translate translation) (-translation) hagreesMirror
      hseedRight hseedMirror hseedClearRight hclearMirror

/-- Two-sided omega Window Movie Lemma.  The two conclusions use the two
seed-aligned natural frames, exactly as in the finite theorem, and together
cover both hybrid assemblies drawn in the paper's Figure 3. -/
theorem omegaWindowMovieLemma
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) leftWindow)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (leftWindow.translate translation)) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw leftWindow translation
            (left.limitRaw S) (right.limitRaw S)) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (leftWindow.translate translation)
            (-translation) (right.limitRaw S) (left.limitRaw S)) := by
  exact ⟨omegaWindowSplice S left right leftWindow translation hagrees
      hseedLeft hseedRight hseedClearLeft hseedClearRight,
    omegaWindowSplice_mirror S left right leftWindow translation hagrees
      hseedLeft hseedRight hseedClearLeft hseedClearRight⟩

end OmegaSynchronization

end

end Movies
end Tile
