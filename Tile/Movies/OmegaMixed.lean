/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Movies.OmegaSplice

/-!
# Mixed finite/omega Window Movie Lemmas

Lemma 3.3 of Meunier et al. permits either source assembly sequence to be
finite or omega.  The finite/finite and omega/omega cases are handled by
`Splice` and `OmegaSplice`; this module supplies the two mixed cases.

The observable movie of the omega source must eventually equal the translated
finite movie.  After that stabilization point the omega source may keep
placing tiles away from the window, so the desired hybrid can still require
infinitely many genuine attachments.  Each finite source interval is spliced
by `finiteSplice_from`; the resulting possibly empty blocks are passed through
`FiniteBlockChain`, which removes empty rounds before constructing a strict
omega production.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Eventual equality of a finite movie and an omega movie -/

/-- An omega movie eventually equals a fixed finite batched movie when every
source stage after some finite index has exactly that observable prefix.

This is stronger than saying merely that the fixed list occurs as a prefix:
it records that all later placements are invisible to the window.  The omega
assembly itself may nevertheless continue to grow indefinitely away from the
window. -/
def OmegaMovieEventuallyEq (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (window : Geometry.Window d)
    (movie : List (Batch d Label)) : Prop :=
  ∃ start, ∀ n, start ≤ n → omegaMoviePrefix S run window n = movie

/-! ## A generic chain of finite splice blocks -/

/-- Reusable interface for a family of intended hybrid boundaries.  Every
target is independently reachable from the seed, and `advance` supplies the
finite splice block between consecutive targets.  Keeping both clauses is
useful: the former constructs canonical legal boundary states, while the
latter certifies chronological compatibility between those choices. -/
structure MixedSchedule (S : System d Label) where
  target : ℕ → RawAssembly d (GluePort Label)
  reaches : ∀ n, ∃ finish : S.State,
    S.FiniteProduces S.seedState finish ∧ finish.1 = target n
  advance : ∀ n, ∀ {current : S.State}, current.1 = target n →
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧ finish.1 = target (n + 1)

/-- The seed followed by one chosen legal representative of each mixed
target.  Choice selects states already accompanied by finite production
witnesses; it never chooses an uncertified assembly. -/
noncomputable def MixedSchedule.boundary (S : System d Label)
    (schedule : MixedSchedule S) : ℕ → S.State
  | 0 => S.seedState
  | n + 1 => Classical.choose (schedule.reaches n)

/-- Every positive-index boundary realizes the corresponding intended raw
hybrid. -/
theorem MixedSchedule.boundary_raw (S : System d Label)
    (schedule : MixedSchedule S) (n : ℕ) :
    (schedule.boundary S (n + 1)).1 = schedule.target n :=
  (Classical.choose_spec (schedule.reaches n)).2

/-- The first chosen target is finitely produced from the seed. -/
theorem MixedSchedule.seed_to_boundary_one (S : System d Label)
    (schedule : MixedSchedule S) :
    S.FiniteProduces S.seedState (schedule.boundary S 1) :=
  (Classical.choose_spec (schedule.reaches 0)).1

/-- Consecutive positive-index boundaries are connected by the schedule's
finite splice block.  State extensionality identifies the block's endpoint
with the independently chosen representative of the next raw target. -/
theorem MixedSchedule.boundary_step (S : System d Label)
    (schedule : MixedSchedule S) (n : ℕ) :
    S.FiniteProduces (schedule.boundary S (n + 1))
      (schedule.boundary S (n + 2)) := by
  rcases schedule.advance n (schedule.boundary_raw S n) with
    ⟨finish, hproduces, hraw⟩
  have hfinish : finish = schedule.boundary S (n + 2) := by
    apply Subtype.ext
    exact hraw.trans (schedule.boundary_raw S (n + 1)).symm
  simpa [hfinish] using hproduces

/-- A mixed schedule becomes a `FiniteBlockChain` rooted at the system seed.
Its zeroth block is the initial finite splice; later blocks use `advance`.
Reflexive blocks are intentionally retained here and compressed only by the
generic finite-block-chain production theorem. -/
noncomputable def MixedSchedule.toBlockChain (S : System d Label)
    (schedule : MixedSchedule S) : S.FiniteBlockChain S.seedState where
  boundary := schedule.boundary S
  boundary_zero := rfl
  block n := by
    cases n with
    | zero => exact schedule.seed_to_boundary_one S
    | succ n => simpa [Nat.add_assoc] using schedule.boundary_step S n

/-! ## Movie and bond-movie facts after stabilization -/

/-- A source interval beginning after movie stabilization emits no observable
batch.  The proof cancels equal finite prefixes by comparing list lengths; it
does not infer geometric emptiness from a picture. -/
theorem omegaPlacementSegment_movie_eq_nil_of_stable
    (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (window : Geometry.Window d)
    (target : List (Batch d Label)) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S run window k = target) :
    movieOf (omegaPlacementSegment S run (start + n) 1) window = [] := by
  have hsplit : omegaMoviePrefix S run window (start + n + 1) =
      omegaMoviePrefix S run window (start + n) ++
        movieOf (omegaPlacementSegment S run (start + n) 1) window := by
    simpa using omegaMoviePrefix_eq_append_segment_of_le S run window
      (Nat.le_succ (start + n))
  have hearlier := hstable (start + n) (by omega)
  have hlater := hstable (start + n + 1) (by omega)
  rw [hearlier, hlater] at hsplit
  have hlength := congrArg List.length hsplit
  simp only [List.length_append] at hlength
  apply List.length_eq_zero_iff.mp
  omega

/-- An empty observable movie has an empty bond-filtered movie for every final
assembly.  This bridge lets a stabilized, invisible omega segment discharge
the remaining-movie premise of `finiteSplice_from`. -/
theorem bondMovieOf_eq_nil_of_movieOf_eq_nil
    (glue : GluePhysics Label) (final : RawAssembly d (GluePort Label))
    (window : Geometry.Window d) {S : System d Label}
    (placements : List S.Placement)
    (hempty : movieOf placements window = []) :
    bondMovieOf glue final window placements = [] := by
  rw [bondMovieOf_eq_bondTrace_movieOf, hempty]
  rfl

/-! ## A finite left history spliced with an omega right history -/

/-- At a stabilized right stage, the finite left bond movie equals the
inverse-translated right bond movie.  Seed-boundary clearance makes bond
filtering reconstructible from the two full movies. -/
private theorem finiteLeftOmegaRight_fullBondMovie_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (rightIndex : ℕ)
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S (right.state rightIndex)
      (window.translate translation))
    (hmovie : omegaMoviePrefix S right (window.translate translation)
        rightIndex = translate translation (movieOf leftPlacements window)) :
    bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue (right.state rightIndex).1 window translation
        (omegaPlacementPrefix S right rightIndex) := by
  have hinverse : movieOf leftPlacements window = translate (-translation)
      (omegaMoviePrefix S right (window.translate translation) rightIndex) := by
    have h := congrArg (translate (-translation)) hmovie
    simpa using h.symm
  unfold normalizedBondMovie
  rw [bondMovieOf_eq_bondTrace_movieOf,
    bondMovieOf_eq_bondTrace_movieOf]
  exact bondTrace_movieOf_eq_translate S leftRun
    (omegaPlacementPrefix_isRun S right rightIndex) window
      (window.translate translation) (-translation) hseedClearLeft
      hseedClearRight hinverse

/-- Every post-stabilization mixed target with the complete finite left shore
and a finite right omega stage is finitely produced from the seed. -/
private theorem exists_finiteLeftOmegaRight_target
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (window.translate translation)) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.state (start + n)).1 := by
  let rightRun := omegaPlacementPrefix_isRun S right (start + n)
  have hclearRight : SeedBondClear S (right.state (start + n))
      (window.translate translation) :=
    SeedBondClear.of_subconfiguration S hseedClearRight
      (right.stage_le_limitRaw S (start + n))
  have hglobal := finiteLeftOmegaRight_fullBondMovie_eq S window translation
    leftRun right (start + n) hseedClearLeft hclearRight
      (hstable (start + n) (by omega))
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed hseedLeft hseedRight).symm
  exact finiteSplice_from S window translation leftRun rightRun leftRun
    rightRun hglobal hglobal hseedClearLeft hclearRight
      (Configuration.isSubconfiguration_refl S.seed)
      (Configuration.isSubconfiguration_refl S.seed) hinitial

/-- Consecutive right omega stages after stabilization extend the current
mixed hybrid by one finite splice block.  The left suffix is empty and the
right segment has empty observable, hence empty bond, movie. -/
private theorem finiteLeftOmegaRight_advance
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (window.translate translation))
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
  have hclearRight : SeedBondClear S (right.state later)
      (window.translate translation) :=
    SeedBondClear.of_subconfiguration S hseedClearRight
      (right.stage_le_limitRaw S later)
  have hglobal := finiteLeftOmegaRight_fullBondMovie_eq S window translation
    leftRun right later hseedClearLeft hclearRight
      (hstable later (by simp [later]; omega))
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
  have hrightSuffix : S.PlacementRun (right.state (start + n))
      (omegaPlacementSegment S right (start + n) 1)
      (right.state later) := by
    simpa [later] using rightSuffix
  have htarget : right.state (start + (n + 1)) = right.state later := by
    simp [later, Nat.add_assoc]
  rcases finiteSplice_from S window translation leftRun rightOriginal
      (System.PlacementRun.nil leftFinal) hrightSuffix hglobal hremaining
      hseedClearLeft hclearRight (leftRun.isSubconfiguration S)
      (right.initial_le_state S (start + n)) hcurrent with
    ⟨finish, hproduces, hraw⟩
  exact ⟨finish, hproduces, by simpa [htarget] using hraw⟩

/-- The stabilized finite-left/omega-right targets and their verified splice
extensions form the generic mixed schedule. -/
private noncomputable def finiteLeftOmegaRightSchedule
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (window.translate translation)) : MixedSchedule S where
  target n := hybridRaw window translation leftFinal.1
    (right.state (start + n)).1
  reaches n := exists_finiteLeftOmegaRight_target S window translation leftRun
    right start n hstable hseedLeft hseedRight hseedClearLeft hseedClearRight
  advance n := finiteLeftOmegaRight_advance S window translation leftRun right
    start n hstable hseedClearLeft hseedClearRight

/-- The union of the finite-left/omega-right splice blocks is exactly the
hybrid of the finite final assembly and the omega limit.  Late right-shore
tiles enter some boundary by finite birth and the cofinal indices `start+n`.
-/
private theorem finiteLeftOmegaRight_limitRaw_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (window.translate translation)) :
    ((finiteLeftOmegaRightSchedule S window translation leftRun right start
      hstable hseedLeft hseedRight hseedClearLeft hseedClearRight).toBlockChain
        S).limitRaw =
      hybridRaw window translation leftFinal.1 (right.limitRaw S) := by
  let schedule := finiteLeftOmegaRightSchedule S window translation leftRun
    right start hstable hseedLeft hseedRight hseedClearLeft hseedClearRight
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

/-- One-sided mixed Window Movie Lemma with a finite left source and an omega
right source.  The omega movie may stabilize while off-window growth remains
infinite; `FiniteBlockChain` therefore returns the correct finite-or-omega
production of the complete hybrid. -/
theorem finiteLeftOmegaRightWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (window.translate translation))
    (hmovie : OmegaMovieEventuallyEq S right
      (window.translate translation)
        (translate translation (movieOf leftPlacements window))) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.limitRaw S) := by
  rcases hmovie with ⟨start, hstable⟩
  let schedule := finiteLeftOmegaRightSchedule S window translation leftRun
    right start hstable hseedLeft hseedRight hseedClearLeft hseedClearRight
  let chain := schedule.toBlockChain S
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact finiteLeftOmegaRight_limitRaw_eq S window translation leftRun right
    start hstable hseedLeft hseedRight hseedClearLeft hseedClearRight

/-! ## An omega left history spliced with a finite right history -/

/-- At a stabilized left stage, the left bond movie equals the normalized
bond movie of the finite right source.  This is the orientation consumed
directly by `finiteSplice_from`. -/
private theorem omegaLeftFiniteRight_fullBondMovie_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState) (leftIndex : ℕ)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedClearLeft : SeedBondClear S (left.state leftIndex) window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation))
    (hmovie : omegaMoviePrefix S left window leftIndex =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation))) :
    bondMovieOf S.glue (left.state leftIndex).1 window
        (omegaPlacementPrefix S left leftIndex) =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements := by
  unfold normalizedBondMovie
  rw [bondMovieOf_eq_bondTrace_movieOf,
    bondMovieOf_eq_bondTrace_movieOf]
  exact bondTrace_movieOf_eq_translate S
    (omegaPlacementPrefix_isRun S left leftIndex) rightRun window
      (window.translate translation) (-translation) hseedClearLeft
      hseedClearRight hmovie

/-- Every post-stabilization mixed target with a finite left omega stage and
the complete finite right shore is finitely produced from the seed. -/
private theorem exists_omegaLeftFiniteRight_target
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start n : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation)) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation
          (left.state (start + n)).1 rightFinal.1 := by
  let leftRun := omegaPlacementPrefix_isRun S left (start + n)
  have hclearLeft : SeedBondClear S (left.state (start + n)) window :=
    SeedBondClear.of_subconfiguration S hseedClearLeft
      (left.stage_le_limitRaw S (start + n))
  have hglobal := omegaLeftFiniteRight_fullBondMovie_eq S window translation
    left (start + n) rightRun hclearLeft hseedClearRight
      (hstable (start + n) (by omega))
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed hseedLeft hseedRight).symm
  exact finiteSplice_from S window translation leftRun rightRun leftRun
    rightRun hglobal hglobal hclearLeft hseedClearRight
      (Configuration.isSubconfiguration_refl S.seed)
      (Configuration.isSubconfiguration_refl S.seed) hinitial

/-- Consecutive left omega stages after stabilization extend the current
mixed hybrid by one finite splice block.  The right suffix is empty and the
left source segment has no observable or bond-forming batch. -/
private theorem omegaLeftFiniteRight_advance
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start n : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseedClearLeft : SeedBondClear S (left.limitState S) window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation))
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
  have hclearLeft : SeedBondClear S (left.state later) window :=
    SeedBondClear.of_subconfiguration S hseedClearLeft
      (left.stage_le_limitRaw S later)
  have hglobal := omegaLeftFiniteRight_fullBondMovie_eq S window translation
    left later rightRun hclearLeft hseedClearRight
      (hstable later (by simp [later]; omega))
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
  have hleftSuffix : S.PlacementRun (left.state (start + n))
      (omegaPlacementSegment S left (start + n) 1)
      (left.state later) := by
    simpa [later] using leftSuffix
  have htarget : left.state (start + (n + 1)) = left.state later := by
    simp [later, Nat.add_assoc]
  rcases finiteSplice_from S window translation leftOriginal rightRun
      hleftSuffix (System.PlacementRun.nil rightFinal) hglobal hremaining
      hclearLeft hseedClearRight (left.initial_le_state S (start + n))
      (rightRun.isSubconfiguration S) hcurrent with
    ⟨finish, hproduces, hraw⟩
  exact ⟨finish, hproduces, by simpa [htarget] using hraw⟩

/-- The stabilized omega-left/finite-right targets and their verified splice
extensions form the generic mixed schedule. -/
private noncomputable def omegaLeftFiniteRightSchedule
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation)) : MixedSchedule S where
  target n := hybridRaw window translation (left.state (start + n)).1
    rightFinal.1
  reaches n := exists_omegaLeftFiniteRight_target S window translation left
    rightRun start n hstable hseedLeft hseedRight hseedClearLeft
      hseedClearRight
  advance n := omegaLeftFiniteRight_advance S window translation left rightRun
    start n hstable hseedClearLeft hseedClearRight

/-- The union of the omega-left/finite-right splice blocks is exactly the
hybrid of the omega limit and the finite final assembly.  The proof uses
finite birth on the moving left shore and the first target on the fixed right
shore. -/
private theorem omegaLeftFiniteRight_limitRaw_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation)) :
    ((omegaLeftFiniteRightSchedule S window translation left rightRun start
      hstable hseedLeft hseedRight hseedClearLeft hseedClearRight).toBlockChain
        S).limitRaw =
      hybridRaw window translation (left.limitRaw S) rightFinal.1 := by
  let schedule := omegaLeftFiniteRightSchedule S window translation left
    rightRun start hstable hseedLeft hseedRight hseedClearLeft hseedClearRight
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

/-- One-sided mixed Window Movie Lemma with an omega left source and a finite
right source.  Stabilized invisible left placements are flattened through
finite splice blocks, so the result remains valid whether the retained shore
contains finitely or infinitely many of them. -/
theorem omegaLeftFiniteRightWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation))
    (hmovie : OmegaMovieEventuallyEq S left window
      (translate (-translation)
        (movieOf rightPlacements (window.translate translation)))) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw window translation
          (left.limitRaw S) rightFinal.1 := by
  rcases hmovie with ⟨start, hstable⟩
  let schedule := omegaLeftFiniteRightSchedule S window translation left
    rightRun start hstable hseedLeft hseedRight hseedClearLeft hseedClearRight
  let chain := schedule.toBlockChain S
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact omegaLeftFiniteRight_limitRaw_eq S window translation left rightRun
    start hstable hseedLeft hseedRight hseedClearLeft hseedClearRight

/-! ## Two-sided mixed Window Movie Lemmas -/

/-- Two-sided mixed Window Movie Lemma for a finite left source and an omega
right source.  The second hybrid is constructed afresh in the translated
window's seed-aligned frame; it is not obtained by translating a produced
assembly globally. -/
theorem finiteLeftOmegaRightWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S (right.limitState S)
      (window.translate translation))
    (hmovie : OmegaMovieEventuallyEq S right
      (window.translate translation)
        (translate translation (movieOf leftPlacements window))) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw window translation leftFinal.1
            (right.limitRaw S)) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (window.translate translation) (-translation)
            (right.limitRaw S) leftFinal.1) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  have hmovieMirror : OmegaMovieEventuallyEq S right
      (window.translate translation)
      (translate (-(-translation))
        (movieOf leftPlacements
          ((window.translate translation).translate (-translation)))) := by
    rw [hwindow]
    simpa using hmovie
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  have hclearMirror : SeedBondClear S leftFinal
      ((window.translate translation).translate (-translation)) := by
    rw [hwindow]
    exact hseedClearLeft
  exact ⟨finiteLeftOmegaRightWindowSplice S window translation leftRun right
      hseedLeft hseedRight hseedClearLeft hseedClearRight hmovie,
    omegaLeftFiniteRightWindowSplice S (window.translate translation)
      (-translation) right leftRun hseedRight hseedMirror hseedClearRight
        hclearMirror hmovieMirror⟩

/-- Two-sided mixed Window Movie Lemma for an omega left source and a finite
right source.  As in the preceding theorem, each natural coordinate frame is
seed anchored and receives its own verified production. -/
theorem omegaLeftFiniteRightWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedClearLeft : SeedBondClear S (left.limitState S) window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation))
    (hmovie : OmegaMovieEventuallyEq S left window
      (translate (-translation)
        (movieOf rightPlacements (window.translate translation)))) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw window translation
            (left.limitRaw S) rightFinal.1) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (window.translate translation) (-translation)
            rightFinal.1 (left.limitRaw S)) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  have hmovieMirror : OmegaMovieEventuallyEq S left
      ((window.translate translation).translate (-translation))
      (translate (-translation)
        (movieOf rightPlacements (window.translate translation))) := by
    rw [hwindow]
    exact hmovie
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  have hclearMirror : SeedBondClear S (left.limitState S)
      ((window.translate translation).translate (-translation)) := by
    rw [hwindow]
    exact hseedClearLeft
  exact ⟨omegaLeftFiniteRightWindowSplice S window translation left rightRun
      hseedLeft hseedRight hseedClearLeft hseedClearRight hmovie,
    finiteLeftOmegaRightWindowSplice S (window.translate translation)
      (-translation) rightRun left hseedRight hseedMirror hseedClearRight
        hclearMirror hmovieMirror⟩

end

end Movies
end Tile
