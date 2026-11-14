/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Tactic
import Tile.Movies.BondGeneral
import Tile.Movies.Counterexamples.TranslatedSeed
import Tile.Negative.Universality3D
import Tile.Simulation.ExecutableCompiler

set_option autoImplicit false

namespace Tile
namespace Negative
namespace PrintedErrata

open ATAM
open Simulation
open Movies
open Movies.Counterexamples

noncomputable section

universe u

/-- The second hybrid exactly as printed in Lemma 3.3 and inherited by
Corollary 3.4, expressed in the first window's coordinate frame:
`β'_L ∪ α_R`, where `β'_L` is the false-shore part of `right`, translated
by `-translation`, and `α_R` is the true-shore part of `left`.

This is deliberately not the repaired natural-frame second hybrid used by
`bondWindowMovieLemma`. -/
def printedSecondHybridRaw
    {d : ℕ} {Label : Type u}
    (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label)) :
    RawAssembly d (GluePort Label) :=
  fun p =>
    if window p then left p else right.translate (-translation) p

@[simp]
theorem printedSecondHybridRaw_of_false
    {d : ℕ} {Label : Type u}
    (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    {p : Geometry.Position d} (hside : window p = false) :
    printedSecondHybridRaw window translation left right p =
      right.translate (-translation) p := by
  simp [printedSecondHybridRaw, hside]

@[simp]
theorem printedSecondHybridRaw_of_true
    {d : ℕ} {Label : Type u}
    (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    {p : Geometry.Position d} (hside : window p = true) :
    printedSecondHybridRaw window translation left right p = left p := by
  simp [printedSecondHybridRaw, hside]

/-- Literal semantic form of Corollary 3.4 over the repository's
finite-or-omega source histories and bond-forming submovie relation.

The two shore hypotheses encode the paper's requirement that `α_L` and
`β_L` are the components containing the fixed seed.  No seed-event movie or
`SeedBondClear` repair is added.  In particular, the second conclusion is the
printed first-frame assembly `β'_L ∪ α_R`, not the repaired second-source-frame
assembly. -/
def PrintedCorollaryThreeFour : Prop :=
  ∀ {d : ℕ} {Label : Type u} [DecidableEq Label]
      (S : System d Label)
      (window : Geometry.Window d)
      (translation : Geometry.Position d)
      (left right : SeededSource S),
    S.seed.support ⊆ window.shore false →
    S.seed.support ⊆ (window.translate translation).shore false →
    BondMoviesAgreeUpToTranslation S left right window translation →
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = printedSecondHybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)

/-- The finite zero-placement source used twice in the translated-seed
counterexample. -/
def translatedSeedSource : SeededSource TranslatedSeed.system :=
  .finite TranslatedSeed.system.seedState [] TranslatedSeed.seedRun

@[simp]
theorem translatedSeedSource_resultRaw :
    translatedSeedSource.resultRaw TranslatedSeed.system =
      TranslatedSeed.rawSeed := rfl

/-- Both literal bond-forming submovies in the counterexample are empty.
This is the Corollary 3.4 hypothesis that was not previously packaged with
the translated-seed refutation. -/
theorem translatedSeed_bond_submovies_empty :
    bondTrace TranslatedSeed.system.glue
        TranslatedSeed.system.seedState.1
        (movieOf ([] : List TranslatedSeed.system.Placement)
          TranslatedSeed.window) = [] ∧
      bondTrace TranslatedSeed.system.glue
        TranslatedSeed.system.seedState.1
        (movieOf ([] : List TranslatedSeed.system.Placement)
          (TranslatedSeed.window.translate TranslatedSeed.shift)) = [] := by
  constructor <;> rfl

/-- Hence the two finite sources satisfy the repository's literal
bond-submovie agreement relation at `shift`. -/
theorem translatedSeed_bond_submovies_agree :
    BondMoviesAgreeUpToTranslation TranslatedSeed.system
      translatedSeedSource translatedSeedSource
      TranslatedSeed.window TranslatedSeed.shift := by
  unfold translatedSeedSource
  apply bondMoviesAgree_of_finite TranslatedSeed.system
    TranslatedSeed.window TranslatedSeed.shift
    TranslatedSeed.seedRun TranslatedSeed.seedRun
  rw [translatedSeed_bond_submovies_empty.1,
    translatedSeed_bond_submovies_empty.2]
  rfl

/-- On the counterexample, the generic literal second hybrid is exactly the
already kernel-refuted `TranslatedSeed.printedSecondHybrid`. -/
theorem translatedSeed_printedSecondHybridRaw :
    printedSecondHybridRaw TranslatedSeed.window TranslatedSeed.shift
        TranslatedSeed.rawSeed TranslatedSeed.rawSeed =
      TranslatedSeed.printedSecondHybrid := by
  funext p
  cases hside : TranslatedSeed.window p with
  | false =>
      rw [printedSecondHybridRaw_of_false
        TranslatedSeed.window TranslatedSeed.shift
        TranslatedSeed.rawSeed TranslatedSeed.rawSeed hside]
      rfl
  | true =>
      have hp : p ≠ TranslatedSeed.origin := by
        intro hp
        subst p
        norm_num [TranslatedSeed.window, TranslatedSeed.origin] at hside
      have hpone : 1 ≤ p 0 := by
        simpa [TranslatedSeed.window] using hside
      have htranslated :
          p - (-TranslatedSeed.shift) ≠ TranslatedSeed.origin := by
        intro heq
        have hx := congrFun heq (0 : Fin 2)
        simp [TranslatedSeed.shift, TranslatedSeed.origin] at hx
        omega
      rw [printedSecondHybridRaw_of_true
        TranslatedSeed.window TranslatedSeed.shift
        TranslatedSeed.rawSeed TranslatedSeed.rawSeed hside]
      change TranslatedSeed.rawSeed p =
        TranslatedSeed.rawSeed (p - (-TranslatedSeed.shift))
      rw [TranslatedSeed.rawSeed_of_ne hp,
        TranslatedSeed.rawSeed_of_ne htranslated]

/-- **Printed Corollary 3.4 is false.**

Both source histories are the zero-placement seed run.  Their bond-forming
submovies are empty, both seed-shore hypotheses hold, but the printed second
hybrid translates the unique anchored seed tile and is not producible. -/
theorem printed_corollary_3_4_false :
    ¬ PrintedCorollaryThreeFour.{0} := by
  intro hliteral
  unfold PrintedCorollaryThreeFour at hliteral
  have houtputs :=
    hliteral TranslatedSeed.system TranslatedSeed.window
      TranslatedSeed.shift translatedSeedSource translatedSeedSource
      TranslatedSeed.seed_on_left_shore
      TranslatedSeed.seed_on_translated_left_shore
      translatedSeed_bond_submovies_agree
  rcases houtputs.2 with ⟨finish, hproduces, hraw⟩
  apply TranslatedSeed.printed_second_hybrid_not_producible
  refine ⟨finish, hproduces, ?_⟩
  calc
    finish.1 =
        printedSecondHybridRaw TranslatedSeed.window TranslatedSeed.shift
          (translatedSeedSource.resultRaw TranslatedSeed.system)
          (translatedSeedSource.resultRaw TranslatedSeed.system) := hraw
    _ = printedSecondHybridRaw TranslatedSeed.window TranslatedSeed.shift
          TranslatedSeed.rawSeed TranslatedSeed.rawSeed := by
        rw [translatedSeedSource_resultRaw]
    _ = TranslatedSeed.printedSecondHybrid :=
      translatedSeed_printedSecondHybridRaw

/-- **Printed Theorem 1.3 is false at its literal all-target scope.**
For every candidate fixed three-dimensional platform operated at temperature
one, pointwise intrinsic universality already fails for `AllATAM`, the class
of all packed two-dimensional aTAM systems.  Since `PointwiseUniversalAt`
forgets compiler computability, this semantic negation is stronger than merely
refuting a computable intrinsic-universality claim. -/
theorem printed_theorem_1_3_false
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬ PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3
      (AllATAM : PackedSystem.{0} 2 → Prop) :=
  Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3 platform

/-- The exact executable interface currently available in the repository is
also impossible at the printed all-target scope.  An `ExecutableCompiler`
together with `CoversUpTo ... AllATAM` would imply
`PointwiseUniversalAt ... AllATAM`, contradicting
`printed_theorem_1_3_false`.

This is the executable-interface consequence of the semantic statement
`printed_theorem_1_3_false` (it follows from it; no converse is claimed), and it
avoids inventing a nonexistent computable chooser on the heterogeneous carrier
`PackedSystem`. -/
theorem printed_executable_theorem_1_3_false
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬ ∃ (index : PlatformTileIndex platform)
        (admissible : CanonicalTargetCode 2 → Prop)
        (compiler : ExecutableCompiler platform index 1
          (Nat.zero_lt_succ 0) Blocks.SliceEmbedding.plane2In3 admissible),
      CoversUpTo admissible (AllATAM : PackedSystem.{0} 2 → Prop) := by
  rintro ⟨index, admissible, compiler, hcoverage⟩
  exact printed_theorem_1_3_false platform
    (ExecutableCompiler.coversUpTo_pointwiseUniversalAt compiler hcoverage)

end

end PrintedErrata
end Negative
end Tile
