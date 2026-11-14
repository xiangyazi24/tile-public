/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Movies.SeededOmegaSplice
import Tile.Movies.SeededOmegaMixed

/-!
# The complete finite-or-omega Window Movie Lemma

The source Window Movie Lemma quantifies over two assembly sequences whose
lengths may each be finite or infinite.  The four mathematical cases are
proved in the seeded finite, omega/omega, and mixed modules.  This file gives
that family one source-facing quantifier: `SeededSource` stores either an
explicit finite placement run or a strict omega run, and
`seededWindowMovieLemma` dispatches all four combinations without adding a
clearance, fairness, singleton-seed, or planarity hypothesis.

The theorem states the strongest repair of the printed result.  The whole
finite seed must lie on the coherent retained shore in each frame, complete
time-zero-inclusive movies agree after coordinate normalization, and each
output is built independently in the natural frame of its anchored seed.
-/

namespace Tile
namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Finite-or-omega source histories -/

/-- A paper-facing assembly history from the fixed system seed.

The finite constructor retains the exact placement list and its
`PlacementRun`; the omega constructor retains a strict `Nat`-indexed run.
Keeping the witnesses, rather than only their result assemblies, is essential
because a window movie observes chronology. -/
inductive SeededSource (S : System d Label) where
  | finite (final : S.State) (placements : List S.Placement)
      (run : S.PlacementRun S.seedState placements final)
  | omega (run : S.OmegaSequence S.seedState)

namespace SeededSource

/-- The raw result observed at the end of a finite history or at the
pointwise-union limit of an omega history. -/
noncomputable def resultRaw (S : System d Label) : SeededSource S →
    RawAssembly d (GluePort Label)
  | .finite final _ _ => final.1
  | .omega run => run.limitRaw S

/-- Package the result of either history kind as a legal system state.  The
omega case uses the already proved inventory, assembly, and stability closure
of pointwise unions. -/
noncomputable def resultState (S : System d Label) : SeededSource S → S.State
  | .finite final _ _ => final
  | .omega run => run.limitState S

/-- Forgetting the state evidence from `resultState` yields exactly the raw
finite endpoint or omega union selected by `resultRaw`. -/
@[simp]
theorem resultState_val (S : System d Label) (source : SeededSource S) :
    (source.resultState S).1 = source.resultRaw S := by
  cases source <;> rfl

end SeededSource

/-! ## One agreement predicate for all four source combinations -/

/-- Complete time-zero-inclusive movie agreement for two finite-or-omega
histories.

The definition follows the exact source-kind split.  Finite/finite agreement
is equality of complete `SeededMovie`s; omega/omega agreement is cofinal
prefix agreement plus seed-event equality; a mixed case says the omega movie
eventually stabilizes to the translated finite movie.  In the omega-left case
the common mixed predicate is read in the right source's frame, hence the
reversed source order and translation `-translation`. -/
def SeededSourcesAgreeUpToTranslation (S : System d Label)
    (left right : SeededSource S) (window : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  match left, right with
  | .finite _ leftPlacements _, .finite _ rightPlacements _ =>
      seededMovieOf S leftPlacements window =
        (seededMovieOf S rightPlacements
          (window.translate translation)).translate (-translation)
  | .finite _ leftPlacements _, .omega rightRun =>
      MixedSeededMoviesAgreeUpToTranslation S leftPlacements window rightRun
        (window.translate translation) translation
  | .omega leftRun, .finite _ rightPlacements _ =>
      MixedSeededMoviesAgreeUpToTranslation S rightPlacements
        (window.translate translation) leftRun window (-translation)
  | .omega leftRun, .omega rightRun =>
      OmegaSeededMoviesAgreeUpToTranslation S leftRun rightRun window
        (window.translate translation) translation

/-! ## Source-facing strongest repair -/

/-- **Complete finite-or-omega Window Movie Lemma, strongest repaired form.**

Long edition, Lemma 3.3 (p. 15): "Let `α⃗ = (α_i | 0 ≤ i < l)` and
`β⃗ = (β_i | 0 ≤ i < m)`, with `l, m ∈ ℤ⁺ ∪ {∞}`, be assembly sequences in `T`
with results `α` and `β`, respectively.  Let `w` be a window that partitions
`α` into two configurations `α_L` and `α_R`, and `w' = w + c` be a translation
of `w` that partitions `β` into two configurations `β_L` and `β_R`. [...]
Then if `M_{α,w} = M_{β,w'}`, it is the case that the following two
assemblies are also producible: (1) the assembly `α_L β'_R = α_L ∪ β'_R` and
(2) the assembly `β'_L α_R = β'_L ∪ α_R`, where `β'_L = β_L − c` and
`β'_R = β_R − c`."  Here `SeededSource` covers both finite and infinite `l, m`;
the second output is stated in `β`'s frame, `β_L ∪ (α_R + c)`, because the
printed `β'_L` moves the fixed seed (errata E1).

For any two finite or strict omega histories from the same anchored seed,
coherent whole-seed shores and complete translated movie agreement make both
natural-frame hybrids producible.  The proof is a four-way elimination on the
source histories and invokes the corresponding previously verified scheduler;
it does not translate a completed production.  This is a certified
reimplementation of published Lemma 3.1 (long-edition Lemma 3.3), whose second
output and merge pseudocode require the repairs documented in `ERRATA.md` P6
and P7. -/
theorem seededWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededSourcesAgreeUpToTranslation S left right window
      translation) :
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) := by
  cases left with
  | finite leftFinal leftPlacements leftRun =>
      cases right with
      | finite rightFinal rightPlacements rightRun =>
          rcases finiteSeededWindowMovieLemma S window translation leftRun
              rightRun hseedLeft hseedRight hagrees with
            ⟨⟨first, hfirst, hfirstRaw⟩,
              ⟨second, hsecond, hsecondRaw⟩⟩
          exact
            ⟨⟨first, hfirst.toProduces S, hfirstRaw⟩,
              ⟨second, hsecond.toProduces S, hsecondRaw⟩⟩
      | omega rightRun =>
          simpa [SeededSource.resultRaw] using
            finiteLeftOmegaRightSeededWindowMovieLemma S window translation
              leftRun rightRun hseedLeft hseedRight hagrees
  | omega leftRun =>
      cases right with
      | finite rightFinal rightPlacements rightRun =>
          simpa [SeededSource.resultRaw] using
            omegaLeftFiniteRightSeededWindowMovieLemma S window translation
              leftRun rightRun hseedLeft hseedRight hagrees
      | omega rightRun =>
          simpa [SeededSource.resultRaw] using
            OmegaSynchronization.omegaSeededWindowMovieLemma S leftRun
              rightRun window translation hagrees hseedLeft hseedRight

end

end Movies
end Tile
