/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.TranslateCancel
public import Tile.ATAM.TranslateForcedPrefixCancel
public import Tile.ATAM.ForcedPrefixAppend

@[expose] public section


/-!
# Forced prefixes from a recurrence stated in translated systems

A multi-generation gadget is proved one generation at a time, and each
generation is most conveniently stated in its own coordinate frame: the frame
in which the previous generation's endpoint, moved by a fixed vector `-v`, is
the new start.  The per-generation fact therefore lives in the successively
translated systems `S₀`, `translateSystem (-v) S₀`,
`translateSystem (-v) (translateSystem (-v) S₀)`, ….  What the assembly
argument needs, however, is a single forced prefix of the *one* fixed system
`S₀`, from the one fixed start `s₀`.

This file closes that gap generically, for any dimension and label type.

* `translateSystem_zero` and `translateSystem_translateSystem` make
  `translateSystem` an action of the displacement lattice on systems, so the
  `n`-fold generation shift collapses to `translateSystem (-(n • v)) S₀`
  (`translateSystem_neg_succ_nsmul`, `iterate_translateSystem_neg`).
* `System.castState` transports a legal state along an equality of systems
  without changing its raw configuration; `invariant_castState` transports any
  system-indexed predicate with it, and `ForcedPrefix.castSystem_state` records
  the state field of the existing `ForcedPrefix.castSystem`.
* `ForcedPrefix.placements` names the chronological placement list of a forced
  prefix, with `placements_append` and `placements_unnormalize_map`.
* `ForcedPrefix.ofTranslatedRecurrence` is the recurrence theorem.  From a step
  hypothesis quantified over **all** systems — "an invariant state of `S` starts
  a forced prefix of `S` whose endpoint, moved by `-v`, is an invariant state of
  `translateSystem (-v) S` one generation later" — it produces, for every `n`,
  one forced prefix of `S₀` from `s₀` whose endpoint, seen in the `n`-th frame,
  satisfies the invariant at generation `n`, and whose placement list is the
  concatenation of the per-generation lists returned to `S₀` coordinates.
  `ofTranslatedRecurrence_state` is the same without placement bookkeeping.

The intended consumer is the C4-3 R1 generation recurrence, where
`nextSystem S = translateSystem (-v) S` for a fixed vertical vector `v` and the
invariant is generation readiness together with future runtime vacancy.
-/

set_option autoImplicit false

namespace Tile

namespace Configuration

/-- Translation by the zero vector is the identity. -/
@[simp]
theorem translate_zero {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) :
    c.translate 0 = c := by
  funext p
  simp [translate]

/-- Successive translations add their displacement vectors.  The later
translation is the left summand, matching `Position.translate_translate`. -/
theorem translate_translate {d : ℕ} {α : Type*}
    (u v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate v).translate u = c.translate (u + v) := by
  funext p
  simp [translate, sub_sub]

end Configuration

namespace ATAM

open Tile.Geometry
open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Translation as a lattice action on systems -/

/-- Translating a system by the zero vector returns the same system. -/
@[simp]
theorem translateSystem_zero (S : System d Label) :
    translateSystem 0 S = S :=
  System.ext rfl rfl (Configuration.translate_zero S.seed) rfl

/-- Successive system translations compose to the translation by the sum,
with the later vector as the left summand. -/
theorem translateSystem_translateSystem (u v : Position d) (S : System d Label) :
    translateSystem u (translateSystem v S) = translateSystem (u + v) S :=
  System.ext rfl rfl (Configuration.translate_translate u v S.seed) rfl

/-- One more generation shift by `-v` after `n` of them is the `(n + 1)`-fold
shift of the fixed system. -/
theorem translateSystem_neg_succ_nsmul (v : Position d) (S : System d Label) (n : ℕ) :
    translateSystem (-v) (translateSystem (-(n • v)) S) =
      translateSystem (-((n + 1) • v)) S := by
  rw [translateSystem_translateSystem]
  exact congrArg (fun w => translateSystem w S) (by rw [succ_nsmul]; abel)

/-- Iterating the generation shift `n` times is the single shift by `-(n • v)`. -/
theorem iterate_translateSystem_neg (v : Position d) (S : System d Label) (n : ℕ) :
    (translateSystem (-v))^[n] S = translateSystem (-(n • v)) S := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, translateSystem_neg_succ_nsmul]

/-! ## Transport of states along an equality of systems -/

/-- Transport a legal state along an equality of systems.  The raw
configuration is unchanged (`castState_val`); only the legality proof is
re-typed.  `System.State` is an abbreviation for a subtype, so this is applied
explicitly rather than by dot notation. -/
def System.castState {S T : System d Label} (h : S = T) (s : S.State) : T.State :=
  h ▸ s

@[simp]
theorem System.castState_val {S T : System d Label} (h : S = T) (s : S.State) :
    (System.castState h s).1 = s.1 := by
  subst h
  rfl

@[simp]
theorem System.castState_rfl {S : System d Label} (s : S.State) :
    System.castState rfl s = s := rfl

/-- A system-indexed predicate on states transports along an equality of
systems. -/
theorem invariant_castState (I : (S : System d Label) → S.State → ℕ → Prop)
    {S T : System d Label} (h : S = T) {s : S.State} {n : ℕ} (hI : I S s n) :
    I T (System.castState h s) n := by
  subst h
  exact hI

/-- The raw configuration of a translated state is the translated raw
configuration. -/
@[simp]
theorem translateState_val (v : Position d) (S : System d Label) (s : S.State) :
    (translateState v S s).1 = s.1.translate v := rfl

/-- Translating a state by the zero vector is the identity up to the system
equality `translateSystem_zero`. -/
theorem translateState_zero (S : System d Label) (s : S.State) :
    translateState 0 S s = System.castState (translateSystem_zero S).symm s := by
  apply Subtype.ext
  simp

/-- Successive state translations compose to the translation by the sum, up to
the system equality `translateSystem_translateSystem`. -/
theorem translateState_translateState (u v : Position d) (S : System d Label) (s : S.State) :
    translateState u (translateSystem v S) (translateState v S s) =
      System.castState (translateSystem_translateSystem u v S).symm
        (translateState (u + v) S s) := by
  apply Subtype.ext
  simp [Configuration.translate_translate]

namespace ForcedPrefix

/-- The state field of a forced prefix transported along a system equality is
the transported state. -/
@[simp]
theorem castSystem_state {S T : System d Label} {N : ℕ} (h : S = T)
    (P : ForcedPrefix S N) (i : Fin (N + 1)) :
    (P.castSystem h).state i = System.castState h (P.state i) := by
  subst h
  rfl

/-! ## Placement lists -/

/-- The chronological list of recorded placements of a forced prefix.  This is
definitionally `List.ofFn` of the position/tile fields, the form used by
schedule-indexed station certificates. -/
def placements {S : System d Label} {N : ℕ} (P : ForcedPrefix S N) : List S.Placement :=
  List.ofFn fun i : Fin N => ({ position := P.pos i, tile := P.tile i } : S.Placement)

@[simp]
theorem placements_nil {S : System d Label} (s : S.State) :
    (nil s).placements = [] := by
  simp [placements]

/-- Concatenation of forced prefixes concatenates their placement lists. -/
theorem placements_append {S : System d Label} {M N : ℕ}
    (left : ForcedPrefix S M) (right : ForcedPrefix S N)
    (hjoin : left.state (Fin.last M) = right.state 0) :
    (append left right hjoin).placements = left.placements ++ right.placements := by
  simp only [placements, append, List.ofFn_add, Fin.append_right]
  apply congrArg (fun l => l ++
    List.ofFn (fun i : Fin N =>
      ({ position := right.pos i, tile := right.tile i } : S.Placement)))
  apply congrArg List.ofFn
  funext i
  change
    ({ position := Fin.append left.pos right.pos (Fin.castAdd N i),
       tile := Fin.append left.tile right.tile (Fin.castAdd N i) } : S.Placement) = _
  simp only [Fin.append_left]

/-- Returning an unnormalized prefix's placements to the shifted frame recovers
the original placement list. -/
theorem placements_unnormalize_map (w : Position d) {S : System d Label} {N : ℕ}
    (P : ForcedPrefix (translateSystem (-w) S) N) :
    (P.unnormalize w).placements.map (System.translatePlacement (-w) S) = P.placements := by
  simp only [placements, List.map_ofFn]
  congr 1
  funext i
  simp [System.translatePlacement]

/-! ## The recurrence theorem -/

/-- **Forced prefixes from a translated recurrence.**

`I S s n` is the generation invariant: state `s` of system `S` is ready to
start generation `n`.  `Q S l n` is any bookkeeping predicate on the placement
list generation `n` produces in its own frame (for instance, that it equals a
computed schedule).  The step hypothesis is quantified over every system,
because it is applied to the successively translated systems.

The conclusion is one forced prefix of the fixed system `S₀` from `s₀` whose
endpoint, moved by `-(n • v)` into the `n`-th frame, satisfies `I` at generation
`n`.  Its placement list is the concatenation of `n` blocks, and the `k`-th
block, moved by `-(k • v)` into the `k`-th frame, satisfies `Q` at generation
`k`.

Proof: induction on `n`.  Generation `n` is run in the frame
`translateSystem (-(n • v)) S₀`; its forced prefix is returned to `S₀` by
`ForcedPrefix.unnormalize`, appended to the prefix accumulated so far, and the
endpoint invariant is transported along `translateSystem_neg_succ_nsmul`. -/
theorem ofTranslatedRecurrence
    (I : (S : System d Label) → S.State → ℕ → Prop)
    (Q : (S : System d Label) → List S.Placement → ℕ → Prop)
    (v : Position d)
    (step : ∀ (S : System d Label) (s : S.State) (n : ℕ), I S s n →
      ∃ (L : ℕ) (F : ForcedPrefix S L), F.state 0 = s ∧ Q S F.placements n ∧
        I (translateSystem (-v) S) (translateState (-v) S (F.state (Fin.last L))) (n + 1))
    (S₀ : System d Label) (s₀ : S₀.State) (h₀ : I S₀ s₀ 0) (n : ℕ) :
    ∃ (L : ℕ) (F : ForcedPrefix S₀ L),
      F.state 0 = s₀ ∧
      I (translateSystem (-(n • v)) S₀)
        (translateState (-(n • v)) S₀ (F.state (Fin.last L))) n ∧
      ∃ gens : Fin n → List S₀.Placement,
        F.placements = (List.ofFn gens).flatten ∧
        ∀ k : Fin n,
          Q (translateSystem (-((k : ℕ) • v)) S₀)
            ((gens k).map (System.translatePlacement (-((k : ℕ) • v)) S₀)) k := by
  induction n with
  | zero =>
    refine ⟨0, nil s₀, rfl, ?_, Fin.elim0, ?_, fun k => k.elim0⟩
    · have hv : (-((0 : ℕ) • v) : Position d) = 0 := by simp
      rw [hv, translateState_zero]
      exact invariant_castState I _ h₀
    · simp
  | succ n ih =>
    obtain ⟨L, F, hF0, hI, gens, hgens, hQ⟩ := ih
    obtain ⟨L', G, hG0, hQG, hI'⟩ := step _ _ n hI
    have hjoin : F.state (Fin.last L) = (G.unnormalize (n • v)).state 0 := by
      apply Subtype.ext
      rw [unnormalize_raw, hG0, translateState_val, Configuration.translate_neg_left]
    refine ⟨L + L', append F (G.unnormalize (n • v)) hjoin, ?_, ?_,
      Fin.snoc gens (G.unnormalize (n • v)).placements, ?_, ?_⟩
    · rw [append_state_zero]
      exact hF0
    · rw [append_state_last]
      have hcast := invariant_castState I (translateSystem_neg_succ_nsmul v S₀ n) hI'
      have hvec : -((n + 1) • v) + n • v = -v := by
        rw [succ_nsmul]
        abel
      have heq :
          translateState (-((n + 1) • v)) S₀ ((G.unnormalize (n • v)).state (Fin.last L')) =
            System.castState (translateSystem_neg_succ_nsmul v S₀ n)
              (translateState (-v) (translateSystem (-(n • v)) S₀) (G.state (Fin.last L'))) := by
        apply Subtype.ext
        simp only [System.castState_val, translateState_val, unnormalize_raw,
          Configuration.translate_translate]
        rw [hvec]
      rw [heq]
      exact hcast
    · rw [placements_append, hgens, List.ofFn_succ']
      simp
    · intro k
      induction k using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        change Q (translateSystem (-(n • v)) S₀)
          ((G.unnormalize (n • v)).placements.map (System.translatePlacement (-(n • v)) S₀)) n
        rw [placements_unnormalize_map]
        exact hQG
      | cast j =>
        rw [Fin.snoc_castSucc]
        exact hQ j

/-- The recurrence theorem without placement bookkeeping: an all-systems step
hypothesis on the invariant alone yields one forced prefix of `S₀` whose
endpoint, moved into the `n`-th frame, satisfies the invariant at generation
`n`. -/
theorem ofTranslatedRecurrence_state
    (I : (S : System d Label) → S.State → ℕ → Prop)
    (v : Position d)
    (step : ∀ (S : System d Label) (s : S.State) (n : ℕ), I S s n →
      ∃ (L : ℕ) (F : ForcedPrefix S L), F.state 0 = s ∧
        I (translateSystem (-v) S) (translateState (-v) S (F.state (Fin.last L))) (n + 1))
    (S₀ : System d Label) (s₀ : S₀.State) (h₀ : I S₀ s₀ 0) (n : ℕ) :
    ∃ (L : ℕ) (F : ForcedPrefix S₀ L),
      F.state 0 = s₀ ∧
      I (translateSystem (-(n • v)) S₀)
        (translateState (-(n • v)) S₀ (F.state (Fin.last L))) n := by
  obtain ⟨L, F, hF0, hI, -⟩ :=
    ofTranslatedRecurrence I (fun _ _ _ => True) v
      (fun S s n h => by
        obtain ⟨L, F, hF0, hI⟩ := step S s n h
        exact ⟨L, F, hF0, trivial, hI⟩)
      S₀ s₀ h₀ n
  exact ⟨L, F, hF0, hI⟩

end ForcedPrefix

end ATAM
end Tile

namespace Tile.ATAM
#print axioms Configuration.translate_zero
#print axioms Configuration.translate_translate
#print axioms translateSystem_zero
#print axioms translateSystem_translateSystem
#print axioms translateSystem_neg_succ_nsmul
#print axioms iterate_translateSystem_neg
#print axioms System.castState_val
#print axioms invariant_castState
#print axioms translateState_zero
#print axioms translateState_translateState
#print axioms ForcedPrefix.castSystem_state
#print axioms ForcedPrefix.placements_append
#print axioms ForcedPrefix.placements_unnormalize_map
#print axioms ForcedPrefix.ofTranslatedRecurrence
#print axioms ForcedPrefix.ofTranslatedRecurrence_state
end Tile.ATAM
