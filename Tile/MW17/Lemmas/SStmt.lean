/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SKey
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16: the data of Lemma S (ANSWER-d8 §6), as Prop structures

`SCommon`: the hypotheses on `P`, its record `R`, the first live path `L` and the live path `Y`
(with the replay of `E = P[0..k] D°` over `α` stopping).  `SEarlier`: the earlier record
`(P', R')` with its replayed prefix `F'`, which meets the stop cell.  `OrientEntry`/`LineEntry`:
the entry of (S-ii).  `Case2Data`/`Case1Data`: the two outcomes of the last-contact analysis.
Statements only; the proofs are the modules `SOrient`, `SSetup`, `SCase1`, `SCase2`, `LemmaS`.
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

/-- The record prefix `E = P[0..k] D_{0..|D|-2}`. -/
def Epre {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P) :
    List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.dropLast

/-- The depth `t_P`: `λ^ε_t` is the line of glue `k`. -/
noncomputable def tdep {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) : ℕ :=
  depthAt (ell2 S m) R.s (mid2 P R.k 0)

/-- Hypotheses of Lemma S on `P`, `R`, `L`, `Y`, and the stopped replay of `E` over `α`. -/
structure SCommon (S : System 2 Label) (m : ℕ+) (α : RawAssembly 2 (GluePort Label)) (w : ℕ)
    (tie : List (PTile Label) → List (PTile Label) → Prop) (L P : List (PTile Label))
    (R : Record S m P) (Y : List (PTile Label)) : Prop where
  below : ∀ q, S.seed q ≠ none → q 1 < hHeight m
  first : MinDepth.IsFirst (ell2 S m) w tie (MinDepth.Live S m α) L
  tw : tdep R ≤ w
  inclass : InClass (ell2 S m) P (tdep R) L
  live : Y ∈ MinDepth.Live S m α
  pre : ∀ i, i ≤ R.k → tl Y i = tl P i
  succ : ps Y (R.k + 1) = ps R.D 0
  vis : Visible Y R.k
  yclass : InClass (ell2 S m) P (tdep R) Y
  stop : (replayed α (Epre R)).length < (Epre R).length
  comp : ¬ ConflictsWith Y (replayAsm α (Epre R))

/-- The earlier record `R'` of `P'`, its replayed prefix `F'` (contained in `α`, containing
`E'[0..k'+1]`) and the stop cell of `E` lying on `F'`. -/
structure SEarlier (S : System 2 Label) (m : ℕ+) (α : RawAssembly 2 (GluePort Label))
    (E : List (PTile Label)) {P' : List (PTile Label)} (R' : Record S m P')
    (F' : List (PTile Label)) : Prop where
  pre : F' <+: Epre R'
  inα : ∀ a, a ∈ F' → α a.1 = some a.2
  len : R'.k + 2 ≤ F'.length
  cell : ∃ i, i < F'.length ∧ ps F' i = ps E (replayed α E).length

/-- (S-ii), orientation entry: `y_1` agrees, `P'` goes east (`+`), `P` goes west (`-`). -/
def OrientEntry {S : System 2 Label} {m : ℕ+} {P P' : List (PTile Label)}
    (R : Record S m P) (R' : Record S m P') : Prop :=
  y (ell2 S m) P' 1 = y (ell2 S m) P 1 ∧ R'.s = .plus ∧ R.s = .minus

/-- (S-ii), line entry `y_{s1}`: keys agree before it, `P'` strictly larger there. -/
def LineEntry {S : System 2 Label} {m : ℕ+} {P P' : List (PTile Label)}
    (R : Record S m P) (R' : Record S m P') (s1 : ℕ) : Prop :=
  1 ≤ s1 ∧ s1 ≤ tdep R ∧ s1 ≤ tdep R' ∧ (2 ≤ s1 → R'.s = R.s) ∧
    (∀ s, 1 ≤ s → s < s1 → y (ell2 S m) P' s = y (ell2 S m) P s) ∧
    y (ell2 S m) P s1 < y (ell2 S m) P' s1

/-- Case (2) of the last-contact analysis: `b` is the last index of `Y` on a cell of `F'`
(`ps Y b = ps F' v`), and `b` is after the lowest glue `p ≤ k` of `P` on the line `λ^ε_{s1}`. -/
def Case2Data {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (F' Y : List (PTile Label)) (s1 : ℕ) : Prop :=
  ∃ b v : ℕ, v < F'.length ∧ b < Y.length ∧ ps Y b = ps F' v ∧
    (∀ y a, b < y → y < Y.length → a < F'.length → ps Y y ≠ ps F' a) ∧
    ∃ p, p ≤ R.k ∧ VisibleGlueOn P (Profile.lam2 (ell2 S m) R.s s1) p ∧ p < b

/-- Case (1) of the last-contact analysis: `Y_j = E_r` with `p < r < u ≤ c`, no later cell of
`Y` on `E[p..u]`, and the tail leaves `E` at `r` on the `ε`-turn side
(`σ = sign ε`; the turn index of `E_{r+1}` is below that of `Y_{j+1}` iff `σ = 1`). -/
def Case1Data {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (α : RawAssembly 2 (GluePort Label)) (Y : List (PTile Label)) : Prop :=
  ∃ p u r j : ℕ, p ≤ R.k ∧ p < r ∧ r < u ∧ u ≤ (replayed α (Epre R)).length ∧
    j + 1 < Y.length ∧ ps Y j = ps (Epre R) r ∧
    (∀ j', j < j' → j' < Y.length → ∀ i, p ≤ i → i ≤ u → ps Y j' ≠ ps (Epre R) i) ∧
    (tauIndex (ps (Epre R) (r - 1) - ps (Epre R) r) (ps (Epre R) (r + 1) - ps (Epre R) r) <
        tauIndex (ps (Epre R) (r - 1) - ps (Epre R) r) (ps Y (j + 1) - ps (Epre R) r) ↔
      Profile.sign R.s = 1)

end MW17.LemmaS
