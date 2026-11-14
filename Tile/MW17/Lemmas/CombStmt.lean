/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F17: the statements of Lemmas REPLAY, T, N, S as Props (the inputs of Theorem C)

Statements only (no proofs).  `StmtReplay`, `StmtT`, `StmtN`, `StmtS` are exactly the statements
of `replay_ok`, `lemma_T`, `lemma_N`, `lemma_S` (ANSWER-d8 S26, S10, S11, S12).
-/

namespace MW17.Comb

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- `X° = P[0..k] D_0 X[q+2..]` of Lemma N. -/
def Xnorm {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (X : List (PTile Label)) (q : ℕ) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.take 1 ++ X.drop (q + 2)

/-- S26 (REPLAY): the replayed prefix of a low path growing from the seed, over a low producible
assembly, gives a low producible assembly. -/
def StmtReplay (S : System 2 Label) (m : ℕ+) : Prop :=
  S.TemperatureOne → (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
  ∀ {α : S.State}, S.Producible α → (∀ p ∈ α.1.support, p 1 < hHeight m) →
    ∀ {E : List (PTile Label)}, GrowsFrom S S.seedState E → NowhereHSuccessful m E →
      ∃ β : S.State, S.Producible β ∧ β.1 = replayAsm α.1 E ∧ ∀ p ∈ β.1.support, p 1 < hHeight m

/-- S10 (Lemma T). -/
def StmtT (S : System 2 Label) (m : ℕ+) : Prop :=
  (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
  ∀ {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)},
    HSuccessful S m X → (∀ i, i ≤ R.k → tl X i = tl P i) → ps X (R.k + 1) = ps R.D 0 →
    Visible X R.k → y (ell2 S m) X 1 = y (ell2 S m) P 1 →
    ConflictsWith X (TypedWord.asm (Epre R))

/-- S11 (Lemma N). -/
def StmtN (S : System 2 Label) (m : ℕ+) : Prop :=
  (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
  ∀ {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    (R : Record S m P),
    MinDepth.IsFirst (ell2 S m) w tie (MinDepth.Live S m α) L →
    P ∈ MinDepth.Live S m α → tdep R ≤ w → InClass (ell2 S m) P (tdep R) L →
    R.k + 2 ≤ (replayed α (Epre R)).length →
    ∀ {X : List (PTile Label)}, X ∈ MinDepth.Live S m (replayAsm α (Epre R)) →
    InClass (ell2 S m) P (tdep R) X →
    ∃ q, q + 1 < X.length ∧ tl X q = tl P R.k ∧ tl X (q + 1) = tl R.D 0 ∧
      (∀ i, q + 2 ≤ i → i < X.length → ∀ j, j ≤ R.k → ps X i ≠ ps P j) ∧
      Xnorm R X q ∈ MinDepth.Live S m (replayAsm α (Epre R)) ∧
      (∀ i, i ≤ R.k → tl (Xnorm R X q) i = tl P i) ∧
      ps (Xnorm R X q) (R.k + 1) = ps R.D 0 ∧
      Visible (Xnorm R X q) R.k ∧
      InClass (ell2 S m) P (tdep R) (Xnorm R X q)

/-- S12 (Lemma S), the whole statement (`hbelow` is the field `below` of `SCommon`): the three entries of (S-ii) are contradictory. -/
def StmtS (S : System 2 Label) (m : ℕ+) : Prop :=
  ∀ {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    (R : Record S m P) {Y : List (PTile Label)} {P' : List (PTile Label)} (R' : Record S m P')
    {F' : List (PTile Label)},
    SCommon S m α w tie L P R Y → SEarlier S m α (Epre R) R' F' →
    (OrientEntry R R' ∨ ∃ s1, LineEntry R R' s1) → False

end MW17.Comb
