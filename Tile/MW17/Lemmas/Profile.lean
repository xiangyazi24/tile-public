/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.ATAM.Paths.Compatible
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F15: lines, profile, key with +inf, classes, replay, MIN-DEPTH (ANSWER-d6 §1.3, §1.5, §7)

Definitions only, with the elementary facts that pin them down.  The line `l` is given by its
doubled abscissa `x2` (in the instance `x2 = ell2 S m`, an odd number).

* §1.3 lines: `lam2 x2 ε s` is the doubled abscissa of `λ^ε_s = l + ε (s - 1)`.
* §1.3 profile: `eps x2 P` is the direction of `P`'s lowest glue on `l` (`plus` if there is
  none); `yOn P x2 ∈ WithTop ℤ` is the doubled height `mid2 · 1` of `P`'s lowest glue on the line
  `x2`, `⊤` (= +inf) if there is none; `y x2 P s := yOn P (lam2 x2 (eps x2 P) s)`.  Doubling is
  order-preserving, and only the order of heights is ever used.
* §1.3 key: `key x2 w P = [y_1, ε, y_2, …, y_w]`, compared by `KeyBefore` lexicographically with
  the larger entry earlier (`plus` is coded `1`, `minus` `0`, so `+` is earlier).
* §1.3 class: `InClass x2 P t X` iff `ε(X) = ε(P)` and `y_s(X) = y_s(P)` for `1 ≤ s ≤ t`.
* §1.5 replay: `replayed α E` is the longest prefix of `E` none of whose cells holds a different
  tile in `α` (tiles already present are skipped, the first contradicted tile stops it);
  `replayAsm α E = α + asm(F)`.
* §7 MIN-DEPTH: `MinDepth.stage` with the fixed record choice `rec P = (ε_P, k_P, D_P)` (H4):
  `stage 0 = σ`; at stage `n+1`, if `Live(α_n)` is empty nothing changes; otherwise `L` is the
  first element of `Live(α_n)` (key order, ties by the fixed total order `tie`), `P` an element of least
  depth of `Cand = {P' ∈ Live(α_n) : L ∈ [P']_{t(P')}}`, and `α_{n+1} = replayAsm α_n E_P`.

Consumers (ANSWER-d6 §16): F16 (Claim U, Lemmas T, N, S), F17 (combination theorem).
-/

namespace MW17.Profile

open Tile Tile.ATAM Tile.ATAM.Paths MW17

variable {Label : Type*} [DecidableEq Label]

/-! ## Lines -/

/-- `ε` as `±1`. -/
def sign : Side → ℤ
  | .plus => 1
  | .minus => -1

/-- Doubled abscissa of `λ^ε_s = l + ε (s - 1)`. -/
def lam2 (x2 : ℤ) (e : Side) (s : ℕ) : ℤ := x2 + 2 * sign e * ((s : ℤ) - 1)

theorem lam2_one (x2 : ℤ) (e : Side) : lam2 x2 e 1 = x2 := by
  simp [lam2]

/-- Depth of a glue with doubled abscissa `x`: the `t` with `λ^ε_t` through it. -/
def depthAt (x2 : ℤ) (e : Side) (x : ℤ) : ℕ := (sign e * (x - x2) / 2 + 1).toNat

theorem depthAt_lam2 (x2 : ℤ) (e : Side) {t : ℕ} (ht : 1 ≤ t) :
    depthAt x2 e (lam2 x2 e t) = t := by
  cases e <;> simp only [depthAt, lam2, sign] <;> omega

/-! ## Profile -/

open Classical in
/-- `ε(P)`: the direction of `P`'s lowest glue on `l`; `plus` if `P` has no glue on `l`. -/
noncomputable def eps (x2 : ℤ) (P : List (PTile Label)) : Side :=
  if ∃ i, VisibleGlueOn P x2 i ∧ OutputDir P i west then .minus else .plus

open Classical in
/-- Doubled height of `P`'s lowest glue on the line of doubled abscissa `x2`; `⊤` if none. -/
noncomputable def yOn (P : List (PTile Label)) (x2 : ℤ) : WithTop ℤ :=
  if h : ∃ i, VisibleGlueOn P x2 i then ((mid2 P h.choose 1 : ℤ) : WithTop ℤ) else ⊤

/-- `y_s(P)`. -/
noncomputable def y (x2 : ℤ) (P : List (PTile Label)) (s : ℕ) : WithTop ℤ :=
  yOn P (lam2 x2 (eps x2 P) s)

omit [DecidableEq Label] in
/-- Two lowest glues on one line have the same height. -/
theorem mid2_eq_of_visibleGlueOn {P : List (PTile Label)} {x2 : ℤ} {i j : ℕ}
    (hi : VisibleGlueOn P x2 i) (hj : VisibleGlueOn P x2 j) : mid2 P i 1 = mid2 P j 1 := by
  by_cases hij : i = j
  · rw [hij]
  · have h1 := hi.2.2 j hj.1 (Ne.symm hij) hj.2.1
    have h2 := hj.2.2 i hi.1 hij hi.2.1
    omega

omit [DecidableEq Label] in
theorem yOn_eq {P : List (PTile Label)} {x2 : ℤ} {i : ℕ} (hi : VisibleGlueOn P x2 i) :
    yOn P x2 = ((mid2 P i 1 : ℤ) : WithTop ℤ) := by
  have h : ∃ i, VisibleGlueOn P x2 i := ⟨i, hi⟩
  rw [yOn, dif_pos h, mid2_eq_of_visibleGlueOn h.choose_spec hi]

omit [DecidableEq Label] in
theorem yOn_eq_top {P : List (PTile Label)} {x2 : ℤ} (h : ¬ ∃ i, VisibleGlueOn P x2 i) :
    yOn P x2 = ⊤ := by
  rw [yOn, dif_neg h]

omit [DecidableEq Label] in
theorem yOn_ne_top_iff {P : List (PTile Label)} {x2 : ℤ} :
    yOn P x2 ≠ ⊤ ↔ ∃ i, VisibleGlueOn P x2 i := by
  constructor
  · intro h
    by_contra hn
    exact h (yOn_eq_top hn)
  · rintro ⟨i, hi⟩
    rw [yOn_eq hi]
    exact WithTop.coe_ne_top

omit [DecidableEq Label] in
theorem y_one (x2 : ℤ) (P : List (PTile Label)) : y x2 P 1 = yOn P x2 := by
  simp [y, lam2_one]

/-! ## Key -/

/-- Coding of the orientation entry: `plus` (earlier) above `minus`. -/
def code : Side → WithTop ℤ
  | .plus => 1
  | .minus => 0

/-- `key(P) = (y_1(P), ε(P), y_2(P), …, y_w(P))`. -/
noncomputable def key (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) : List (WithTop ℤ) :=
  y x2 P 1 :: code (eps x2 P) :: (List.range (w - 1)).map (fun r => y x2 P (r + 2))

omit [DecidableEq Label] in
theorem key_length (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) :
    (key x2 w P).length = w - 1 + 2 := by
  simp [key]

/-- `P` is strictly earlier than `Q` in the key order: lexicographic, larger entry earlier. -/
def KeyBefore (x2 : ℤ) (w : ℕ) (P Q : List (PTile Label)) : Prop :=
  List.Lex (fun a b : WithTop ℤ => b < a) (key x2 w P) (key x2 w Q)

/-- The fixed total order on paths: key order, equal keys ordered by the fixed total order
`tie` (a parameter: §1.3 only says "a fixed total order"). -/
def Before (x2 : ℤ) (w : ℕ) (tie : List (PTile Label) → List (PTile Label) → Prop)
    (P Q : List (PTile Label)) : Prop :=
  KeyBefore x2 w P Q ∨ (key x2 w P = key x2 w Q ∧ tie P Q)

/-! ## Classes -/

/-- `X ∈ [P]_t` (membership in `PU` is required separately): same orientation, same
`y_1, …, y_t`. -/
def InClass (x2 : ℤ) (P : List (PTile Label)) (t : ℕ) (X : List (PTile Label)) : Prop :=
  eps x2 X = eps x2 P ∧ ∀ s, 1 ≤ s → s ≤ t → y x2 X s = y x2 P s

omit [DecidableEq Label] in
theorem inClass_refl (x2 : ℤ) (P : List (PTile Label)) (t : ℕ) : InClass x2 P t P :=
  ⟨rfl, fun _ _ _ => rfl⟩

omit [DecidableEq Label] in
theorem InClass.mono {x2 : ℤ} {P X : List (PTile Label)} {t t' : ℕ} (h : InClass x2 P t X)
    (ht : t' ≤ t) : InClass x2 P t' X :=
  ⟨h.1, fun s h1 h2 => h.2 s h1 (h2.trans ht)⟩

omit [DecidableEq Label] in
theorem InClass.symm {x2 : ℤ} {P X : List (PTile Label)} {t : ℕ} (h : InClass x2 P t X) :
    InClass x2 X t P :=
  ⟨h.1.symm, fun s h1 h2 => (h.2 s h1 h2).symm⟩

omit [DecidableEq Label] in
theorem InClass.trans {x2 : ℤ} {P X Z : List (PTile Label)} {t : ℕ} (h : InClass x2 P t X)
    (h' : InClass x2 X t Z) : InClass x2 P t Z :=
  ⟨h'.1.trans h.1, fun s h1 h2 => (h'.2 s h1 h2).trans (h.2 s h1 h2)⟩

/-! ## Replay (§1.5) -/

open Classical in
/-- The replayed prefix `F` of `E` over `α`: the longest prefix none of whose cells holds a
different tile in `α`. -/
noncomputable def replayed (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    List (PTile Label) :=
  E.takeWhile (fun a => decide (α a.1 = none ∨ α a.1 = some a.2))

/-- `α + asm(F)`: the cells of `α` are kept, the replayed tiles fill the others. -/
noncomputable def replayAsm (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    RawAssembly 2 (GluePort Label) := fun p =>
  match α p with
  | some x => some x
  | none => TypedWord.asm (replayed α E) p

theorem replayed_prefix (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    replayed α E <+: E :=
  List.takeWhile_prefix _

theorem replayed_agree (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    ∀ a ∈ replayed α E, α a.1 = none ∨ α a.1 = some a.2 := by
  intro a ha
  have h := List.all_eq_true.mp (List.all_takeWhile (l := E)
    (p := fun a : PTile Label => decide (α a.1 = none ∨ α a.1 = some a.2))) a ha
  simpa using h

/-- The element just after `l.takeWhile p` fails `p`. -/
theorem takeWhile_stop {β : Type*} (p : β → Bool) :
    ∀ (l : List β) (h : (l.takeWhile p).length < l.length),
      p (l[(l.takeWhile p).length]'h) = false
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · have h' : (l.takeWhile p).length < l.length := by
        simpa [List.takeWhile_cons_of_pos ha] using h
      have := takeWhile_stop p l h'
      simp only [List.takeWhile_cons_of_pos ha, List.length_cons, List.getElem_cons_succ]
      exact this
    · simp only [List.takeWhile_cons_of_neg ha, List.length_nil, List.getElem_cons_zero]
      simpa using ha

/-- The replay stops at the tile after the replayed prefix: its cell holds a different tile. -/
theorem replayed_stop (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label))
    (h : (replayed α E).length < E.length) :
    ∃ t, α (E[(replayed α E).length]).1 = some t ∧ t ≠ (E[(replayed α E).length]).2 := by
  have hstop := takeWhile_stop _ E h
  simp only [decide_eq_false_iff_not, not_or] at hstop
  obtain ⟨hnone, hne⟩ := hstop
  rcases hx : α (E[(replayed α E).length]).1 with _ | t
  · exact absurd hx hnone
  · exact ⟨t, rfl, fun h' => hne (hx.trans (congrArg some h'))⟩

theorem replayAsm_extends (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    Configuration.IsSubconfiguration α (replayAsm α E) := by
  intro p a hp
  simp [replayAsm, hp]

/-! ## MIN-DEPTH (§7) -/

namespace MinDepth

variable (S : System 2 Label) (m : ℕ+) (x2 : ℤ) (w : ℕ)
  (tie : List (PTile Label) → List (PTile Label) → Prop)
  (rec : List (PTile Label) → Side × ℕ × List (PTile Label))

/-- `Live(α)`: the h-successful paths with no conflict with `α`. -/
def Live (α : RawAssembly 2 (GluePort Label)) : Set (List (PTile Label)) :=
  {Q | HSuccessful S m Q ∧ ¬ ConflictsWith Q α}

/-- The record prefix `E = P[0..k] D°` of the chosen record. -/
def recPrefix (P : List (PTile Label)) : List (PTile Label) :=
  P.take ((rec P).2.1 + 1) ++ (rec P).2.2.dropLast

/-- The depth `t_P` of the chosen record: `λ^ε_t` is the line of glue `k`. -/
def depth (P : List (PTile Label)) : ℕ := depthAt x2 (rec P).1 (mid2 P (rec P).2.1 0)

/-- `L` is the first element of `A` in the fixed total order. -/
def IsFirst (A : Set (List (PTile Label))) (L : List (PTile Label)) : Prop :=
  L ∈ A ∧ ∀ Q ∈ A, Q ≠ L → Before x2 w tie L Q

/-- `Cand = {P' ∈ Live(α) : L ∈ [P']_{t(P')}}`. -/
def Cand (α : RawAssembly 2 (GluePort Label)) (L : List (PTile Label)) :
    Set (List (PTile Label)) :=
  {P' | P' ∈ Live S m α ∧ InClass x2 P' (depth x2 rec P') L}

open Classical in
/-- The path `P^{n+1}` chosen at a stage with assembly `α`; `none` when `Live(α)` is empty. -/
noncomputable def pick (α : RawAssembly 2 (GluePort Label)) : Option (List (PTile Label)) :=
  if h : ∃ L, IsFirst x2 w tie (Live S m α) L then
    if h' : ∃ P ∈ Cand S m x2 rec α h.choose,
        ∀ P' ∈ Cand S m x2 rec α h.choose, depth x2 rec P ≤ depth x2 rec P' then
      some h'.choose
    else none
  else none

/-- The stages `α_n` of MIN-DEPTH. -/
noncomputable def stage : ℕ → RawAssembly 2 (GluePort Label)
  | 0 => S.seed
  | n + 1 =>
    match pick S m x2 w tie rec (stage n) with
    | none => stage n
    | some P => replayAsm (stage n) (recPrefix rec P)

theorem stage_mono (n : ℕ) :
    Configuration.IsSubconfiguration (stage S m x2 w tie rec n) (stage S m x2 w tie rec (n + 1)) := by
  intro p a hp
  simp only [stage]
  cases pick S m x2 w tie rec (stage S m x2 w tie rec n) with
  | none => exact hp
  | some P => exact replayAsm_extends _ _ p a hp

end MinDepth

end MW17.Profile
