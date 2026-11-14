/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFactsOfEP
import Tile.MW17.Lemmas.F12Search
import Tile.MW17.Lemmas.F13Records
import Tile.MW17.Lemmas.LemmaT
import Tile.MW17.Lemmas.GrowsProduced
import Tile.MW17.Lemmas.SeedBelow
import Tile.MW17.Lemmas.RepLemma58
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v

variable {Label : Type v} [DecidableEq Label]

/-- **MW17 Lemma 5.10 (Pumping or enclosing any h-successful path), plain printed form.**
Hypotheses: `P ∈ P_U` h-successful, `i, j, ℓ` as in Lemma 5.8 (side `s`).  Conclusion: 1. an assemblable
path leaving the simulation zone, or 2. an enclosing branch `D` for `P` at some `k ∈ {i, j}` with
(i) `P_{0..k} D_{0..|D|-2}` assemblable (inside `EnclosingBranch`), nowhere-h-successful, same visible
glue on `ℓ` as `P`; (ii) for all paths `R` and `a ≤ |D|-2` such that `P_{0..k} D_{0..a} R` is h-successful and
turns right (left) from `P_{0..k} D_{0..|D|-2}`, `glue(P_k P_{k+1})` is not visible relative to it or `R` has a
lower visible glue on `ℓ` than `P`.  (Unlike `lemma_5_10_fullvis` there is no extra
`Visible (P_{0..k} D) k` conjunct.) -/
theorem lemma_5_10_plain
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m
            (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) := by
  rcases lemma_5_10_fullvis S htemp N hN m hEP P hP s hvis i j hij with h | h
  · exact Or.inl h
  · obtain ⟨k, hk, D, h1, h2, h3, h4, -⟩ := h
    exact Or.inr ⟨k, hk, D, h1, h2, h3, h4⟩


/-! ## Theorem 5.11 -/

/-- Every abscissa in a record's cut interval lies far enough right of the seed (copy of the private
`MW17.F13.interval_lower_bound`). -/
theorem interval_lower_bound'
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    {s : Side} {k : ℕ} (hwin : InWindow S m P s k)
    (x2 : ℤ)
    (hx : match s with
      | .plus => ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0
      | .minus => mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m) :
    4 * (m : ℤ) + 1 ≤ x2 := by
  have hmpos : 0 < (m : ℤ) := by
    have hm := scaleInt_pos m
    change 0 < (m : ℤ) at hm
    exact hm
  have hcard0 : 0 ≤ (S.tileSet.card : ℤ) := by
    positivity
  cases s with
  | plus =>
      change ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0 at hx
      have hfactor0 : 0 ≤ 3 * (m : ℤ) + 1 := by omega
      have hprod0 :
          0 ≤ (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) :=
        mul_nonneg hcard0 hfactor0
      have hell : 4 * (m : ℤ) + 1 ≤ ell2 S m := by
        unfold ell2
        nlinarith [hprod0]
      exact le_trans hell hx.1
  | minus =>
      change
        ell2 S m -
            2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) ≤
              mid2 P k 0 ∧
          mid2 P k 0 < ell2 S m at hwin
      change mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m at hx
      calc
        4 * (m : ℤ) + 1 =
            ell2 S m -
              2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) := by
                unfold ell2
                ring
        _ ≤ mid2 P k 0 := hwin.1
        _ ≤ x2 := hx.1

/-- **MW17 Theorem 5.11.** Let `P ∈ P_U` be h-successful.  Then either there is a producible assembly
`α ∈ A[U]` with tiles outside the simulation zone, or there is an assemblable nowhere-h-successful path
`E = P_{0..k} D_{0..|D|-2}` that conflicts with `P` (so that no producible assembly contains both `E` and `P`,
i.e. `σ ∪ asm(E)` prevents `P` from growing), where `D` is constructed as in Lemma 5.10 for the data
`s, i, j, ℓ` of Lemma 5.8 and `k ∈ {i, j}`. -/
theorem thm_5_11
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P) :
    (∃ α : S.State, S.Producible α ∧ ∃ p ∈ α.1.support, p ∉ simulationZone m N) ∨
    ∃ (s : Side) (i j : ℕ), VisibleOnEllIn S m P s ∧ Lemma58Pair S m P s i j ∧
      ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
        EnclosingBranch S m P k D ∧
        GrowsFrom S S.seedState (P.take (k + 1) ++ D.dropLast) ∧
        NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
        SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
        (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
          HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
          TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
            (P.take (k + 1) ++ D) →
          ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
            LowerVisibleGlueOnEll S m
              (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
        PathsConflict P (P.take (k + 1) ++ D.dropLast) ∧
        ∀ β : S.State, S.Producible β →
          (∀ a ∈ P.take (k + 1) ++ D.dropLast, β.1 a.1 = some a.2) →
          ¬ (∀ a ∈ P, β.1 a.1 = some a.2) := by
  classical
  obtain ⟨R0⟩ := F13.record_exists S htemp N hN m hEP P hP
  obtain ⟨s, hvis⟩ : ∃ s, VisibleOnEllIn S m P s := ⟨R0.s, R0.vis⟩
  obtain ⟨i, j, hpair, hwinI, hwinJ⟩ :=
    Rep58.lemma_5_8_window_proof S htemp N hN m hEP P hP s hvis
  rcases lemma_5_10_fullvis S htemp N hN m hEP P hP s hvis i j hpair with
    hout | hbranch
  · left
    obtain ⟨Q, hQ, hQout⟩ := hout
    obtain ⟨β, hβ, hβQ⟩ := GrowsProduced.growsFrom_seed_producible S htemp hQ
    obtain ⟨a, haQ, hanot⟩ := hQout
    refine ⟨β, hβ, a.1, ?_, hanot⟩
    have : β.1 a.1 = some a.2 := hβQ a haQ
    show a.1 ∈ β.1.support
    unfold Configuration.support
    simp [this]
  · right
    obtain ⟨k, hk, D, hencl, hlow, hsame, hturn, hfull⟩ := hbranch
    have hvside : VSide P s k := by
      rcases hk with rfl | rfl
      · exact hpair.2.2.2.2.1
      · exact hpair.2.2.2.2.2.1
    have hwinK : InWindow S m P s k := by
      rcases hk with rfl | rfl
      · exact hwinI
      · exact hwinJ
    obtain ⟨hrec, hk', hD'⟩ : ∃ R : Record S m P, R.k = k ∧ R.D = D := by
      cases s with
      | plus =>
        exact ⟨{ s := .plus
                 k := k
                 D := D
                 vis := hvis
                 encl := hencl
                 low := hlow
                 same := hsame
                 turn := hturn
                 cut := ⟨hvside, hwinK.1⟩
                 full := hfull
                 clear := fun x2 hx => Rep58.seedClearOf_of_ge S htemp N hN m hEP x2
                   (interval_lower_bound' hwinK x2 hx) }, rfl, rfl⟩
      | minus =>
        exact ⟨{ s := .minus
                 k := k
                 D := D
                 vis := hvis
                 encl := hencl
                 low := hlow
                 same := hsame
                 turn := hturn
                 cut := ⟨hvside, hwinK.2⟩
                 full := hfull
                 clear := fun x2 hx => Rep58.seedClearOf_of_ge S htemp N hN m hEP x2
                   (interval_lower_bound' hwinK x2 hx) }, rfl, rfl⟩
    obtain ⟨-, -, -, -, -, -, -, hgrow, hpsD, -, -, -⟩ := id hencl
    have hbelow := SeedBelow.seed_lt_hHeight S N m hEP
    have hT := LemmaTN.lemma_T hbelow hrec hP (fun _ _ => rfl)
      (by rw [hk', hD']; exact hpsD.symm) (by rw [hk']; exact hvside.1) rfl
    simp only [LemmaS.Epre, hk', hD'] at hT
    refine ⟨s, i, j, hvis, hpair, k, hk, D, hencl, hgrow, hlow, hsame, hturn, ?_, ?_⟩
    · obtain ⟨a, haP, t, hat, hne⟩ := hT
      obtain ⟨hmem⟩ := (⟨Paths.TypedWord.mem_of_asm_eq_some hat⟩ : Nonempty _)
      exact ⟨a, haP, (a.1, t), hmem, rfl, fun h => hne h.symm⟩
    · intro β _ hE hPβ
      obtain ⟨a, haP, t, hat, hne⟩ := hT
      have hmem := Paths.TypedWord.mem_of_asm_eq_some hat
      have h1 := hE _ hmem
      have h2 := hPβ a haP
      simp only at h1
      rw [h1] at h2
      exact hne (Option.some.inj h2)

end MW17
