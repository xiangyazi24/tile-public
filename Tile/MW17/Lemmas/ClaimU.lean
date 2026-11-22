/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.CurveKit
import Tile.MW17.Lemmas.RepKey
import Tile.MW17.Lemmas.Profile
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16, Claim U core (ANSWER-d7 §3)

Abstract setting: a simple lattice path `c 0, …, c (len-1)`, glue `p1` (direction `σ`, on the
line `Xl`, height `Yl`, not above the other glues of `c` on `Xl`) and glue `k > p1` (same
direction, on `Xk`, not above the other glues on `Xk`).  The closed curve
`Γ = (Xl, ↑ up to Yl) · c[p1 + ½ .. k + ½] · (Xk, ↓ down to the bottom) · bottom row`
is simple.  The tail `c (k+1), …` avoids `Γ` and starts outside it (corner at `mid g_k`);
a point of a line `X` strictly between `Xl` and `Xk` below every glue of `c[p1..k]` on `X`
is inside (bottom step).  Hence no glue of the tail on `X` lies below those glues: `coreU`.
The joining half-edge `[c k, mid g_k]` is part of `Γ`; only glues `j ≥ k + 1` are claimed
(the source analysis §4.3).
-/

namespace MW17.ClaimU

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Planar MW17.Curve MW17.Curve.Seg

/-- Hypotheses of the Claim U core. -/
structure UHyp (c : ℕ → MW17.Pos) (len p1 k : ℕ) (σ Xl Yl Xk Yk M : ℤ) : Prop where
  hσ : σ = 1 ∨ σ = -1
  hadj : ∀ i, i + 1 < len → Nbr (c i) (c (i + 1))
  hinj : ∀ i j, i < len → j < len → c i = c j → i = j
  hp1k : p1 < k
  hk : k + 1 < len
  hg1 : c (p1 + 1) 0 = c p1 0 + σ ∧ c (p1 + 1) 1 = c p1 1
  hgk : c (k + 1) 0 = c k 0 + σ ∧ c (k + 1) 1 = c k 1
  hXl : c p1 0 + c (p1 + 1) 0 = Xl
  hYl : c p1 1 + c (p1 + 1) 1 = Yl
  hXk : c k 0 + c (k + 1) 0 = Xk
  hYk : c k 1 + c (k + 1) 1 = Yk
  hdir : 0 < σ * (Xk - Xl)
  hvl : ∀ i, i + 1 < len → i ≠ p1 → c i 0 + c (i + 1) 0 = Xl → Yl ≤ c i 1 + c (i + 1) 1
  hvk : ∀ i, i + 1 < len → i ≠ k → c i 0 + c (i + 1) 0 = Xk → Yk ≤ c i 1 + c (i + 1) 1
  hM : ∀ i, i < len → M ≤ c i 1

variable {c : ℕ → MW17.Pos} {len p1 k : ℕ} {σ Xl Yl Xk Yk M : ℤ} {nU nD nB : ℕ}

theorem UHyp.arith (h : UHyp c len p1 k σ Xl Yl Xk Yk M) :
    Xl = 2 * c p1 0 + σ ∧ Yl = 2 * c p1 1 ∧ Xk = 2 * c k 0 + σ ∧ Yk = 2 * c k 1 ∧
      2 * M ≤ Yl ∧ 2 * M ≤ Yk ∧ Xl % 2 = 1 ∧ Xk % 2 = 1 ∧ 2 ≤ σ * (Xk - Xl) := by
  have h1 := h.hg1
  have h2 := h.hgk
  have e1 := h.hXl
  have e2 := h.hYl
  have e3 := h.hXk
  have e4 := h.hYk
  have hp := h.hp1k
  have hk := h.hk
  have m1 := h.hM p1 (by omega)
  have m2 := h.hM (p1 + 1) (by omega)
  have m3 := h.hM k (by omega)
  have m4 := h.hM (k + 1) hk
  have hd := h.hdir
  rcases h.hσ with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem UHyp.glue_low (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {i : ℕ} (hi : i + 1 < len) :
    2 * M ≤ c i 1 + c (i + 1) 1 := by
  have := h.hM i (by omega)
  have := h.hM (i + 1) hi
  omega

/-- The closed curve of Claim U, bottom row at height `2M - 1`. -/
def gam (c : ℕ → MW17.Pos) (p1 k : ℕ) (σ Xl Xk Yk M : ℤ) (nU nD nB : ℕ) : Seg :=
  (((vert Xl (2 * M - 1) 1 nU).cat (arc c (2 * p1 + 1) (2 * (k - p1) + 1))).cat
    (vert Xk (Yk - 1) (-1) nD)).cat (horiz (Xk - σ) (2 * M - 1) (-σ) nB)

theorem gam_n : (gam c p1 k σ Xl Xk Yk M nU nD nB).n = nU + (2 * (k - p1) + 1) + nD + nB := rfl

/-! ### The four pieces in coordinates -/

theorem memA (hnU : (nU : ℤ) = Yl - 2 * M + 1) {x y : ℤ}
    (hq : (vert Xl (2 * M - 1) 1 nU).Mem (x, y)) : x = Xl ∧ 2 * M - 1 ≤ y ∧ y ≤ Yl - 1 := by
  obtain ⟨i, hi, e⟩ := vert_mem.1 hq
  simp only [Prod.mk.injEq] at e
  omega

theorem memB (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {x y : ℤ}
    (hq : (arc c (2 * p1 + 1) (2 * (k - p1) + 1)).Mem (x, y)) :
    (∃ i, p1 + 1 ≤ i ∧ i ≤ k ∧ x = 2 * c i 0 ∧ y = 2 * c i 1) ∨
      (∃ i, p1 ≤ i ∧ i ≤ k ∧ x = c i 0 + c (i + 1) 0 ∧ y = c i 1 + c (i + 1) 1) := by
  have hp := h.hp1k
  rcases arc_pt hq with ⟨i, h1, h2, e⟩ | ⟨i, h1, h2, e⟩ <;>
    simp only [Prod.mk.injEq] at e
  · exact Or.inl ⟨i, by omega, by omega, e.1, e.2⟩
  · exact Or.inr ⟨i, by omega, by omega, e.1, e.2⟩

theorem memC (hnD : (nD : ℤ) = Yk - 2 * M + 1) {x y : ℤ}
    (hq : (vert Xk (Yk - 1) (-1) nD).Mem (x, y)) : x = Xk ∧ 2 * M - 1 ≤ y ∧ y ≤ Yk - 1 := by
  obtain ⟨i, hi, e⟩ := vert_mem.1 hq
  simp only [Prod.mk.injEq] at e
  omega

theorem memD (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1)
    {x y : ℤ} (hq : (horiz (Xk - σ) (2 * M - 1) (-σ) nB).Mem (x, y)) :
    y = 2 * M - 1 ∧ min Xl Xk < x ∧ x < max Xl Xk := by
  obtain ⟨i, hi, e⟩ := horiz_mem.1 hq
  simp only [Prod.mk.injEq] at e
  have hd := h.hdir
  rcases h.hσ with rfl | rfl <;> omega

theorem gam_low (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    ∀ q, (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem q → 2 * M - 1 ≤ q.2 := by
  rintro ⟨x, y⟩ hq
  show 2 * M - 1 ≤ y
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · exact (memA hnU hq).2.1
  · rcases memB h hq with ⟨i, h1, h2, -, rfl⟩ | ⟨i, h1, h2, -, rfl⟩
    · have := h.hM i (by have := h.hk; omega)
      omega
    · have := h.glue_low (i := i) (by have := h.hk; omega)
      omega
  · exact (memC hnD hq).2.1
  · have := (memD h hnB hq).1
    omega

/-! ### Γ is a simple closed walk -/

theorem gam_steps (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).Steps := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -⟩ := h.arith
  have hp := h.hp1k
  have hk := h.hk
  refine cat4_steps (vert_steps _ _ _ (Or.inl rfl) _)
    (arc_steps _ _ _ fun j hj1 hj2 => h.hadj _ (by omega)) (vert_steps _ _ _ (Or.inr rfl) _)
    (horiz_steps _ _ _ (by rcases h.hσ with rfl | rfl <;> simp) _) (by simp only [arc_n]; omega)
    (by simp only [vert_n]; omega) ?_ ?_ ?_
  · simp only [vert_n, vert_f, arc_f]
    rw [dpt_of_odd (show 2 * p1 + 1 + 0 = 2 * p1 + 1 from rfl)]
    have e1 := h.hXl
    have e2 := h.hYl
    simp only [UnitStep, midP]
    omega
  · simp only [vert_f, arc_f, arc_n]
    rw [dpt_of_odd (show 2 * p1 + 1 + (2 * (k - p1) + 1 - 1) = 2 * k + 1 by omega)]
    have e1 := h.hXk
    have e2 := h.hYk
    simp only [UnitStep, midP]
    omega
  · simp only [vert_n, vert_f, horiz_f]
    rcases h.hσ with rfl | rfl <;> simp only [UnitStep] <;> omega

theorem gam_close (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    0 < (gam c p1 k σ Xl Xk Yk M nU nD nB).n →
      UnitStep ((gam c p1 k σ Xl Xk Yk M nU nD nB).f ((gam c p1 k σ Xl Xk Yk M nU nD nB).n - 1))
        ((gam c p1 k σ Xl Xk Yk M nU nD nB).f 0) := by
  intro _
  obtain ⟨-, -, -, -, a5, -, -, -, a9⟩ := h.arith
  unfold gam
  rw [cat4_f_last (by simp only [horiz_n]; omega), cat4_f_A (by simp only [vert_n]; omega)]
  simp only [horiz_n, horiz_f, vert_f]
  rcases h.hσ with rfl | rfl <;> simp only [UnitStep] <;> omega

theorem gam_inj (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).Inj := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hp := h.hp1k
  have hk := h.hk
  have hd := h.hdir
  have hXX : Xl ≠ Xk := by rcases h.hσ with rfl | rfl <;> omega
  refine cat4_inj (vert_inj _ _ _ (Or.inl rfl) _) ?_ (vert_inj _ _ _ (Or.inr rfl) _)
    (horiz_inj _ _ _ (by rcases h.hσ with rfl | rfl <;> simp) _) ?_ ?_ ?_ ?_ ?_ ?_
  · refine arc_inj _ _ _ (fun j hj1 hj2 => h.hadj _ (by omega)) ?_
    intro i i' _ h2 _ h4 e
    exact h.hinj i i' (by omega) (by omega) e
  · rintro ⟨x, y⟩ hA hB
    have a := memA hnU hA
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · omega
    · by_cases hi : i = p1
      · subst hi
        have := h.hYl
        omega
      · have := h.hvl i (by omega) hi (by omega)
        omega
  · rintro ⟨x, y⟩ hA hC
    have := memA hnU hA
    have := memC hnD hC
    omega
  · rintro ⟨x, y⟩ hA hD
    have := memA hnU hA
    have := memD h hnB hD
    omega
  · rintro ⟨x, y⟩ hB hC
    have a := memC hnD hC
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · omega
    · by_cases hi : i = k
      · subst hi
        have := h.hYk
        omega
      · have := h.hvk i (by omega) hi (by omega)
        omega
  · rintro ⟨x, y⟩ hB hD
    have a := memD h hnB hD
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · have := h.hM i (by omega)
      omega
    · have := h.glue_low (i := i) (by omega)
      omega
  · rintro ⟨x, y⟩ hC hD
    have := memC hnD hC
    have := memD h hnB hD
    omega

/-! ### Points off Γ -/

theorem off_dbl (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {i : ℕ}
    (hi1 : k + 1 ≤ i) (hi2 : i < len) : ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (dbl (c i)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · have := h.hinj i i' hi2 (by omega) (pos_ext (by omega) (by omega))
      omega
    · have hn := h.hadj i' (by omega)
      rw [nbr_iff] at hn
      omega
  · have := memC hnD hq
    omega
  · have := memD h hnB hq
    omega

theorem off_mid (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {i : ℕ}
    (hi1 : k + 1 ≤ i) (hi2 : i + 1 < len) :
    ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (midP (c i) (c (i + 1))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  have hp := h.hp1k
  have hgl := h.glue_low hi2
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    have := h.hvl i hi2 (by omega) (by omega)
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · have hn := h.hadj i hi2
      rw [nbr_iff] at hn
      omega
    · have e : midP (c i) (c (i + 1)) = midP (c i') (c (i' + 1)) := by
        simp only [midP, Prod.mk.injEq]
        exact ⟨e1, e2⟩
      rcases midP_inj (h.hadj i hi2) (h.hadj i' (by omega)) e with ⟨e3, -⟩ | ⟨-, e4⟩
      · have := h.hinj i i' (by omega) (by omega) e3
        omega
      · have := h.hinj (i + 1) i' hi2 (by omega) e4
        omega
  · have := memC hnD hq
    have := h.hvk i hi2 (by omega) (by omega)
    omega
  · have := memD h hnB hq
    omega

theorem off_col (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {X Yg : ℤ}
    (hXo : X % 2 = 1) (hX1 : min Xl Xk < X) (hX2 : X < max Xl Xk)
    (harc : ∀ i, p1 ≤ i → i ≤ k → c i 0 + c (i + 1) 0 = X → Yg ≤ c i 1 + c (i + 1) 1)
    {y : ℤ} (hy1 : 2 * M - 1 < y) (hy2 : y < Yg) :
    ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (X, y) := by
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · omega
    · have := harc i' h1 h2 e1.symm
      omega
  · have := memC hnD hq
    omega
  · have := memD h hnB hq
    omega

/-! ### Indexing Γ -/

theorem gam_f_B (t : ℕ) (ht : t < 2 * (k - p1) + 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + t) = dpt c (2 * p1 + 1 + t) :=
  cat4_f_B ht

theorem gam_f_C (t : ℕ) (ht : t < nD) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + (2 * (k - p1) + 1) + t) =
      (Xk, Yk - 1 + -1 * (t : ℤ)) :=
  cat4_f_C ht

theorem gam_f_D (t : ℕ) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + (2 * (k - p1) + 1) + nD + t) =
      (Xk - σ + -σ * (t : ℤ), 2 * M - 1) :=
  cat4_f_D t

/-! ### The core -/

theorem zmod2_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  revert a; decide

/-- **Claim U core.** A glue `j ≥ k + 1` of the tail on a line `X` strictly between `Xl` and
`Xk` is not below the glues of `c[p1..k]` on `X`. -/
theorem coreU (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {X Yg : ℤ} (hXo : X % 2 = 1)
    (hX1 : min Xl Xk < X) (hX2 : X < max Xl Xk)
    (harc : ∀ i, p1 ≤ i → i ≤ k → c i 0 + c (i + 1) 0 = X → Yg ≤ c i 1 + c (i + 1) 1)
    {j : ℕ} (hj : k + 1 ≤ j) (hjl : j + 1 < len) (hjX : c j 0 + c (j + 1) 0 = X) :
    Yg ≤ c j 1 + c (j + 1) 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  have hp := h.hp1k
  have hd := h.hdir
  have hgl := h.glue_low hjl
  obtain ⟨nU, hnU⟩ : ∃ n : ℕ, (n : ℤ) = Yl - 2 * M + 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨nD, hnD⟩ : ∃ n : ℕ, (n : ℤ) = Yk - 2 * M + 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨nB, hnB⟩ : ∃ n : ℕ, (n : ℤ) = σ * (Xk - Xl) - 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hb1 : 2 ≤ σ * (Xk - X) := by rcases h.hσ with rfl | rfl <;> omega
  have hb2 : σ * (Xk - X) < σ * (Xk - Xl) := by rcases h.hσ with rfl | rfl <;> omega
  obtain ⟨t0, ht0⟩ : ∃ t : ℕ, (t : ℤ) = σ * (Xk - X) - 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have ex0 : Xk - σ + -σ * (t0 : ℤ) = X + σ := by rcases h.hσ with rfl | rfl <;> omega
  have ex1 : Xk - σ + -σ * ((t0 + 1 : ℕ) : ℤ) = X := by
    rcases h.hσ with rfl | rfl <;> push_cast <;> omega
  -- the closed walk
  obtain ⟨w, hw⟩ : ∃ w : ClosedWalk,
      w = (gam c p1 k σ Xl Xk Yk M nU nD nB).close (gam_steps h hnU hnD)
        (gam_close h hnU hnB) := ⟨_, rfl⟩
  have hwl : w.length = nU + (2 * (k - p1) + 1) + nD + nB := by subst hw; rfl
  have hwv : ∀ i, i < nU + (2 * (k - p1) + 1) + nD + nB →
      w.vertex i = (gam c p1 k σ Xl Xk Yk M nU nD nB).f i := by
    intro i hi; subst hw; exact close_vertex hi
  have hwvis : ∀ q, w.Visits q ↔ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem q := by
    intro q; subst hw; exact close_visits (by rw [gam_n]; omega)
  have hws : w.IsSimple := by
    subst hw; exact close_isSimple (by rw [gam_n]; omega) (gam_inj h hnU hnD hnB)
  -- chain: the bottom point of the column `X` and the first tail cell are on the same side
  obtain ⟨nY, hnY⟩ : ∃ n : ℕ, (n : ℤ) = c j 1 + c (j + 1) 1 - (2 * M - 1 + 1) :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hcol := vp_vert w X (2 * M - 1 + 1) 1 (Or.inl rfl) nY (fun i hi => by
    rw [hwvis]
    exact off_col h hnU hnD hnB hXo hX1 hX2 harc (by omega) (by omega))
  have e1 : ((X, 2 * M - 1 + 1 + 1 * (nY : ℤ)) : Point) = midP (c j) (c (j + 1)) := by
    simp only [midP, Prod.mk.injEq]; omega
  rw [e1] at hcol
  have hstep := w.vertexParity_eq_of_unitStep (unitStep_dbl_midP (h.hadj j hjl)).1
    (by rw [hwvis]; exact off_dbl h hnU hnD hnB hj (by omega))
    (by rw [hwvis]; exact off_mid h hnU hnD hnB hj hjl)
  have halong := side_eq_along w (fun t => c (k + 1 + t)) (j - (k + 1))
    (fun t ht => by
      show Nbr (c (k + 1 + t)) (c (k + 1 + (t + 1)))
      rw [← Nat.add_assoc]; exact h.hadj _ (by omega))
    (fun t ht => by
      show ¬ w.Visits (dbl (c (k + 1 + t)))
      rw [hwvis]; exact off_dbl h hnU hnD hnB (by omega) (by omega))
    (fun t ht => by
      show ¬ w.Visits (midP (c (k + 1 + t)) (c (k + 1 + (t + 1))))
      rw [hwvis, ← Nat.add_assoc]; exact off_mid h hnU hnD hnB (by omega) (by omega))
  simp only [show k + 1 + (j - (k + 1)) = j by omega, Nat.add_zero] at halong
  have hm : dbl (c (k + 1)) = (Xk + σ, Yk) := by
    have := h.hgk
    simp only [dbl, Prod.mk.injEq]; omega
  rw [hm] at halong
  have chain : w.vertexParity (X, 2 * M - 1 + 1) = w.vertexParity (Xk + σ, Yk) := by
    rw [← hcol, ← hstep, halong]
  have hmoff : ¬ w.Visits (Xk + σ, Yk) := by
    rw [hwvis, ← hm]; exact off_dbl h hnU hnD hnB le_rfl hk
  have hXoff : ¬ w.Visits (X, 2 * M - 1 + 1) := by
    rw [hwvis]; exact off_col h hnU hnD hnB hXo hX1 hX2 harc (by omega) (by omega)
  -- the corner at `mid g_k`
  have hv0 : w.vertex (nU + (2 * (k - p1) - 1)) = (Xk - σ, Yk) := by
    rw [hwv _ (by omega), gam_f_B _ (by omega),
      dpt_of_even (show 2 * p1 + 1 + (2 * (k - p1) - 1) = 2 * k by omega)]
    simp only [dbl, Prod.mk.injEq]; omega
  have hv1 : w.vertex (nU + (2 * (k - p1) - 1) + 1) = (Xk, Yk) := by
    rw [hwv _ (by omega), show nU + (2 * (k - p1) - 1) + 1 = nU + 2 * (k - p1) by omega,
      gam_f_B _ (by omega), dpt_of_odd (show 2 * p1 + 1 + 2 * (k - p1) = 2 * k + 1 by omega)]
    have := h.hXk
    have := h.hYk
    simp only [midP, Prod.mk.injEq]; omega
  have hv2 : w.vertex (nU + (2 * (k - p1) - 1) + 1 + 1) = (Xk, Yk - 1) := by
    rw [hwv _ (by omega),
      show nU + (2 * (k - p1) - 1) + 1 + 1 = nU + (2 * (k - p1) + 1) + 0 by omega,
      gam_f_C _ (by omega)]
    simp
  have hmstep : UnitStep (w.vertex (nU + (2 * (k - p1) - 1) + 1)) (Xk + σ, Yk) := by
    rw [hv1]; exact unitStep_horiz _ _ _ h.hσ
  have T := side_of_turn w hws (i := nU + (2 * (k - p1) - 1)) (by rw [hwl]; omega) hmstep
    (by rw [hv0]; intro e; simp only [Prod.mk.injEq] at e; rcases h.hσ with rfl | rfl <;> omega)
    (by rw [hv2]; intro e; simp only [Prod.mk.injEq] at e; omega)
  have VPm := vertexParity_eq_leftCell w hmstep hmoff
  -- the bottom step below `X`
  have hvb : w.vertex (nU + (2 * (k - p1) + 1) + nD + t0) = (X + σ, 2 * M - 1) := by
    rw [hwv _ (by omega), gam_f_D, ex0]
  have hvb1 : w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1) = (X, 2 * M - 1) := by
    rw [hwv _ (by omega), show nU + (2 * (k - p1) + 1) + nD + t0 + 1 =
      nU + (2 * (k - p1) + 1) + nD + (t0 + 1) by omega, gam_f_D, ex1]
  have hray : ∀ j' ≤ w.length, (w.vertex j').1 = (w.vertex
      (nU + (2 * (k - p1) + 1) + nD + t0 + 1)).1 →
      (w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1)).2 ≤ (w.vertex j').2 := by
    intro j' hj' _
    rw [hvb1]
    exact gam_low h hnU hnD hnB _ ((hwvis _).1 ⟨j', hj', rfl⟩)
  have R := rightParity_eq w hws (i := nU + (2 * (k - p1) - 1) + 1)
    (j := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega) (by rw [hwl]; omega)
  rw [hv2, hv1, hv0] at T
  rw [hv2, hv1] at R
  rw [hv1] at VPm
  rcases h.hσ with rfl | rfl
  · -- σ = 1: the bottom step runs west, inside is on the right
    have sr := sr_west w hws (i := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega)
      (by rw [hvb, hvb1]; simp) hray
    rw [hvb, hvb1] at sr R
    have hc : rightCell (X + 1, 2 * M - 1) (X, 2 * M - 1) = (X, 2 * M - 1) := by
      have := rightCell_west (a := X + 1) (b := 2 * M - 1)
      simpa using this
    rw [hc] at sr R
    have corner := parity_eq_vertexParity_of_corner w hXoff (c := (X, 2 * M - 1)) (Or.inr rfl)
      (Or.inl (by show (2 * M - 1 : ℤ) = 2 * M - 1 + 1 - 1; ring))
    have hL : w.parity (leftCell (Xk, Yk) (Xk + 1, Yk)) = 1 := by
      rw [← VPm, ← chain, ← corner, sr.2]
    have hR : w.parity (rightCell (Xk, Yk) (Xk, Yk - 1)) = 1 := by rw [R, sr.2]
    have ht := T.1 (by rw [hL, hR])
    have e2 : ((Xk - 1, Yk) : Point) - (Xk, Yk) = (-1, 0) := by ext <;> simp
    have e3 : ((Xk, Yk - 1) : Point) - (Xk, Yk) = (0, -1) := by ext <;> simp
    have e4 : ((Xk + 1, Yk) : Point) - (Xk, Yk) = (1, 0) := by ext <;> simp
    rw [e2, e3, e4] at ht
    revert ht
    simp [tauP, rhoP]
  · -- σ = -1: the bottom step runs east, inside is on the left
    have sr := sr_east w hws (i := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega)
      (by rw [hvb, hvb1]; simp) hray
    rw [hvb, hvb1] at sr R
    have hc : leftCell (X + -1, 2 * M - 1) (X, 2 * M - 1) = (X + -1, 2 * M - 1) := by
      have := leftCell_east (a := X + -1) (b := 2 * M - 1)
      simpa using this
    rw [hc] at sr
    have corner := parity_eq_vertexParity_of_corner w hXoff (c := (X + -1, 2 * M - 1))
      (Or.inl (by show X + -1 = X - 1; ring))
      (Or.inl (by show (2 * M - 1 : ℤ) = 2 * M - 1 + 1 - 1; ring))
    have hL : w.parity (leftCell (Xk, Yk) (Xk + -1, Yk)) = 1 := by
      rw [← VPm, ← chain, ← corner, sr.2]
    have e2 : ((Xk - -1, Yk) : Point) - (Xk, Yk) = (1, 0) := by ext <;> simp
    have e3 : ((Xk, Yk - 1) : Point) - (Xk, Yk) = (0, -1) := by ext <;> simp
    have e4 : ((Xk + -1, Yk) : Point) - (Xk, Yk) = (-1, 0) := by ext <;> simp
    rw [e2, e3, e4] at T
    have heq := T.2 (by simp [tauP, rhoP])
    rw [hL, R, sr.1] at heq
    exact absurd heq (by decide)

/-! ## Claim U for a record (list form)

`E = P[0..k] D°` (`P.take (k + 1) ++ D.dropLast`).  Inputs: R1b (`E` is a path), R1c
(`pos D_0 = pos P_{k+1}`, `|D| ≥ 2`), R1e (`Visible E k`), R2 (`E`'s lowest glue on `l` is `g_l`,
index `p1`), R0/R4 (glue `k` of `P` points the way of `g_l`, its line strictly beyond `l`).
Conclusion: for a line `X` strictly between `l` and the line of glue `k`, `P`'s lowest glue on
`X`, if it is an edge of `P[0..k]`, is also `E`'s lowest glue on `X` (`claimU`).  That the lowest
glue has index in `(p1, k)` is KEY (`MW17.RepKey.after_visible`). -/

section List

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_take_append_le (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length) (hj : j ≤ k) :
    tl (P.take (k + 1) ++ Q) j = tl P j := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

omit [DecidableEq Label] in
theorem tl_take_append_gt (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length) (hj : k < j) :
    tl (P.take (k + 1) ++ Q) j = tl Q (j - (k + 1)) := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp only [List.length_take]; omega)]
  congr 2
  simp only [List.length_take]
  omega

omit [DecidableEq Label] in
theorem tl_dropLast_zero {D : List (PTile Label)} (hD : 2 ≤ D.length) :
    tl D.dropLast 0 = tl D 0 := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.dropLast_eq_take,
    List.getElem?_take_of_lt (by omega)]

/-- **Claim U** (ANSWER-d7 §3) for one line `X`, list form. -/
theorem claimU {S : System 2 Label} {P D : List (PTile Label)} {k p1 g : ℕ} {x2 X : ℤ}
    (hE : IsPath S (P.take (k + 1) ++ D.dropLast)) (hD2 : 2 ≤ D.length)
    (hk : k + 1 < P.length) (hD0 : (tl D 0).1 = ps P (k + 1)) (hp1k : p1 < k)
    (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn (P.take (k + 1) ++ D.dropLast) x2 p1)
    (hvisk : Visible (P.take (k + 1) ++ D.dropLast) k)
    (hdirk : ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0))
    (hg : VisibleGlueOn P X g) (hgk : g < k) :
    VisibleGlueOn (P.take (k + 1) ++ D.dropLast) X g := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = P.take (k + 1) ++ D.dropLast := ⟨_, rfl⟩
  rw [← hEdef] at hE hl hvisk ⊢
  have hlen : E.length = k + 1 + (D.length - 1) := by
    subst hEdef; simp only [List.length_append, List.length_take, List.length_dropLast]; omega
  have hpsl : ∀ i, i ≤ k → ps E i = ps P i := fun i hi => by
    subst hEdef; unfold ps; rw [tl_take_append_le P _ (by omega) hi]
  have hpsk : ps E (k + 1) = ps P (k + 1) := by
    subst hEdef; unfold ps
    rw [tl_take_append_gt P _ (by omega) (by omega), Nat.sub_self, tl_dropLast_zero hD2, hD0]
    rfl
  have hXk : mid2 P k 0 = ps E k 0 + ps E (k + 1) 0 := by
    show ps P k 0 + ps P (k + 1) 0 = _
    rw [hpsl k le_rfl, hpsk]
  rw [hXk] at hX1 hX2 hbeyond
  rw [← hpsl (p1 + 1) (by omega), ← hpsl p1 (by omega)] at hbeyond hdirk
  rw [← hpsl k le_rfl, ← hpsk] at hdirk
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ps E (p1 + 1) 0 - ps E p1 0 := ⟨_, rfl⟩
  rw [← hσ] at hbeyond hdirk
  obtain ⟨M, hM⟩ := exists_lower_bound (fun i => ps E i 1) E.length
  have n1 := nbr_of_isPath hE (i := p1) (by omega)
  rw [nbr_iff] at n1
  have hXl : ps E p1 0 + ps E (p1 + 1) 0 = x2 := hl.2.1
  have hU : UHyp (ps E) E.length p1 k σ x2 (ps E p1 1 + ps E (p1 + 1) 1)
      (ps E k 0 + ps E (k + 1) 0) (ps E k 1 + ps E (k + 1) 1) M :=
    { hσ := by omega
      hadj := fun i hi => nbr_of_isPath hE hi
      hinj := hE.2
      hp1k := hp1k
      hk := by omega
      hg1 := ⟨by omega, by omega⟩
      hgk := ⟨by omega, hvisk.2.1⟩
      hXl := hXl
      hYl := rfl
      hXk := rfl
      hYk := rfl
      hdir := hbeyond
      hvl := fun i hi hne hx => not_lt.1 (hl.2.2 i hi hne hx)
      hvk := fun i hi hne hx => by
        have := hvisk.2.2 i hi hne
        change ¬ (ps E i 0 + ps E (i + 1) 0 = ps E k 0 + ps E (k + 1) 0 ∧
          ps E i 1 + ps E (i + 1) 1 ≤ ps E k 1 + ps E (k + 1) 1) at this
        omega
      hM := hM }
  have harc : ∀ i, p1 ≤ i → i ≤ k → ps E i 0 + ps E (i + 1) 0 = X →
      mid2 P g 1 ≤ ps E i 1 + ps E (i + 1) 1 := by
    intro i hi1 hi2 hix
    by_cases hik : i = k
    · subst hik; omega
    · rw [hpsl i (by omega), hpsl (i + 1) (by omega)] at hix ⊢
      by_cases hig : i = g
      · subst hig; exact le_rfl
      · exact not_lt.1 (hg.2.2 i (show i + 1 < P.length by omega) hig hix)
  refine ⟨show g + 1 < E.length by omega, ?_, ?_⟩
  · show ps E g 0 + ps E (g + 1) 0 = X
    rw [hpsl g (by omega), hpsl (g + 1) (by omega)]
    exact hg.2.1
  · intro j hj hne hjx
    change ps E j 0 + ps E (j + 1) 0 = X at hjx
    change ¬ (ps E j 1 + ps E (j + 1) 1 < ps E g 1 + ps E (g + 1) 1)
    rw [hpsl g (by omega), hpsl (g + 1) (by omega)]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [hpsl j (by omega), hpsl (j + 1) (by omega)] at hjx ⊢
      exact hg.2.2 j (show j + 1 < P.length by omega) hne hjx
    · rcases Nat.eq_or_lt_of_le hjk with rfl | hjk
      · omega
      · have := coreU hU hXo hX1 hX2 harc (j := j) (by omega) hj hjx
        exact not_lt.2 this

end List

/-! ## KEY between `l` and the line of glue `k`; Claim U on the profile

`key_order`, `key_between`: KEY^ε (`MW17.RepKey.after_visible`) for a path whose last tile is
strictly highest: glue `k` comes after `g_l` and points the same way, and on every odd line `X`
strictly between, `P` has a lowest glue, with index in `(p1, k)`.  `claimU_yOn`: Claim U in the
profile form, `yOn E X = yOn P X` for every odd `X` from `l` to the line of glue `k`. -/

section Profile

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem visibleGlueOn_of_visible {P : List (PTile Label)} {k : ℕ} (h : Visible P k) :
    VisibleGlueOn P (mid2 P k 0) k :=
  ⟨h.1, rfl, fun j hj hne hjx hlt => h.2.2 j hj hne ⟨hjx, le_of_lt hlt⟩⟩

omit [DecidableEq Label] in
theorem exists_visibleGlueOn {P : List (PTile Label)} {X : ℤ} {j0 : ℕ}
    (hj0 : j0 + 1 < P.length) (hx : mid2 P j0 0 = X) : ∃ g, VisibleGlueOn P X g := by
  classical
  have hs : ((Finset.range (P.length - 1)).filter (fun j => mid2 P j 0 = X)).Nonempty :=
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hx⟩⟩
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image _ (fun j => mid2 P j 1) hs
  rw [Finset.mem_filter, Finset.mem_range] at hg
  refine ⟨g, show g + 1 < P.length by omega, hg.2, fun j hj _ hjx => not_lt.2 ?_⟩
  have hj' : j + 1 < P.length := hj
  exact hmin j (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hjx⟩)

theorem cross_up {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) (c : ℤ)
    (a : ℕ) (ha : ps P a 0 ≤ c) (b : ℕ) (hab : a ≤ b) (hb : b < P.length)
    (hc : c < ps P b 0) : ∃ j, a ≤ j ∧ j < b ∧ mid2 P j 0 = 2 * c + 1 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : ps P b 0 ≤ c
    · refine ⟨b, hab, by omega, ?_⟩
      have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := b) hb)
      show ps P b 0 + ps P (b + 1) 0 = 2 * c + 1
      omega
    · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) (by omega)
      exact ⟨j, h1, by omega, h3⟩

theorem cross_down {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) (c : ℤ)
    (a : ℕ) (ha : c + 1 ≤ ps P a 0) (b : ℕ) (hab : a ≤ b) (hb : b < P.length)
    (hc : ps P b 0 ≤ c) : ∃ j, a ≤ j ∧ j < b ∧ mid2 P j 0 = 2 * c + 1 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : c + 1 ≤ ps P b 0
    · refine ⟨b, hab, by omega, ?_⟩
      have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := b) hb)
      show ps P b 0 + ps P (b + 1) 0 = 2 * c + 1
      omega
    · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) (by omega)
      exact ⟨j, h1, by omega, h3⟩

theorem adj_of_isPath {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) :
    RepKey.Adj (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) := by
  intro j hj
  have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := j) (by omega))
  dsimp only
  omega

theorem inj_of_isPath {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (hn : 0 < P.length) : ∀ i j, i ≤ P.length - 1 → j ≤ P.length - 1 →
      ps P i 0 = ps P j 0 → ps P i 1 = ps P j 1 → i = j :=
  fun i j hi hj h0 h1 => hP.2 i j (by omega) (by omega) (pos_ext h0 h1)

theorem vis_of_glueOn {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    {x2 : ℤ} {j : ℕ} (hx : x2 % 2 = 1) (h : VisibleGlueOn P x2 j) :
    RepKey.Vis (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) j := by
  have hj : j + 1 < P.length := h.1
  obtain ⟨c, hc⟩ : ∃ c, x2 = 2 * c + 1 := ⟨(x2 - 1) / 2, by omega⟩
  subst hc
  refine RepKey.lowest_vis _ _ _ (adj_of_isPath hP) (inj_of_isPath hP (by omega)) c j
    ⟨⟨by omega, h.2.1⟩, ?_⟩
  rintro k ⟨hk, hkx⟩
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · exact not_lt.1 (h.2.2 k (show k + 1 < P.length by omega) hkj hkx)

omit [DecidableEq Label] in
theorem vis_of_visible {P : List (PTile Label)} {k : ℕ} (h : Visible P k) :
    RepKey.Vis (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) k := by
  have hk : k + 1 < P.length := h.1
  exact ⟨by omega, h.2.1, fun j hj hne => h.2.2 j (show j + 1 < P.length by omega) hne⟩

theorem sgn_mul {σ a : ℤ} (h : σ = 1 ∨ σ = -1) :
    0 < σ * a ↔ (σ = 1 ∧ 0 < a) ∨ (σ = -1 ∧ a < 0) := by
  rcases h with rfl | rfl <;> constructor <;> intro h' <;> omega

/-- KEY^ε, order part: glue `k` comes after `g_l` and points the same way. -/
theorem key_order {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2)) :
    p1 < k ∧ ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0 := by
  have hn : p1 + 1 < P.length := hl.1
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = x2 := hl.2.1
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  have := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _ (adj_of_isPath hP)
    (inj_of_isPath hP (by omega)) htop' p1 k (vis_of_glueOn hP hx2 hl) (vis_of_visible hk)
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P k 0 + ps P (k + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [hl0]; exact hbeyond)
  exact this

/-- KEY^ε, between part: on an odd line strictly between `l` and the line of glue `k`, `P` has
a lowest glue, and its index lies in `(p1, k)`. -/
theorem key_between {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 X : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0)) :
    ∃ g, VisibleGlueOn P X g ∧ p1 < g ∧ g < k := by
  have hn : p1 + 1 < P.length := hl.1
  have hkn : k + 1 < P.length := hk.1
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = x2 := hl.2.1
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  obtain ⟨hpk, hdk⟩ := key_order hP htop hx2 hl hk hbeyond
  have hk0 : mid2 P k 0 = ps P k 0 + ps P (k + 1) 0 := rfl
  rw [hk0] at hbeyond hX1 hX2
  have hd1 := RepKey.dir_pm (fun i => ps P i 0) (fun i => ps P i 1) _ (adj_of_isPath hP) p1
    (vis_of_glueOn hP hx2 hl)
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = ps P (p1 + 1) 0 - ps P p1 0 := ⟨_, rfl⟩
  rw [← hσdef] at hd1 hdk hbeyond
  have hb' := (sgn_mul hd1).1 hbeyond
  obtain ⟨j0, -, hj0k, hj0x⟩ : ∃ j, p1 + 1 ≤ j ∧ j < k ∧ mid2 P j 0 = X := by
    obtain ⟨c, hc⟩ : ∃ c, X = 2 * c + 1 := ⟨(X - 1) / 2, by omega⟩
    rw [hc]
    rcases hd1 with hd | hd
    · exact cross_up hP c (p1 + 1) (by omega) k (by omega) (by omega) (by omega)
    · exact cross_down hP c (p1 + 1) (by omega) k (by omega) (by omega) (by omega)
  obtain ⟨g, hg⟩ := exists_visibleGlueOn (P := P) (j0 := j0) (by omega) hj0x
  have hg0 : ps P g 0 + ps P (g + 1) 0 = X := hg.2.1
  have hvg := vis_of_glueOn hP hXo hg
  obtain ⟨hpg, hdg⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' p1 g (vis_of_glueOn hP hx2 hl) hvg
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P g 0 + ps P (g + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [← hσdef, hl0, hg0]
      exact (sgn_mul hd1).2 (by omega))
  rw [← hσdef] at hdg
  obtain ⟨hgk, -⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' g k hvg (vis_of_visible hk)
    (by
      show 0 < (ps P (g + 1) 0 - ps P g 0) *
        ((ps P k 0 + ps P (k + 1) 0) - (ps P g 0 + ps P (g + 1) 0))
      rw [hdg, hg0]
      exact (sgn_mul hd1).2 (by omega))
  exact ⟨g, hg, hpg, hgk⟩

omit [DecidableEq Label] in
theorem ps_take_append_le (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length)
    (hj : j ≤ k) : ps (P.take (k + 1) ++ Q) j = ps P j := by
  unfold ps; rw [tl_take_append_le P Q hk hj]

omit [DecidableEq Label] in
theorem ps_rec_succ {P D : List (PTile Label)} {k : ℕ} (hk : k < P.length)
    (hD2 : 2 ≤ D.length) (hD0 : (tl D 0).1 = ps P (k + 1)) :
    ps (P.take (k + 1) ++ D.dropLast) (k + 1) = ps P (k + 1) := by
  unfold ps
  rw [tl_take_append_gt P _ hk (by omega), Nat.sub_self, tl_dropLast_zero hD2, hD0]
  rfl

/-- **Claim U**, profile form (ANSWER-d7 §3): for every odd line `X` from `l` to the line of
glue `k` (both included), `E` and `P` have the same lowest-glue height on `X`. -/
theorem claimU_yOn {S : System 2 Label} {P D : List (PTile Label)} {k p1 : ℕ} {x2 X : ℤ}
    (hP : IsPath S P) (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    (hE : IsPath S (P.take (k + 1) ++ D.dropLast)) (hD2 : 2 ≤ D.length)
    (hD0 : (tl D 0).1 = ps P (k + 1))
    (hx2 : x2 % 2 = 1) (hlP : VisibleGlueOn P x2 p1)
    (hl : VisibleGlueOn (P.take (k + 1) ++ D.dropLast) x2 p1)
    (hvkP : Visible P k) (hvisk : Visible (P.take (k + 1) ++ D.dropLast) k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) ≤ X) (hX2 : X ≤ max x2 (mid2 P k 0)) :
    Profile.yOn (P.take (k + 1) ++ D.dropLast) X = Profile.yOn P X := by
  have hk : k + 1 < P.length := hvkP.1
  obtain ⟨hp1k, hdirk⟩ := key_order hP htop hx2 hlP hvkP hbeyond
  have hpsl : ∀ i, i ≤ k → ps (P.take (k + 1) ++ D.dropLast) i = ps P i :=
    fun i hi => ps_take_append_le P _ (by omega) hi
  have hpsk := ps_rec_succ (by omega) hD2 hD0
  by_cases hXl : X = x2
  · rw [hXl, Profile.yOn_eq hl, Profile.yOn_eq hlP]
    congr 1
    show ps _ p1 1 + ps _ (p1 + 1) 1 = ps P p1 1 + ps P (p1 + 1) 1
    rw [hpsl p1 (by omega), hpsl (p1 + 1) (by omega)]
  by_cases hXk : X = mid2 P k 0
  · have hmk : mid2 (P.take (k + 1) ++ D.dropLast) k = mid2 P k := by
      unfold mid2; rw [hpsl k le_rfl, hpsk]
    have h1 := visibleGlueOn_of_visible hvisk
    rw [hmk] at h1
    rw [hXk, Profile.yOn_eq h1, Profile.yOn_eq (visibleGlueOn_of_visible hvkP), hmk]
  obtain ⟨g, hg, -, hgk⟩ := key_between hP htop hx2 hlP hvkP hbeyond hXo (by omega) (by omega)
  rw [Profile.yOn_eq (claimU hE hD2 hk hD0 hp1k hx2 hl hvisk hdirk hbeyond hXo (by omega)
    (by omega) hg hgk), Profile.yOn_eq hg]
  congr 1
  show ps _ g 1 + ps _ (g + 1) 1 = ps P g 1 + ps P (g + 1) 1
  rw [hpsl g (by omega), hpsl (g + 1) (by omega)]

end Profile

end MW17.ClaimU
