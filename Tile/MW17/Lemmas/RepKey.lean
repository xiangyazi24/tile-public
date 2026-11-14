/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# KEY: column order of south-visible horizontal glues (abstract lattice form)

A simple unit-step lattice path `p_k = (X k, Y k)`, `k ≤ n`, whose last point is strictly
highest.  If `a < b` are south-visible horizontal edges in different columns, the later one
points away from the earlier one.  Proof: a mod-2 counting function `G` (number of bridge
vertices below a point with a left neighbour, plus a closure term) is invariant along the
suffix after `b`, equals `0` at the top and `1` right after `b`.  No Jordan curve theorem.
See `notes/KEY-column-order.md`.
-/

namespace MW17.RepKey

open Finset

theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t; decide

theorem tele (f : ℕ → ZMod 2) (a : ℕ) : ∀ c, a ≤ c →
    ∑ j ∈ Ico a c, (f j + f (j + 1)) = f a + f c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, zmod2_add_self]
  | succ c hac ih =>
    rw [Finset.sum_Ico_succ_top hac, ih]
    generalize f a = u
    generalize f c = v
    generalize f (c + 1) = w
    revert u v w
    decide

variable (X Y : ℕ → ℤ) (a b : ℕ)

/-- Unit steps. -/
def Adj (n : ℕ) : Prop := ∀ j, j < n →
  (Y (j + 1) = Y j ∧ (X (j + 1) = X j + 1 ∨ X (j + 1) = X j - 1)) ∨
  (X (j + 1) = X j ∧ (Y (j + 1) = Y j + 1 ∨ Y (j + 1) = Y j - 1))

/-- `(x, y)` is not a bridge vertex `p_k`, `a < k ≤ b`. -/
def OffV (x y : ℤ) : Prop := ∀ k, a + 1 ≤ k → k ≤ b → ¬ (X k = x ∧ Y k = y)

/-- Edge `j` is horizontal, below `y`, and its right endpoint is a bridge vertex in column `x`. -/
def Lt (x y : ℤ) (j : ℕ) : ZMod 2 :=
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j + 1 ∧ a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧
      X (j + 1) = x then 1 else 0) +
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j - 1 ∧ a + 1 ≤ j ∧ j ≤ b ∧
      X j = x then 1 else 0)

/-- Same with the left endpoint. -/
def Rt (x y : ℤ) (j : ℕ) : ZMod 2 :=
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j + 1 ∧ a + 1 ≤ j ∧ j ≤ b ∧
      X j = x then 1 else 0) +
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j - 1 ∧ a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧
      X (j + 1) = x then 1 else 0)

def fV (x y : ℤ) (e : ℕ) : ZMod 2 :=
  if a + 1 ≤ e ∧ e ≤ b ∧ X e = x ∧ Y e < y then 1 else 0

def L (x y : ℤ) : ZMod 2 := ∑ j ∈ Ico a (b + 1), Lt X Y a b x y j

def R (x y : ℤ) : ZMod 2 := ∑ j ∈ Ico a (b + 1), Rt X Y a b x y j

def cl (x : ℤ) : ZMod 2 :=
  if (X a + X (a + 1) < 2 * x ∧ 2 * x < X b + X (b + 1)) ∨
      (X b + X (b + 1) < 2 * x ∧ 2 * x < X a + X (a + 1)) then 1 else 0

def G (x y : ℤ) : ZMod 2 := L X Y a b x y + cl X a b x

theorem LR_term (n : ℕ) (hadj : Adj X Y n) (hbn : b < n)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b) (x y : ℤ) (hq : OffV X Y a b x y)
    (j : ℕ) (hj : j ∈ Ico a (b + 1)) :
    Lt X Y a b x y j + Rt X Y a b x y j = fV X Y a b x y j + fV X Y a b x y (j + 1) := by
  rw [Finset.mem_Ico] at hj
  have h1 := hadj j (by omega)
  have hq1 : ¬ (a + 1 ≤ j ∧ j ≤ b ∧ X j = x ∧ Y j = y) :=
    fun h => hq j h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  have hq2 : ¬ (a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧ X (j + 1) = x ∧ Y (j + 1) = y) :=
    fun h => hq (j + 1) h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  unfold Lt Rt fV
  rcases h1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have e : (X (j + 1) = X j - 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, add_zero]
    clear hq hq1 hq2 hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (X (j + 1) = X j + 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, zero_add]
    clear hq hq1 hq2 hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    have hja : j ≠ a := fun h => by rw [h] at hy; omega
    have hjb : j ≠ b := fun h => by rw [h] at hy; omega
    simp only [e, false_and, ↓reduceIte, add_zero]
    clear hq hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    have hja : j ≠ a := fun h => by rw [h] at hy; omega
    have hjb : j ≠ b := fun h => by rw [h] at hy; omega
    simp only [e, false_and, ↓reduceIte, add_zero]
    clear hq hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)

theorem L_eq_R (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b) (x y : ℤ) (hq : OffV X Y a b x y) :
    L X Y a b x y = R X Y a b x y := by
  have hsum : L X Y a b x y + R X Y a b x y = 0 := by
    unfold L R
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j hj => LR_term X Y a b n hadj hbn ha hb x y hq j hj),
      tele (fV X Y a b x y) a (b + 1) (by omega)]
    unfold fV
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  calc L X Y a b x y = L X Y a b x y + (L X Y a b x y + R X Y a b x y) := by
        rw [hsum, add_zero]
    _ = R X Y a b x y := by rw [← add_assoc, zmod2_add_self, zero_add]

theorem hor_term (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b) (x y : ℤ)
    (j : ℕ) (hj : j ∈ Ico a (b + 1)) :
    Lt X Y a b (x + 1) y j + Rt X Y a b x y j =
      (if j = a then
        (if Y (j + 1) = Y j ∧ X j + X (j + 1) = 2 * x + 1 ∧ Y j < y then 1 else 0) else 0) +
      (if j = b then
        (if Y (j + 1) = Y j ∧ X j + X (j + 1) = 2 * x + 1 ∧ Y j < y then 1 else 0) else 0) := by
  rw [Finset.mem_Ico] at hj
  have h1 := hadj j (by omega)
  unfold Lt Rt
  rcases h1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have e : (X (j + 1) = X j - 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, add_zero]
    clear hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (X (j + 1) = X j + 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, zero_add]
    clear hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, ↓reduceIte, add_zero]
    split_ifs <;> rfl
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, ↓reduceIte, add_zero]
    split_ifs <;> rfl

theorem G_hor (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b)
    (x y : ℤ) (hq : OffV X Y a b x y) :
    G X Y a b (x + 1) y = G X Y a b x y +
      ((if X a + X (a + 1) = 2 * x + 1 ∧ y ≤ Y a then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 ∧ y ≤ Y b then 1 else 0)) := by
  have h1 : L X Y a b (x + 1) y + R X Y a b x y =
      (if Y (a + 1) = Y a ∧ X a + X (a + 1) = 2 * x + 1 ∧ Y a < y then 1 else 0) +
      (if Y (b + 1) = Y b ∧ X b + X (b + 1) = 2 * x + 1 ∧ Y b < y then 1 else 0) := by
    unfold L R
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j hj => hor_term X Y a b n hadj hbn hab x y j hj),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_Ico.2 ⟨le_refl a, by omega⟩),
      if_pos (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]
  have h2 := L_eq_R X Y a b n hadj hbn hab ha hb x y hq
  have hpa := hadj a (by omega)
  have hpb := hadj b hbn
  have h3 : cl X a b (x + 1) + cl X a b x =
      (if X a + X (a + 1) = 2 * x + 1 then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 then 1 else 0) := by
    unfold cl
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  have h4 : (if Y (a + 1) = Y a ∧ X a + X (a + 1) = 2 * x + 1 ∧ Y a < y then (1 : ZMod 2)
        else 0) +
      (if Y (b + 1) = Y b ∧ X b + X (b + 1) = 2 * x + 1 ∧ Y b < y then 1 else 0) +
      ((if X a + X (a + 1) = 2 * x + 1 then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 then 1 else 0)) =
      (if X a + X (a + 1) = 2 * x + 1 ∧ y ≤ Y a then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 ∧ y ≤ Y b then 1 else 0) := by
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  unfold G
  rw [← h4, ← h1, ← h3, h2]
  generalize L X Y a b (x + 1) y = u
  generalize R X Y a b x y = v
  generalize cl X a b (x + 1) = c1
  generalize cl X a b x = c0
  revert u v c1 c0
  decide

theorem L_vert (x y : ℤ) (hq : OffV X Y a b x y) :
    L X Y a b x (y + 1) = L X Y a b x y := by
  unfold L
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hq1 : ¬ (a + 1 ≤ j ∧ j ≤ b ∧ X j = x ∧ Y j = y) :=
    fun h => hq j h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  have hq2 : ¬ (a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧ X (j + 1) = x ∧ Y (j + 1) = y) :=
    fun h => hq (j + 1) h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  unfold Lt
  split_ifs <;> first | rfl | decide | (exfalso; omega)

theorem G_vert (x y : ℤ) (hq : OffV X Y a b x y) :
    G X Y a b x (y + 1) = G X Y a b x y := by
  unfold G
  rw [L_vert X Y a b x y hq]

/-- South-visible horizontal edge (`MW17.Visible` in coordinates). -/
def Vis (n j : ℕ) : Prop :=
  j < n ∧ Y (j + 1) = Y j ∧ ∀ k, k < n → k ≠ j →
    ¬ (X k + X (k + 1) = X j + X (j + 1) ∧ Y k + Y (k + 1) ≤ Y j + Y (j + 1))

/-- **KEY.** Of two south-visible horizontal edges in different columns, the later one points
away from the earlier one. -/
theorem key (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n)
    (hab : a < b) (hva : Vis X Y n a) (hvb : Vis X Y n b)
    (hcol : X a + X (a + 1) ≠ X b + X (b + 1)) :
    0 < (X (b + 1) - X b) * ((X b + X (b + 1)) - (X a + X (a + 1))) := by
  obtain ⟨hbn, hb, hvb'⟩ := hvb
  obtain ⟨han, ha, hva'⟩ := hva
  by_contra hneg
  have offV : ∀ j, b < j → j ≤ n → OffV X Y a b (X j) (Y j) := by
    intro j hj hjn k hk1 hk2 hk
    have := hinj k j (by omega) hjn hk.1 hk.2
    omega
  have step : ∀ j, b < j → j < n →
      G X Y a b (X (j + 1)) (Y (j + 1)) = G X Y a b (X j) (Y j) := by
    intro j hj hjn
    rcases hadj j hjn with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hA : ¬ (X a + X (a + 1) = 2 * X j + 1 ∧ Y j ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X j + 1 ∧ Y j ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      rw [hx, hy, G_hor X Y a b n hadj hbn hab ha hb (X j) (Y j) (offV j hj hjn.le),
        if_neg hA, if_neg hB, add_zero, add_zero]
    · have hA : ¬ (X a + X (a + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      have e1 : X j = X (j + 1) + 1 := by omega
      rw [e1, ← hy, G_hor X Y a b n hadj hbn hab ha hb (X (j + 1)) (Y (j + 1))
        (offV (j + 1) (by omega) (by omega)), if_neg hA, if_neg hB, add_zero, add_zero]
    · rw [hx, hy, G_vert X Y a b (X j) (Y j) (offV j hj hjn.le)]
    · have h' := offV (j + 1) (by omega) (by omega)
      rw [hx] at h'
      rw [hx, show Y j = Y (j + 1) + 1 by omega, G_vert X Y a b (X j) (Y (j + 1)) h']
  have chain : ∀ t, b + 1 + t ≤ n →
      G X Y a b (X (b + 1 + t)) (Y (b + 1 + t)) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      rw [show b + 1 + (t + 1) = (b + 1 + t) + 1 by omega,
        step (b + 1 + t) (by omega) (by omega), ih (by omega)]
  have hGn : G X Y a b (X n) (Y n) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    have h := chain (n - (b + 1)) (by omega)
    rwa [show b + 1 + (n - (b + 1)) = n by omega] at h
  have bound : ∀ k, k ≤ n → X k ≤ X 0 + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have h1 := hadj k (by omega)
      have h2 := ih (by omega)
      omega
  have row : ∀ t : ℕ, G X Y a b (X n + t) (Y n) = G X Y a b (X n) (Y n) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hoff : OffV X Y a b (X n + t) (Y n) := by
        intro k hk1 hk2 hk
        have := htop k (by omega)
        omega
      have hA : ¬ (X a + X (a + 1) = 2 * (X n + t) + 1 ∧ Y n ≤ Y a) := by
        have := htop a (by omega); omega
      have hB : ¬ (X b + X (b + 1) = 2 * (X n + t) + 1 ∧ Y n ≤ Y b) := by
        have := htop b hbn; omega
      rw [show X n + ((t + 1 : ℕ) : ℤ) = (X n + t) + 1 by omega,
        G_hor X Y a b n hadj hbn hab ha hb (X n + t) (Y n) hoff, if_neg hA, if_neg hB,
        add_zero, add_zero, ih]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, X 0 + b + 2 ≤ X n + t :=
    ⟨(X 0 + b + 2 - X n).toNat, by have := Int.self_le_toNat (X 0 + b + 2 - X n); omega⟩
  have top0 : G X Y a b (X n) (Y n) = 0 := by
    rw [← row t]
    have hL : L X Y a b (X n + t) (Y n) = 0 := by
      unfold L
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 := bound j (by omega)
      have h2 := bound (j + 1) (by omega)
      unfold Lt
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    have hcl : cl X a b (X n + t) = 0 := by
      have h1 := bound a (by omega)
      have h2 := bound (a + 1) (by omega)
      have h3 := bound b (by omega)
      have h4 := bound (b + 1) (by omega)
      unfold cl
      split_ifs <;> first | rfl | (exfalso; omega)
    unfold G
    rw [hL, hcl, add_zero]
  have bot1 : G X Y a b (X (b + 1)) (Y (b + 1)) = 1 := by
    have hpa := hadj a han
    rcases hadj b hbn with ⟨_, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hlt : X b + X (b + 1) < X a + X (a + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = 1 by omega, one_mul]
        omega
      have hL : L X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold L
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inr ⟨by omega, by omega⟩)]
      unfold G
      rw [hL, hcl, zero_add]
    · have hgt : X a + X (a + 1) < X b + X (b + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = -1 by omega, neg_one_mul]
        omega
      have hR : R X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold R
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hLR := L_eq_R X Y a b n hadj hbn hab ha hb (X (b + 1)) (Y (b + 1))
        (offV (b + 1) (by omega) (by omega))
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inl ⟨by omega, by omega⟩)]
      unfold G
      rw [hLR, hR, hcl, zero_add]
    · exfalso; omega
    · exfalso; omega
  rw [hGn, bot1] at top0
  exact absurd top0 (by decide)

/-! ## Lowest crossings and their order -/

/-- Edge `j` crosses the doubled column `c2`. -/
def Cross (n : ℕ) (c2 : ℤ) (j : ℕ) : Prop := j < n ∧ X j + X (j + 1) = c2

/-- Edge `j` is a lowest crossing of the doubled column `c2`. -/
def Lowest (n : ℕ) (c2 : ℤ) (j : ℕ) : Prop :=
  Cross X n c2 j ∧ ∀ k, Cross X n c2 k → Y j + Y (j + 1) ≤ Y k + Y (k + 1)

theorem lowest_exists (n : ℕ) (c2 : ℤ) (h : ∃ j, Cross X n c2 j) :
    ∃ j, Lowest X Y n c2 j := by
  classical
  obtain ⟨j0, hj0n, hj0x⟩ := h
  have hs : ((Finset.range n).filter (fun j => X j + X (j + 1) = c2)).Nonempty :=
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0n, hj0x⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun j => Y j + Y (j + 1)) hs
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  exact ⟨j, ⟨Finset.mem_range.1 hj1, hj2⟩, fun k hk =>
    hmin k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk.1, hk.2⟩)⟩

theorem lowest_vis (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (c : ℤ) (j : ℕ) (hj : Lowest X Y n (2 * c + 1) j) : Vis X Y n j := by
  obtain ⟨⟨hjn, hjx⟩, hmin⟩ := hj
  have hjh := hadj j hjn
  have hy : Y (j + 1) = Y j := by
    rcases hjh with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; omega
  refine ⟨hjn, hy, fun k hk hkj hc => ?_⟩
  obtain ⟨h1, h2⟩ := hc
  have h3 := hmin k ⟨hk, h1.trans hjx⟩
  have hkh := hadj k hk
  have hky : Y (k + 1) = Y k := by
    rcases hkh with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; omega
  have hYk : Y k = Y j := by omega
  by_cases hxe : X k = X j
  · exact hkj (hinj k j (by omega) (by omega) hxe hYk)
  · have e1 : X k = X (j + 1) := by omega
    have e2 : X (k + 1) = X j := by omega
    have k1 := hinj k (j + 1) (by omega) (by omega) e1 (by omega)
    have k2 := hinj (k + 1) j (by omega) (by omega) e2 (by omega)
    omega

theorem lowest_unique (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (c : ℤ) (j j' : ℕ) (hj : Lowest X Y n (2 * c + 1) j) (hj' : Lowest X Y n (2 * c + 1) j') :
    j = j' := by
  by_contra hne
  have hv := lowest_vis X Y n hadj hinj c j hj
  exact hv.2.2 j' hj'.1.1 (Ne.symm hne)
    ⟨hj'.1.2.trans hj.1.2.symm, hj'.2 j hj.1⟩

theorem dir_pm (n : ℕ) (hadj : Adj X Y n) (j : ℕ) (hj : Vis X Y n j) :
    X (j + 1) - X j = 1 ∨ X (j + 1) - X j = -1 := by
  rcases hadj j hj.1 with ⟨_, h | h⟩ | ⟨_, h | h⟩
  · left; omega
  · right; omega
  · exfalso; have := hj.2.1; omega
  · exfalso; have := hj.2.1; omega

/-- A visible edge strictly beyond `v` in `v`'s direction comes later and points the same way. -/
theorem after_visible (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n) (v f : ℕ) (hv : Vis X Y n v) (hf : Vis X Y n f)
    (hcol : 0 < (X (v + 1) - X v) * ((X f + X (f + 1)) - (X v + X (v + 1)))) :
    v < f ∧ X (f + 1) - X f = X (v + 1) - X v := by
  have hne : X f + X (f + 1) ≠ X v + X (v + 1) := by
    intro h; rw [h, sub_self, mul_zero] at hcol; exact lt_irrefl 0 hcol
  have hdv := dir_pm X Y n hadj v hv
  have hdf := dir_pm X Y n hadj f hf
  rcases lt_trichotomy f v with hlt | heq | hgt
  · exfalso
    have hk := key X Y f v n hadj hinj htop hlt hf hv hne
    rcases hdv with h | h <;> rw [h] at hk hcol <;> linarith
  · exfalso; subst heq; exact hne rfl
  · have hk := key X Y v f n hadj hinj htop hgt hv hf (Ne.symm hne)
    refine ⟨hgt, ?_⟩
    rcases hdv with h | h <;> rcases hdf with h' | h' <;> rw [h] at hcol <;> rw [h'] at hk <;>
      first | exact h'.trans h.symm | (exfalso; linarith)

/-- Two visible edges pointing the same way `eps` are ordered like their columns along `eps`. -/
theorem visible_order (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n) (f f' : ℕ) (hf : Vis X Y n f) (hf' : Vis X Y n f')
    (hd : X (f + 1) - X f = X (f' + 1) - X f')
    (hcol : 0 < (X (f + 1) - X f) * ((X f' + X (f' + 1)) - (X f + X (f + 1)))) : f < f' := by
  have hne : X f + X (f + 1) ≠ X f' + X (f' + 1) := by
    intro h; rw [h, sub_self, mul_zero] at hcol; exact lt_irrefl 0 hcol
  rcases lt_trichotomy f f' with hlt | heq | hgt
  · exact hlt
  · exfalso; subst heq; exact hne rfl
  · exfalso
    have hk := key X Y f' f n hadj hinj htop hgt hf' hf (Ne.symm hne)
    have hdf := dir_pm X Y n hadj f hf
    rcases hdf with h | h <;> rw [h] at hk hcol <;> linarith

/-- Discrete intermediate value: a path from column `≤ c` to column `> c` crosses `2c+1`. -/
theorem cross_exists (n : ℕ) (hadj : Adj X Y n) (c : ℤ) (h0 : X 0 ≤ c) :
    ∀ k, k ≤ n → c < X k → ∃ j, j < k ∧ X j + X (j + 1) = 2 * c + 1 := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro hk h
    by_cases hc : X k ≤ c
    · refine ⟨k, by omega, ?_⟩
      rcases hadj k (by omega) with ⟨_, h1 | h1⟩ | ⟨h1, _⟩ <;> omega
    · obtain ⟨j, hj, hj2⟩ := ih (by omega) (by omega)
      exact ⟨j, by omega, hj2⟩

end MW17.RepKey
