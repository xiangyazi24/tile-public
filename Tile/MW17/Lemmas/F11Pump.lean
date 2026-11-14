/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Record
import Tile.MW17.Visibility
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F11/F12 base: the pumping of a list path (MW17 Definition 2.4; ANSWER-d8 §9.6.2, D2)

For a list path `P` and `i < j`, with `Δ = pos P_j - pos P_i` and `d = j - i`, the pumping `q` is
the infinite word with `q_t = P_t` for `t ≤ j` and `q_{t+d} = q_t + Δ` for `t > i`.  It is written
in closed form: for `t > i`, `q_t = P_{i+1+(t-i-1)%d} + ((t-i-1)/d) Δ`.
-/

namespace MW17.Pump

open Tile Tile.ATAM MW17

variable {Label : Type*} [DecidableEq Label]

/-- Translate a tile by `v`, keeping its type. -/
def trT (v : MW17.Pos) (a : PTile Label) : PTile Label := (a.1 + v, a.2)

/-- `n • v`, written out on coordinates. -/
def scaleV (n : ℕ) (v : MW17.Pos) : MW17.Pos := fun k => (n : ℤ) * v k

/-- The pumping vector `Δ = pos P_j - pos P_i`. -/
def delta (P : List (PTile Label)) (i j : ℕ) : MW17.Pos := ps P j - ps P i

/-- The pumping of `P` between `i` and `j`, as a function of the index. -/
def pumpW (P : List (PTile Label)) (i j t : ℕ) : PTile Label :=
  if t ≤ i then tl P t
  else trT (scaleV ((t - i - 1) / (j - i)) (delta P i j)) (tl P (i + 1 + (t - i - 1) % (j - i)))

/-- The prefix `q[0..n-1]` of the pumping, as a list of `n` tiles. -/
def pumpL (P : List (PTile Label)) (i j n : ℕ) : List (PTile Label) :=
  (List.range n).map (pumpW P i j)

omit [DecidableEq Label] in
theorem trT_zero (a : PTile Label) : trT (0 : MW17.Pos) a = a := by
  simp [trT]

omit [DecidableEq Label] in
theorem trT_trT (u v : MW17.Pos) (a : PTile Label) : trT v (trT u a) = trT (u + v) a := by
  simp [trT, add_assoc]

theorem scaleV_zero (v : MW17.Pos) : scaleV 0 v = 0 := by
  funext k; simp [scaleV]

theorem scaleV_succ (n : ℕ) (v : MW17.Pos) : scaleV (n + 1) v = scaleV n v + v := by
  funext k; simp [scaleV, add_mul]

omit [DecidableEq Label] in
/-- `q_t = P_t` for `t ≤ j`. -/
theorem pumpW_of_le (P : List (PTile Label)) {i j t : ℕ} (hij : i < j) (ht : t ≤ j) :
    pumpW P i j t = tl P t := by
  unfold pumpW
  split_ifs with h
  · rfl
  · have h1 : t - i - 1 < j - i := by omega
    rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, scaleV_zero, trT_zero]
    congr 1
    omega

omit [DecidableEq Label] in
/-- `q_{t+d} = q_t + Δ` for `t > i`, tiles included. -/
theorem pumpW_period (P : List (PTile Label)) {i j t : ℕ} (hij : i < j) (ht : i < t) :
    pumpW P i j (t + (j - i)) = trT (delta P i j) (pumpW P i j t) := by
  have hd : 0 < j - i := by omega
  have e : t + (j - i) - i - 1 = (t - i - 1) + (j - i) := by omega
  unfold pumpW
  rw [if_neg (by omega), if_neg (by omega), e, Nat.add_div_right _ hd, Nat.add_mod_right, trT_trT,
    ← scaleV_succ]

omit [DecidableEq Label] in
/-- At `t = i` the period holds for positions only: `pos q_j = pos q_i + Δ`. -/
theorem pumpW_period_i (P : List (PTile Label)) {i j : ℕ} (hij : i < j) :
    (pumpW P i j (i + (j - i))).1 = (pumpW P i j i).1 + delta P i j := by
  rw [show i + (j - i) = j by omega, pumpW_of_le P hij le_rfl, pumpW_of_le P hij hij.le]
  funext k
  simp [delta, ps]

omit [DecidableEq Label] in
theorem pumpL_length (P : List (PTile Label)) (i j n : ℕ) : (pumpL P i j n).length = n := by
  simp [pumpL]

omit [DecidableEq Label] in
theorem tl_pumpL (P : List (PTile Label)) {i j n t : ℕ} (ht : t < n) :
    tl (pumpL P i j n) t = pumpW P i j t := by
  simp [tl, pumpL, ht]

omit [DecidableEq Label] in
theorem ps_pumpL (P : List (PTile Label)) {i j n t : ℕ} (ht : t < n) :
    ps (pumpL P i j n) t = (pumpW P i j t).1 := by
  simp [ps, tl_pumpL P ht]

end MW17.Pump
