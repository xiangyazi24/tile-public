/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.CurveKit
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16: the escape lemma (Lemma T Step 6, Lemma S (iv) and (LS), in one statement)

A simple closed walk `w` on the doubled lattice, all of it at doubled height `≤ 2h - 2`, with a
step `i0` traversed in direction `σ` (`+1` east, `-1` west) whose closed south ray meets `w` only
at its top (hypothesis of (SR)).  A lattice tail `f 0, …, f n` starts at the corner
`w.vertex (r + 1) = dbl (f 0)`, never touches `w` again (cells `f 1 … f n` and all tail
midpoints are off `w`), and ends at height `≥ h`.  Then the first tail edge leaves `w` on its
`σ`-turn side: for `σ = 1` the direction of the tail edge comes after the outgoing direction of
`w` in the turn order (`tauP`), for `σ = -1` it does not.  Proof: (LP) puts the end of the tail
outside, (G) carries this to the first tail edge, (SR) says that outside is the right side for
`σ = 1` and the left side for `σ = -1`, and (LS) (`side_of_turn`) turns the side into a turn.
Only F14 (`closedWalk_parity` and its corollaries) is used; no Jordan curve theorem.
-/

namespace MW17.Escape

open Tile Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Planar MW17.Curve

theorem escape (w : ClosedWalk) (hs : w.IsSimple) (h : ℤ)
    (hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ 2 * h - 2)
    {i0 : ℕ} (hi0 : i0 < w.length) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdir : w.vertex (i0 + 1) = ((w.vertex i0).1 + σ, (w.vertex i0).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i0 + 1)).1 →
      (w.vertex (i0 + 1)).2 ≤ (w.vertex j).2)
    {r : ℕ} (hr : r + 1 < w.length)
    (f : ℕ → MW17.Pos) (n : ℕ) (hf0 : dbl (f 0) = w.vertex (r + 1))
    (hstep : ∀ j < n, Nbr (f j) (f (j + 1)))
    (hcell : ∀ j, 1 ≤ j → j ≤ n → ¬ w.Visits (dbl (f j)))
    (hmid : ∀ j < n, ¬ w.Visits (midP (f j) (f (j + 1))))
    (hhigh : h ≤ f n 1) :
    (tauP (w.vertex r - w.vertex (r + 1)) (w.vertex (r + 1 + 1) - w.vertex (r + 1)) <
        tauP (w.vertex r - w.vertex (r + 1)) (midP (f 0) (f 1) - w.vertex (r + 1))) ↔
      σ = 1 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have := hlow (r + 1) (by omega)
      rw [← hf0] at this
      simp only [dbl] at this
      omega
    · exact hpos
  have hm : ¬ w.Visits (midP (f 0) (f 1)) := hmid 0 hn
  have vpn : w.vertexParity (dbl (f n)) = 0 := side_eq_zero_of_high w h hlow (f n) hhigh
  have along := side_eq_along w (fun t => f (t + 1)) (n - 1)
    (fun t ht => hstep (t + 1) (by omega))
    (fun t ht => hcell (t + 1) (by omega) (by omega))
    (fun t ht => hmid (t + 1) (by omega))
  simp only [show n - 1 + 1 = n by omega, Nat.zero_add] at along
  have st := w.vertexParity_eq_of_unitStep (unitStep_dbl_midP (hstep 0 hn)).2 hm (hcell 1 le_rfl hn)
  have hmstep : UnitStep (w.vertex (r + 1)) (midP (f 0) (f 1)) := by
    rw [← hf0]; exact (unitStep_dbl_midP (hstep 0 hn)).1
  have VPm := vertexParity_eq_leftCell w hmstep hm
  have hL : w.parity (leftCell (w.vertex (r + 1)) (midP (f 0) (f 1))) = 0 := by
    rw [← VPm, st, ← along, vpn]
  have T := side_of_turn w hs hr hmstep
    (fun e => hm ⟨r, by omega, e.symm⟩) (fun e => hm ⟨r + 1 + 1, by omega, e.symm⟩)
  have R := rightParity_eq w hs (i := r + 1) (j := i0) hr hi0
  rcases hσ with rfl | rfl
  · have sr := sr_east w hs hi0 hdir hray
    exact ⟨fun _ => rfl, fun _ => T.1 (by rw [hL, R, sr.1])⟩
  · have sr := sr_west w hs hi0 hdir (by simpa using hray)
    constructor
    · intro ht
      have := T.2 ht
      rw [hL, R, sr.2] at this
      exact absurd this (by decide)
    · intro h1; norm_num at h1

/-- On a lattice cycle `c 0, …, c N = c 0` injective on `[0, N)`, equal cells at indices `≤ N`
have equal indices up to the identification `0 ~ N`. -/
theorem cyc_eq {c : ℕ → MW17.Pos} {N : ℕ} (hcyc : c N = c 0)
    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (e : c a = c b) : a = b ∨ (a = 0 ∧ b = N) ∨ (a = N ∧ b = 0) := by
  rcases Nat.lt_or_ge a N with ha' | ha'
  · rcases Nat.lt_or_ge b N with hb' | hb'
    · exact Or.inl (hinj a ha' b hb' e)
    · rw [show b = N by omega, hcyc] at e
      have := hinj a ha' 0 (by omega) e
      omega
  · rw [show a = N by omega, hcyc] at e
    rcases Nat.lt_or_ge b N with hb' | hb'
    · have := hinj 0 (by omega) b hb' e
      omega
    · omega

/-- The escape lemma for a lattice polygon `c 0, …, c N = c 0` (simple, every cell at height
`≤ h - 1`), whose edge `i0` runs horizontally in direction `σ` with no polygon edge midpoint
below it on its vertical line, and a lattice tail `f` that starts at the corner `c r`, avoids the
polygon afterwards and reaches height `h`: the tail leaves `c r` on the `σ`-turn side. -/
theorem polygon_escape (c : ℕ → MW17.Pos) (N : ℕ) (hN : 3 ≤ N) (hcyc : c N = c 0)
    (hadj : ∀ j < N, Nbr (c j) (c (j + 1)))
    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j)
    (h : ℤ) (hlow : ∀ j < N, c j 1 ≤ h - 1)
    {i0 : ℕ} (hi0 : i0 < N) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdir : c (i0 + 1) 0 = c i0 0 + σ) (hhor : c (i0 + 1) 1 = c i0 1)
    (hray : ∀ j < N, c j 0 + c (j + 1) 0 = c i0 0 + c (i0 + 1) 0 →
      c i0 1 + c (i0 + 1) 1 ≤ c j 1 + c (j + 1) 1)
    {r : ℕ} (hr0 : 0 < r) (hr : r < N)
    (f : ℕ → MW17.Pos) (n : ℕ) (hf0 : f 0 = c r)
    (hstep : ∀ j < n, Nbr (f j) (f (j + 1)))
    (hoff : ∀ j, 1 ≤ j → j ≤ n → ∀ i < N, f j ≠ c i)
    (hhigh : h ≤ f n 1) :
    (MW17.tauIndex (c (r - 1) - c r) (c (r + 1) - c r) <
        MW17.tauIndex (c (r - 1) - c r) (f 1 - c r)) ↔ σ = 1 := by
  have hsteps : (arc c 0 (2 * N)).Steps :=
    arc_steps c 0 (2 * N) (fun j _ hj => hadj _ (by omega))
  have hclose : 0 < (arc c 0 (2 * N)).n →
      UnitStep ((arc c 0 (2 * N)).f ((arc c 0 (2 * N)).n - 1)) ((arc c 0 (2 * N)).f 0) := by
    intro _
    have hs := (unitStep_dbl_midP (hadj (N - 1) (by omega))).2
    rw [show N - 1 + 1 = N by omega, hcyc] at hs
    rw [arc_n, arc_f, arc_f, dpt_of_odd (i := N - 1) (show 0 + (2 * N - 1) = 2 * (N - 1) + 1 by omega),
      dpt_of_even (i := 0) (show 0 + 0 = 2 * 0 by omega), show N - 1 + 1 = N by omega, hcyc]
    exact hs
  obtain ⟨w, hw⟩ : ∃ w : ClosedWalk, w = (arc c 0 (2 * N)).close hsteps hclose := ⟨_, rfl⟩
  have hwl : w.length = 2 * N := by subst hw; rfl
  have hwv : ∀ j, j < 2 * N → w.vertex j = dpt c j := by
    intro j hj; subst hw
    rw [Seg.close_vertex (show j < (arc c 0 (2 * N)).n from hj), arc_f, Nat.zero_add]
  have hwvis : ∀ q, w.Visits q ↔ (arc c 0 (2 * N)).Mem q := by
    intro q; subst hw; exact Seg.close_visits (by rw [arc_n]; omega)
  have hwmem : ∀ j, (arc c 0 (2 * N)).Mem (w.vertex j) := by
    intro j; subst hw; exact Seg.close_vertex_mem (by rw [arc_n]; omega) j
  have hws : w.IsSimple := by
    subst hw
    refine Seg.close_isSimple (by rw [arc_n]; omega) ?_
    intro u hu v hv e
    rw [arc_n] at hu hv
    rw [arc_f, arc_f, Nat.zero_add, Nat.zero_add] at e
    rcases dpt_eq c (hadj _ (by omega)) (hadj _ (by omega)) e with
      ⟨i, i', rfl, rfl, e'⟩ | ⟨i, i', rfl, rfl, e' | e'⟩
    · have := hinj i (by omega) i' (by omega) e'; omega
    · have := hinj i (by omega) i' (by omega) e'.1; omega
    · have h1 := cyc_eq hcyc hinj (a := i) (b := i' + 1) (by omega) (by omega) e'.1
      have h2 := cyc_eq hcyc hinj (a := i + 1) (b := i') (by omega) (by omega) e'.2
      omega
  have hcoord : ∀ q, (arc c 0 (2 * N)).Mem q →
      (∃ i < N, q.1 = 2 * c i 0 ∧ q.2 = 2 * c i 1) ∨
      (∃ i < N, q.1 = c i 0 + c (i + 1) 0 ∧ q.2 = c i 1 + c (i + 1) 1) := by
    intro q hq
    rcases arc_pt hq with ⟨i, -, hi, rfl⟩ | ⟨i, -, hi, rfl⟩
    · exact Or.inl ⟨i, by omega, rfl, rfl⟩
    · exact Or.inr ⟨i, by omega, rfl, rfl⟩
  have hlowN : ∀ j ≤ N, c j 1 ≤ h - 1 := by
    intro j hj
    rcases Nat.lt_or_ge j N with hj' | hj'
    · exact hlow j hj'
    · rw [show j = N by omega, hcyc]; exact hlow 0 (by omega)
  have hv1 : (w.vertex (2 * i0 + 1)).1 = c i0 0 + c (i0 + 1) 0 := by
    rw [hwv (2 * i0 + 1) (by omega), dpt_odd]; rfl
  have hv2 : (w.vertex (2 * i0 + 1)).2 = c i0 1 + c (i0 + 1) 1 := by
    rw [hwv (2 * i0 + 1) (by omega), dpt_odd]; rfl
  have E := escape w hws h
    (fun j _ => by
      rcases hcoord _ (hwmem j) with ⟨i, hi, -, e2⟩ | ⟨i, hi, -, e2⟩
      · have := hlowN i (by omega); omega
      · have := hlowN i (by omega); have := hlowN (i + 1) (by omega); omega)
    (i0 := 2 * i0) (by rw [hwl]; omega) hσ
    (by
      rw [hwv (2 * i0 + 1) (by omega), hwv (2 * i0) (by omega), dpt_odd, dpt_even]
      simp only [dbl, midP, Prod.mk.injEq]
      constructor <;> omega)
    (fun j _ hx => by
      rw [hv1] at hx; rw [hv2]
      rcases hcoord _ (hwmem j) with ⟨i, hi, e1, e2⟩ | ⟨i, hi, e1, e2⟩
      · omega
      · rw [e2]; rw [e1] at hx; exact hray i hi hx)
    (r := 2 * r - 1) (by rw [hwl]; omega) f n
    (by rw [show 2 * r - 1 + 1 = 2 * r by omega, hwv (2 * r) (by omega), dpt_even, hf0])
    hstep
    (fun j hj1 hjn hv => by
      rcases hcoord _ ((hwvis _).1 hv) with ⟨i, hi, e1, e2⟩ | ⟨i, hi, e1, e2⟩
      · simp only [dbl] at e1 e2
        exact hoff j hj1 hjn i hi (pos_ext (by omega) (by omega))
      · simp only [dbl] at e1 e2
        have := hadj i hi; rw [nbr_iff] at this; omega)
    (fun j hj hv => by
      rcases hcoord _ ((hwvis _).1 hv) with ⟨i, hi, e1, e2⟩ | ⟨i, hi, e1, e2⟩
      · simp only [midP] at e1 e2
        have := hstep j hj; rw [nbr_iff] at this; omega
      · have e : midP (f j) (f (j + 1)) = midP (c i) (c (i + 1)) := Prod.ext e1 e2
        rcases midP_inj (hstep j hj) (hadj i hi) e with ⟨-, e3⟩ | ⟨-, e3⟩
        · rcases Nat.lt_or_ge (i + 1) N with h1 | h1
          · exact hoff (j + 1) (by omega) (by omega) (i + 1) h1 e3
          · rw [show i + 1 = N by omega, hcyc] at e3
            exact hoff (j + 1) (by omega) (by omega) 0 (by omega) e3
        · exact hoff (j + 1) (by omega) (by omega) i hi e3)
    hhigh
  have v0 : w.vertex (2 * r - 1) = midP (c (r - 1)) (c r) := by
    rw [hwv (2 * r - 1) (by omega), dpt_of_odd (i := r - 1) (by omega),
      show r - 1 + 1 = r by omega]
  have v1 : w.vertex (2 * r - 1 + 1) = dbl (c r) := by
    rw [show 2 * r - 1 + 1 = 2 * r by omega, hwv (2 * r) (by omega), dpt_even]
  have v2 : w.vertex (2 * r - 1 + 1 + 1) = midP (c r) (c (r + 1)) := by
    rw [show 2 * r - 1 + 1 + 1 = 2 * r + 1 by omega, hwv (2 * r + 1) (by omega), dpt_odd]
  rw [v2, v1, v0] at E
  have d0 : Point.ofPosition (c (r - 1) - c r) = midP (c (r - 1)) (c r) - dbl (c r) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d1 : Point.ofPosition (c (r + 1) - c r) = midP (c r) (c (r + 1)) - dbl (c r) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d2 : Point.ofPosition (f 1 - c r) = midP (f 0) (f 1) - dbl (c r) := by
    rw [hf0]; ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  rw [tauIndex_eq_tauP, tauIndex_eq_tauP, d0, d1, d2]
  exact E

end MW17.Escape
