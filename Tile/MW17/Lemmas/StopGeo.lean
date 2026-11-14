/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Escape
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16: the geometric core of Lemma S (ANSWER-d8 §6 (ii)-(iv))

`stop_geo`: a lattice path `e[p..u]` whose open part avoids a set `V`, a relation `R` (the edges
of the graph `G_S`) inside `V` joining `e u` to `e p`, everything at height `≤ h - 1`, the edge
`p → p+1` horizontal in direction `σ` with no lower edge midpoint of `e[p..u]` and no `R`-edge
midpoint at or below it on its vertical line.  A simple path `f` that agrees with `e` at `p` and
`p + 1` and ends at height `≥ h` has a last contact `j > p` with the closed curve
`e[p..u] β` (`β` a shortest `R`-chain from `e u` to `e p`): either `f j ∈ V` (case (2)), or
`f j = e r` with `p < r < u` and the tail leaves on the `σ`-turn side (case (1)).  Only F14
(through `polygon_escape`) is used.
-/

namespace MW17.StopGeo

open Tile Tile.Geometry Tile.Geometry.Planar
open MW17 MW17.Planar MW17.Curve MW17.Escape

/-- A relation chain from `a` to `b` of least length is injective. -/
theorem exists_simple_chain {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (β : ℕ → α), β 0 = a ∧ β n = b ∧ (∀ j < n, R (β j) (β (j + 1))) ∧
      ∀ i ≤ n, ∀ j ≤ n, β i = β j → i = j := by
  classical
  have hex : ∃ n, ∃ β : ℕ → α, β 0 = a ∧ β n = b ∧ ∀ j < n, R (β j) (β (j + 1)) := by
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | @tail b' c' _ hbc ih =>
      obtain ⟨n, β, h0, hn, hs⟩ := ih
      refine ⟨n + 1, fun j => if j ≤ n then β j else c', by simp [h0], by simp, ?_⟩
      intro j hj
      by_cases hjn : j < n
      · simp only [show j ≤ n by omega, show j + 1 ≤ n by omega, ↓reduceIte]
        exact hs j hjn
      · have hjn' : j = n := by omega
        rw [hjn']
        simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte]
        rw [hn]; exact hbc
  refine ⟨Nat.find hex, ?_⟩
  obtain ⟨β, h0, hn, hs⟩ := Nat.find_spec hex
  refine ⟨β, h0, hn, hs, ?_⟩
  have key : ∀ i j, i < j → j ≤ Nat.find hex → β i ≠ β j := by
    intro i j hij hj e
    have hlt : Nat.find hex - (j - i) < Nat.find hex := by omega
    apply Nat.find_min hex hlt
    refine ⟨fun k => if k ≤ i then β k else β (k + (j - i)), by simp [h0], ?_, ?_⟩
    · by_cases hc : Nat.find hex - (j - i) ≤ i
      · simp only [hc, ↓reduceIte]
        rw [show Nat.find hex - (j - i) = i by omega, e, show j = Nat.find hex by omega, hn]
      · simp only [hc, ↓reduceIte]
        rw [show Nat.find hex - (j - i) + (j - i) = Nat.find hex by omega, hn]
    · intro k hk
      by_cases hki : k < i
      · simp only [show k ≤ i by omega, show k + 1 ≤ i by omega, ↓reduceIte]
        exact hs k (by omega)
      · by_cases hki' : k = i
        · rw [hki']
          simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte]
          rw [e, show i + 1 + (j - i) = j + 1 by omega]
          exact hs j (by omega)
        · simp only [show ¬ (k ≤ i) by omega, show ¬ (k + 1 ≤ i) by omega, ↓reduceIte]
          rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hs _ (by omega)
  intro i hi j hj e
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd e (key i j hij hj)
  · exact hij
  · exact absurd e.symm (key j i hij hi)

theorem stop_geo (e : ℕ → MW17.Pos) {p u : ℕ} (hpu : p < u)
    (hadjE : ∀ j, p ≤ j → j < u → Nbr (e j) (e (j + 1)))
    (hinjE : ∀ i, p ≤ i → i ≤ u → ∀ j, p ≤ j → j ≤ u → e i = e j → i = j)
    (V : Set MW17.Pos) (R : MW17.Pos → MW17.Pos → Prop)
    (hRn : ∀ x y, R x y → Nbr x y) (hRV : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hconn : Relation.ReflTransGen R (e u) (e p))
    (hEV : ∀ j, p < j → j < u → e j ∉ V)
    (h : ℤ) (hlowE : ∀ j, p ≤ j → j ≤ u → e j 1 ≤ h - 1) (hlowV : ∀ x ∈ V, x 1 ≤ h - 1)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdir : e (p + 1) 0 = e p 0 + σ) (hhor : e (p + 1) 1 = e p 1)
    (hrayE : ∀ j, p ≤ j → j < u → e j 0 + e (j + 1) 0 = e p 0 + e (p + 1) 0 →
      e p 1 + e (p + 1) 1 ≤ e j 1 + e (j + 1) 1)
    (hrayR : ∀ x y, R x y → x 0 + y 0 = e p 0 + e (p + 1) 0 →
      e p 1 + e (p + 1) 1 < x 1 + y 1)
    (f : ℕ → MW17.Pos) (n : ℕ) (hpn : p + 1 ≤ n) (hfe : f p = e p)
    (hfe1 : f (p + 1) = e (p + 1))
    (hstep : ∀ j < n, Nbr (f j) (f (j + 1)))
    (hfinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j)
    (hhigh : h ≤ f n 1) :
    ∃ j, p + 1 ≤ j ∧ j < n ∧
      (∀ j', j < j' → j' ≤ n → ∀ i, p ≤ i → i ≤ u → f j' ≠ e i) ∧
      (f j ∈ V ∨ ∃ r, p < r ∧ r < u ∧ f j = e r ∧
        (MW17.tauIndex (e (r - 1) - e r) (e (r + 1) - e r) <
            MW17.tauIndex (e (r - 1) - e r) (f (j + 1) - e r) ↔ σ = 1)) := by
  classical
  obtain ⟨nb, β, hb0, hbn, hbs, hbinj⟩ := exists_simple_chain hconn
  have hnb : 1 ≤ nb := by
    rcases Nat.eq_zero_or_pos nb with h0 | h0
    · rw [h0] at hbn
      have := hinjE u (by omega) le_rfl p le_rfl (by omega) (hb0.symm.trans hbn)
      omega
    · exact h0
  have hbV : ∀ i ≤ nb, β i ∈ V := by
    intro i hi
    rcases Nat.lt_or_ge i nb with hi' | hi'
    · exact (hRV _ _ (hbs i hi')).1
    · have := (hRV _ _ (hbs (nb - 1) (by omega))).2
      rwa [show nb - 1 + 1 = i by omega] at this
  obtain ⟨c, hc⟩ : ∃ c : ℕ → MW17.Pos,
      c = fun j => if j < u - p then e (p + j) else β (j - (u - p)) := ⟨_, rfl⟩
  have hcE : ∀ j ≤ u - p, c j = e (p + j) := by
    intro j hj
    rw [hc]
    by_cases hj' : j < u - p
    · simp only [hj', ↓reduceIte]
    · simp only [hj', ↓reduceIte]
      rw [show j - (u - p) = 0 by omega, hb0, show p + j = u by omega]
  have hcB : ∀ j, u - p ≤ j → c j = β (j - (u - p)) := by
    intro j hj
    rw [hc]
    simp only [show ¬ j < u - p by omega, ↓reduceIte]
  have hN : 3 ≤ u - p + nb := by
    by_contra hcon
    have h1 : u = p + 1 := by omega
    have hr := hbs 0 (by omega)
    rw [hb0, show (0 : ℕ) + 1 = nb by omega, hbn, h1] at hr
    have := hrayR _ _ hr (by ring)
    omega
  have hcyc : c (u - p + nb) = c 0 := by
    rw [hcB (u - p + nb) (by omega), hcE 0 (by omega), show u - p + nb - (u - p) = nb by omega,
      hbn, Nat.add_zero]
  have hadj : ∀ j < u - p + nb, Nbr (c j) (c (j + 1)) := by
    intro j hj
    rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE j (by omega), hcE (j + 1) (by omega), show p + (j + 1) = p + j + 1 by omega]
      exact hadjE _ (by omega) (by omega)
    · rw [hcB j hj', hcB (j + 1) (by omega), show j + 1 - (u - p) = j - (u - p) + 1 by omega]
      exact hRn _ _ (hbs _ (by omega))
  have hinj : ∀ i < u - p + nb, ∀ j < u - p + nb, c i = c j → i = j := by
    have mixed : ∀ i < u - p, ∀ j, u - p ≤ j → j < u - p + nb → c i ≠ c j := by
      intro i hi j hj1 hj2 hij
      rw [hcE i (by omega), hcB j hj1] at hij
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · rw [hi0, Nat.add_zero, ← hbn] at hij
        have := hbinj _ le_rfl _ (by omega) hij
        omega
      · exact hEV (p + i) (by omega) (by omega) (by rw [hij]; exact hbV _ (by omega))
    intro i hi j hj hij
    rcases Nat.lt_or_ge i (u - p) with hi' | hi' <;>
      rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE i (by omega), hcE j (by omega)] at hij
      have := hinjE _ (by omega) (by omega) _ (by omega) (by omega) hij
      omega
    · exact absurd hij (mixed i hi' j hj' hj)
    · exact absurd hij.symm (mixed j hj' i hi' hi)
    · rw [hcB i hi', hcB j hj'] at hij
      have := hbinj _ (by omega) _ (by omega) hij
      omega
  have hlowc : ∀ j < u - p + nb, c j 1 ≤ h - 1 := by
    intro j hj
    rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE j (by omega)]; exact hlowE _ (by omega) (by omega)
    · rw [hcB j hj']; exact hlowV _ (hbV _ (by omega))
  have hc0 : c 0 = e p := by rw [hcE 0 (by omega), Nat.add_zero]
  have hc1 : c 1 = e (p + 1) := hcE 1 (by omega)
  have hray : ∀ j < u - p + nb, c j 0 + c (j + 1) 0 = c 0 0 + c (0 + 1) 0 →
      c 0 1 + c (0 + 1) 1 ≤ c j 1 + c (j + 1) 1 := by
    intro j hj hx
    rw [Nat.zero_add, hc0, hc1] at hx ⊢
    rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE j (by omega), hcE (j + 1) (by omega), show p + (j + 1) = p + j + 1 by omega]
        at hx ⊢
      exact hrayE _ (by omega) (by omega) hx
    · rw [hcB j hj', hcB (j + 1) (by omega), show j + 1 - (u - p) = j - (u - p) + 1 by omega]
        at hx ⊢
      exact le_of_lt (hrayR _ _ (hbs _ (by omega)) hx)
  obtain ⟨jj, hjj⟩ : ∃ jj, jj = Nat.findGreatest (fun j' => ∃ i < u - p + nb, f j' = c i) n :=
    ⟨_, rfl⟩
  have hPp1 : ∃ i < u - p + nb, f (p + 1) = c i := ⟨1, by omega, by rw [hc1, hfe1]⟩
  have hjj1 : p + 1 ≤ jj := by rw [hjj]; exact Nat.le_findGreatest hpn hPp1
  have hjjn : jj ≤ n := by rw [hjj]; exact Nat.findGreatest_le n
  have hPjj : ∃ i < u - p + nb, f jj = c i := by
    rw [hjj]; exact Nat.findGreatest_spec (P := fun j' => ∃ i < u - p + nb, f j' = c i) hpn hPp1
  have hafter : ∀ j', jj < j' → j' ≤ n → ∀ i < u - p + nb, f j' ≠ c i := by
    intro j' h1 h2 i hi e'
    rw [hjj] at h1
    exact Nat.findGreatest_is_greatest h1 h2 ⟨i, hi, e'⟩
  obtain ⟨i, hi, e'⟩ := hPjj
  have hjjlt : jj < n := by
    rcases Nat.lt_or_ge jj n with h' | h'
    · exact h'
    · have := hlowc i hi
      rw [← e', show jj = n by omega] at this
      omega
  refine ⟨jj, hjj1, hjjlt, fun j' h1 h2 i' hi1 hi2 e'' => hafter j' h1 h2 (i' - p) (by omega)
    (by rw [e'', hcE (i' - p) (by omega), show p + (i' - p) = i' by omega]), ?_⟩
  rcases Nat.lt_or_ge i (u - p) with hi' | hi'
  · rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · rw [hi0, hc0, ← hfe] at e'
      have := hfinj _ hjjn _ (by omega) e'
      omega
    · right
      refine ⟨p + i, by omega, by omega, by rw [e', hcE i (by omega)], ?_⟩
      obtain ⟨g, hg⟩ : ∃ g : ℕ → MW17.Pos, g = fun t => f (jj + t) := ⟨_, rfl⟩
      have hg' : ∀ t, g t = f (jj + t) := fun t => by rw [hg]
      have E := polygon_escape c (u - p + nb) hN hcyc hadj hinj h hlowc (i0 := 0) (by omega) hσ
        (by rw [hc0, hc1]; exact hdir) (by rw [hc0, hc1]; exact hhor) hray hi0 (by omega)
        g (n - jj) (by rw [hg', Nat.add_zero, e'])
        (fun t ht => by
          rw [hg', hg', show jj + (t + 1) = jj + t + 1 by omega]; exact hstep _ (by omega))
        (fun t ht1 ht2 i'' hi'' => by rw [hg']; exact hafter _ (by omega) (by omega) i'' hi'')
        (by rw [hg', show jj + (n - jj) = n by omega]; exact hhigh)
      rw [hcE (i - 1) (by omega), hcE i (by omega), hcE (i + 1) (by omega), hg',
        show p + (i - 1) = p + i - 1 by omega, show p + (i + 1) = p + i + 1 by omega] at E
      exact E
  · left
    rw [e', hcB i hi']
    exact hbV _ (by omega)

end MW17.StopGeo
