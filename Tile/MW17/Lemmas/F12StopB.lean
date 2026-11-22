/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.F12Stop
import Tile.MW17.Lemmas.F9PUFinite
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
Steps P1-P3 of the proof of MW17 Lemma 5.10 (pumping a Lemma 5.8 window pair): `pump_chain` shows
that the pumped path is a chain, `pump_stop` gives the stop of the pumping.  The file is complete:
no `sorry`, no `admit`, no `native_decide`, no new axiom.

This module deliberately imports the three compiled support theorems from
`Lemmas.F12Stop` and does not restate them.
-/

namespace MW17.PumpStop

open Tile Tile.ATAM MW17 MW17.Pump
open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- In dimension two, the step vector determines the direction. -/
private theorem direction_eq_of_step_eq {e f : Direction 2}
    (h : e.step = f.step) : e = f := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    rcases dir_cases f with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
      north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 ⊢ <;>
    omega

/-- A path tile has at most one output direction. -/
private theorem outputDir_unique {P : List (PTile Label)} {r : ℕ}
    {e f : Direction 2} (he : OutputDir P r e) (hf : OutputDir P r f) : e = f := by
  apply direction_eq_of_step_eq
  apply pos_ext
  · have he0 := congrFun he.2 0
    have hf0 := congrFun hf.2 0
    simp only [Position.translate_apply] at he0 hf0
    omega
  · have he1 := congrFun he.2 1
    have hf1 := congrFun hf.2 1
    simp only [Position.translate_apply] at he1 hf1
    omega

/-- The pumping is a chain. The seam at `j` uses the equal glue types. -/
theorem pump_chain {S : System 2 Label} {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (hP : IsPath S P) (hij : i < j) (hj : j + 1 < P.length)
    (hi : OutputDir P i s.dir) (hj' : OutputDir P j s.dir)
    (hg : SameGlueType P i j) :
    ∀ t, Interacts S (pumpW P i j t) (pumpW P i j (t + 1)) := by
  have hsame : ty P i s.dir = ty P j s.dir := by
    rcases hg with ⟨e, f, hei, hej, hglue⟩
    have he : e = s.dir := outputDir_unique hei hi
    have hf : f = s.dir := outputDir_unique hej hj'
    rw [he, hf] at hglue
    exact hglue

  have hseam :
      Interacts S (tl P j) (trT (delta P i j) (tl P (i + 1))) := by
    obtain ⟨e, hpos, hbond⟩ := hP.1 i (by omega)
    have hout : OutputDir P i e.opposite := by
      refine ⟨hi.1, ?_⟩
      change (tl P (i + 1)).1 =
        Position.translate e.opposite.step (tl P i).1
      funext k
      have hk := congrFun hpos k
      simp only [Position.translate_apply, Direction.step_opposite, Pi.neg_apply] at hk ⊢
      omega
    have heopp : e.opposite = s.dir := outputDir_unique hout hi
    refine ⟨e, ?_, ?_⟩
    · funext k
      have hk := congrFun hpos k
      simp only [Position.translate_apply] at hk ⊢
      simp only [trT, delta, ps, Pi.add_apply, Pi.sub_apply] at hk ⊢
      omega
    · simp only [trT]
      rw [bondStrength] at hbond ⊢
      change 0 < S.glue.interactionLaw.strength
        (ty P (i + 1) e) (ty P j e.opposite)
      change 0 < S.glue.interactionLaw.strength
        (ty P (i + 1) e) (ty P i e.opposite) at hbond
      rw [heopp] at hbond ⊢
      rw [← hsame]
      exact hbond

  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      by_cases htj : t < j
      · rw [pumpW_of_le P hij (by omega), pumpW_of_le P hij (by omega)]
        exact hP.1 t (by omega)
      · by_cases hteq : t = j
        · subst t
          have hnext :
              pumpW P i j (j + 1) = trT (delta P i j) (tl P (i + 1)) := by
            rw [show j + 1 = (i + 1) + (j - i) by omega,
              pumpW_period P hij (by omega), pumpW_of_le P hij (by omega)]
          rw [pumpW_of_le P hij le_rfl, hnext]
          exact hseam
        · have hjt : j < t := by omega
          let u := t - (j - i)
          have hiu : i < u := by
            dsimp [u]
            omega
          have hut : u < t := by
            dsimp [u]
            omega
          have hprev := ih u hut
          have htranslated := interacts_translate (delta P i j) hprev
          have hper0 := pumpW_period P hij (t := u) hiu
          have hper1 := pumpW_period P hij (t := u + 1) (by omega)
          rw [← hper0, ← hper1] at htranslated
          have hu0 : u + (j - i) = t := by
            dsimp [u]
            omega
          have hu1 : (u + 1) + (j - i) = t + 1 := by
            dsimp [u]
            omega
          rw [hu0, hu1] at htranslated
          exact htranslated

private theorem mem_pumpL_iff {P : List (PTile Label)} {i j n : ℕ}
    {a : PTile Label} :
    a ∈ pumpL P i j n ↔ ∃ t, t < n ∧ pumpW P i j t = a := by
  simp [pumpL]

private theorem pumpW_mem_pumpL {P : List (PTile Label)} {i j n t : ℕ}
    (ht : t < n) : pumpW P i j t ∈ pumpL P i j n :=
  (mem_pumpL_iff).2 ⟨t, ht, rfl⟩

/-- Up through `j+1`, the pumping has exactly the positions of `P`. -/
private theorem pump_base_pos {P : List (PTile Label)} {s : Side} {i j t : ℕ}
    (hij : i < j) (hi : OutputDir P i s.dir) (hj' : OutputDir P j s.dir)
    (ht : t < j + 2) :
    (pumpW P i j t).1 = ps P t := by
  by_cases hle : t ≤ j
  · rw [pumpW_of_le P hij hle]
    rfl
  · have ht' : t = j + 1 := by omega
    subst t
    exact pump_succ_pos hij hi hj'

/-- The first `j+2` pumped tiles grow, although the last tile type is translated
from `P_(i+1)` rather than copied from `P_(j+1)`. -/
private theorem pump_base_grows {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j : ℕ}
    (hG : GrowsFrom S S.seedState P) (hij : i < j)
    (hj : j + 1 < P.length) (hi : OutputDir P i s.dir)
    (hj' : OutputDir P j s.dir) (hg : SameGlueType P i j) :
    GrowsFrom S S.seedState (pumpL P i j (j + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro t ht
      rw [pumpL_length] at ht
      rw [tl_pumpL P (by omega), tl_pumpL P ht]
      exact pump_chain hG.1 hij hj hi hj' hg t
    · intro u v hu hv huv
      rw [pumpL_length] at hu hv
      rw [ps_pumpL P hu, ps_pumpL P hv] at huv
      have hpu := pump_base_pos hij hi hj' hu
      have hpv := pump_base_pos hij hi hj' hv
      rw [hpu, hpv] at huv
      exact hG.1.2 u v (by omega) (by omega) huv
  · intro hnil
    have hlen : j + 2 = 0 := by
      simpa [pumpL_length] using congrArg List.length hnil
    omega
  · intro a ha
    rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
    have htP : t < P.length := by omega
    have hmem : tl P t ∈ P := by
      have hx : P[t] ∈ P := List.getElem_mem htP
      simpa [tl, htP] using hx
    have hvac := hG.2.2.1 (tl P t) hmem
    have hpos := pump_base_pos hij hi hj' ht
    rw [hpos]
    simpa [ps] using hvac
  · rcases hG.2.2.2.1 with ⟨q, T, hq, hint⟩
    refine ⟨q, T, hq, ?_⟩
    rw [tl_pumpL P (by omega), pumpW_of_le P hij (by omega)]
    exact hint
  · intro a ha
    rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
    exact pump_inventory hij hj hG.2.2.2.2 t

/-- Iterating the period law. -/
private theorem pumpW_iter {P : List (PTile Label)} {i j t : ℕ}
    (hij : i < j) (hit : i < t) :
    ∀ k, pumpW P i j (t + k * (j - i)) =
      trT (scaleV k (delta P i j)) (pumpW P i j t) := by
  intro k
  induction k with
  | zero => simp [scaleV_zero, trT_zero]
  | succ k ih =>
      have hper := pumpW_period P hij
        (t := t + k * (j - i)) (by omega)
      calc
        pumpW P i j (t + (k + 1) * (j - i)) =
            pumpW P i j ((t + k * (j - i)) + (j - i)) := by
              simp [Nat.add_mul, Nat.add_assoc]
        _ = trT (delta P i j) (pumpW P i j (t + k * (j - i))) := hper
        _ = trT (delta P i j)
              (trT (scaleV k (delta P i j)) (pumpW P i j t)) := by rw [ih]
        _ = trT (scaleV k (delta P i j) + delta P i j)
              (pumpW P i j t) := by rw [trT_trT]
        _ = trT (scaleV (k + 1) (delta P i j))
              (pumpW P i j t) := by rw [scaleV_succ]

private theorem zone_x_bounds (m : ℕ+) (N : ℕ) {p : MW17.Pos}
    (hp : p ∈ simulationZone m N) :
    -(m : ℤ) ≤ p 0 ∧ p 0 ≤ ((N : ℤ) + 3) * (m : ℤ) - 1 := by
  have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
  have hN : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
  have hNm : 0 ≤ (N : ℤ) * (m : ℤ) := mul_nonneg hN hm.le
  have hN3m : 0 ≤ ((N : ℤ) + 3) * (m : ℤ) :=
    mul_nonneg (by omega) hm.le
  simp only [simulationZone, Set.mem_setOf_eq] at hp
  rcases hp with hp | hp | hp
  · constructor
    · nlinarith [hp.1]
    · nlinarith [hp.2.1]
  · constructor
    · exact hp.1
    · nlinarith [hp.2.1, hN3m]
  · constructor
    · nlinarith [hp.1, hNm, hm]
    · exact hp.2.1

/-- A zone point at or above row `2m` must be in the vertical strip `C`. -/
private theorem zone_high_C (m : ℕ+) (N : ℕ) {p : MW17.Pos}
    (hp : p ∈ simulationZone m N) (hh : 2 * (m : ℤ) ≤ p 1) :
    (N : ℤ) * (m : ℤ) ≤ p 0 ∧
      p 0 ≤ ((N : ℤ) + 3) * (m : ℤ) - 1 ∧ 0 ≤ p 1 := by
  have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
  simp only [simulationZone, Set.mem_setOf_eq] at hp
  rcases hp with hp | hp | hp
  · exfalso
    nlinarith [hp.2.2.2]
  · exfalso
    nlinarith [hp.2.2.2]
  · exact hp

/-- If the next prefix fails while the previous one grows, then the new tile
hits the seed or repeats a previous pumped position. -/
private theorem first_failure_contact {S : System 2 Label}
    {P : List (PTile Label)} {i j n : ℕ}
    (hn : 0 < n)
    (hchain : ∀ t, Interacts S (pumpW P i j t) (pumpW P i j (t + 1)))
    (hinv : ∀ t, (pumpW P i j t).2 ∈ S.tileSet)
    (hG : GrowsFrom S S.seedState (pumpL P i j n))
    (hfail : ¬ GrowsFrom S S.seedState (pumpL P i j (n + 1))) :
    S.seed (pumpW P i j n).1 ≠ none ∨
      ∃ u, u < n ∧ (pumpW P i j u).1 = (pumpW P i j n).1 := by
  classical
  by_cases hs : S.seed (pumpW P i j n).1 ≠ none
  · exact Or.inl hs
  · apply Or.inr
    by_contra hc
    have hsnone : S.seed (pumpW P i j n).1 = none := by
      by_contra hne
      exact hs hne
    have hno : ∀ u, u < n →
        (pumpW P i j u).1 ≠ (pumpW P i j n).1 := by
      intro u hu heq
      exact hc ⟨u, hu, heq⟩
    apply hfail
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro t ht
        rw [pumpL_length] at ht
        rw [tl_pumpL P (by omega), tl_pumpL P ht]
        exact hchain t
      · intro u v hu hv huv
        rw [pumpL_length] at hu hv
        rw [ps_pumpL P hu, ps_pumpL P hv] at huv
        by_cases hu0 : u < n
        · by_cases hv0 : v < n
          · apply hG.1.2 u v
            · simpa [pumpL_length] using hu0
            · simpa [pumpL_length] using hv0
            · rw [ps_pumpL P hu0, ps_pumpL P hv0]
              exact huv
          · have hvn : v = n := by omega
            subst v
            exact (hno u hu0 huv).elim
        · by_cases hv0 : v < n
          · have hun : u = n := by omega
            subst u
            exact (hno v hv0 huv.symm).elim
          · omega
    · intro hnil
      have hlen : n + 1 = 0 := by
        simpa [pumpL_length] using congrArg List.length hnil
      omega
    · intro a ha
      rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
      by_cases htn : t < n
      · exact hG.2.2.1 _ (pumpW_mem_pumpL htn)
      · have htn' : t = n := by omega
        subst t
        change S.seed (pumpW P i j n).1 = none
        exact hsnone
    · rcases hG.2.2.2.1 with ⟨q, T, hq, hint⟩
      refine ⟨q, T, hq, ?_⟩
      have h0n : tl (pumpL P i j n) 0 = pumpW P i j 0 :=
        tl_pumpL P hn
      have h0s : tl (pumpL P i j (n + 1)) 0 = pumpW P i j 0 :=
        tl_pumpL P (by omega)
      rw [h0s, ← h0n]
      exact hint
    · intro a ha
      rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
      exact hinv t

/-- A collision of the failing tile with a pumped tile after `j` translates
back one period and contradicts simplicity of the retained prefix. -/
private theorem collision_index_le_j {S : System 2 Label}
    {P : List (PTile Label)} {i j n u : ℕ}
    (hij : i < j)
    (hG : GrowsFrom S S.seedState (pumpL P i j n))
    (hu : u < n)
    (hpos : (pumpW P i j u).1 = (pumpW P i j n).1) :
    u ≤ j := by
  by_contra huj
  have hju : j < u := by omega
  let u' := u - (j - i)
  let n' := n - (j - i)
  have hiu' : i < u' := by
    dsimp [u']
    omega
  have hin' : i < n' := by
    dsimp [n']
    omega
  have huper := pumpW_period P hij (t := u') hiu'
  have hnper := pumpW_period P hij (t := n') hin'
  have huIndex : u' + (j - i) = u := by
    dsimp [u']
    omega
  have hnIndex : n' + (j - i) = n := by
    dsimp [n']
    omega
  rw [huIndex] at huper
  rw [hnIndex] at hnper
  have hprev : (pumpW P i j u').1 = (pumpW P i j n').1 := by
    funext k
    have huK := congrFun (congrArg (fun a : PTile Label => a.1) huper) k
    have hnK := congrFun (congrArg (fun a : PTile Label => a.1) hnper) k
    have hpK := congrFun hpos k
    simp only [trT, Pi.add_apply] at huK hnK
    omega
  have hu'n : u' < n := by
    dsimp [u']
    omega
  have hn'n : n' < n := by
    dsimp [n']
    omega
  have hidx := hG.1.2 u' n'
    (by simpa [pumpL_length] using hu'n)
    (by simpa [pumpL_length] using hn'n)
    (by
      rw [ps_pumpL P hu'n, ps_pumpL P hn'n]
      exact hprev)
  dsimp [u', n'] at hidx
  omega

/-- Steps P1-P3. -/
theorem pump_stop {S : System 2 Label} (m : ℕ+) (N : ℕ)
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hpair : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
      ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ n, j + 2 ≤ n ∧ GrowsFrom S S.seedState (pumpL P i j n) ∧
      ¬ GrowsFrom S S.seedState (pumpL P i j (n + 1)) ∧
      (∀ t, t < n → (pumpW P i j t).1 1 < hHeight m) ∧
      Interacts S (pumpW P i j (n - 1)) (pumpW P i j n) ∧
      (pumpW P i j n).2 ∈ S.tileSet ∧
      (S.seed (pumpW P i j n).1 ≠ none ∨
        ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1) ∧
      ∀ u v, u < n → v < n →
        (pumpW P i j u).1 = (pumpW P i j v).1 → u = v := by
  classical
  rcases hpair with ⟨hij, hjGlue, hleft, hsep, hvi, hvj, hg, hdy⟩
  have hj : j + 1 < P.length := hjGlue
  have hi : OutputDir P i s.dir := hvi.2
  have hj' : OutputDir P j s.dir := hvj.2
  have hG : GrowsFrom S S.seedState P := hP.1
  have hchain : ∀ t,
      Interacts S (pumpW P i j t) (pumpW P i j (t + 1)) :=
    pump_chain hG.1 hij hj hi hj' hg
  have hinv : ∀ t, (pumpW P i j t).2 ∈ S.tileSet :=
    fun t => pump_inventory hij hj hG.2.2.2.2 t
  have hbase : GrowsFrom S S.seedState (pumpL P i j (j + 2)) :=
    pump_base_grows hG hij hj hi hj' hg

  by_cases hPzone : ∀ a ∈ P, a.1 ∈ simulationZone m N
  · by_cases htail : ∀ k,
        GrowsFrom S S.seedState (pumpL P i j (j + 3 + k))
    · let t0 := i + 1 + (N + 2) * (j - i)
      have htwod : 2 * (j - i) ≤ (N + 2) * (j - i) := by
        rw [Nat.add_mul]
        omega
      have hlen : j + 3 ≤ t0 + 1 := by
        dsimp [t0]
        omega
      have hGQ : GrowsFrom S S.seedState (pumpL P i j (t0 + 1)) := by
        have hh := htail (t0 + 1 - (j + 3))
        have heq : j + 3 + (t0 + 1 - (j + 3)) = t0 + 1 := by omega
        rw [heq] at hh
        exact hh
      have hiter := pumpW_iter (P := P) hij (t := i + 1) (by omega) (N + 2)
      rw [pumpW_of_le P hij (t := i + 1) (by omega)] at hiter
      have hx0 := congrFun (congrArg (fun a : PTile Label => a.1) hiter) 0
      simp only [trT, scaleV, Pi.add_apply] at hx0
      have hx : (pumpW P i j t0).1 0 =
          ps P (i + 1) 0 + ((N + 2 : ℕ) : ℤ) * delta P i j 0 := by
        dsimp [t0]
        simpa [ps] using hx0
      have hiP : i + 1 < P.length := by omega
      have himem : tl P (i + 1) ∈ P := by
        have hh : P[i + 1] ∈ P := List.getElem_mem hiP
        simpa [tl, hiP] using hh
      have hz0 := zone_x_bounds m N (hPzone (tl P (i + 1)) himem)
      have hps : ps P (i + 1) 0 = (tl P (i + 1)).1 0 := rfl
      have hout : (pumpW P i j t0).1 ∉ simulationZone m N := by
        intro hz
        have hzt := zone_x_bounds m N hz
        have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
        have hN : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
        have hNm : 0 ≤ (N : ℤ) * (m : ℤ) := mul_nonneg hN hm.le
        have hKcast : ((N + 2 : ℕ) : ℤ) = (N : ℤ) + 2 := by omega
        have hKnonneg : 0 ≤ ((N + 2 : ℕ) : ℤ) := by positivity
        cases s with
        | plus =>
            simp only at hsep
            have hdx : 3 * (m : ℤ) ≤ delta P i j 0 := by
              simpa [delta] using hsep.2
            have hmul := mul_le_mul_of_nonneg_left hdx hKnonneg
            rw [hKcast] at hx hmul
            nlinarith [hz0.1, hzt.2, hmul, hNm]
        | minus =>
            simp only at hsep
            have hdx : delta P i j 0 ≤ -(3 * (m : ℤ)) := by
              have hh := hsep.2
              simp only [delta, Pi.sub_apply] at hh ⊢
              omega
            have hmul := mul_le_mul_of_nonneg_left hdx hKnonneg
            rw [hKcast] at hx hmul
            nlinarith [hz0.2, hzt.1, hmul, hNm]
      exact Or.inl ⟨pumpL P i j (t0 + 1), hGQ,
        pumpW P i j t0, pumpW_mem_pumpL (Nat.lt_succ_self t0), hout⟩
    · push_neg at htail
      let k : ℕ := Nat.find htail
      have hkfail :
          ¬ GrowsFrom S S.seedState (pumpL P i j (j + 3 + k)) := by
        dsimp [k]
        exact Nat.find_spec htail
      have hkgood : GrowsFrom S S.seedState (pumpL P i j (j + 2 + k)) := by
        by_cases hk0 : k = 0
        · simpa [hk0] using hbase
        · have hprevNot :
              ¬ (¬ GrowsFrom S S.seedState
                (pumpL P i j (j + 3 + (k - 1)))) := by
            apply Nat.find_min htail
            change k - 1 < k
            omega
          have hprev : GrowsFrom S S.seedState
              (pumpL P i j (j + 3 + (k - 1))) :=
            Classical.not_not.mp hprevNot
          have hkeq : j + 2 + k = j + 3 + (k - 1) := by omega
          rw [hkeq]
          exact hprev
      let n := j + 2 + k
      have hnGrow : GrowsFrom S S.seedState (pumpL P i j n) := by
        simpa [n] using hkgood
      have hnFail : ¬ GrowsFrom S S.seedState (pumpL P i j (n + 1)) := by
        have hneq : n + 1 = j + 3 + k := by dsimp [n]; omega
        rw [hneq]
        exact hkfail

      by_cases hlow : ∀ t, t < n →
          (pumpW P i j t).1 1 < hHeight m
      · have hchainFail :
            Interacts S (pumpW P i j (n - 1)) (pumpW P i j n) := by
          have hh := hchain (n - 1)
          have heq : (n - 1) + 1 = n := by
            dsimp [n]
            omega
          rw [heq] at hh
          exact hh
        have hcontact0 := first_failure_contact
          (S := S) (P := P) (i := i) (j := j) (n := n)
          (by dsimp [n]; omega) hchain hinv hnGrow hnFail
        have hcontact : S.seed (pumpW P i j n).1 ≠ none ∨
            ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1 := by
          rcases hcontact0 with hs | ⟨u, hu, hpos⟩
          · exact Or.inl hs
          · have huj := collision_index_le_j hij hnGrow hu hpos
            right
            refine ⟨u, huj, ?_⟩
            have hqu := pumpW_of_le P hij huj
            rw [hqu] at hpos
            simpa [ps] using hpos
        have hsimple : ∀ u v, u < n → v < n →
            (pumpW P i j u).1 = (pumpW P i j v).1 → u = v := by
          intro u v hu hv huv
          apply hnGrow.1.2 u v
          · simpa [pumpL_length] using hu
          · simpa [pumpL_length] using hv
          · rw [ps_pumpL P hu, ps_pumpL P hv]
            exact huv
        exact Or.inr ⟨n, by dsimp [n]; omega, hnGrow, hnFail, hlow,
          hchainFail, hinv n, hcontact, hsimple⟩
      · push_neg at hlow
        rcases hlow with ⟨t, htn, hth⟩
        have hjt : j < t := by
          by_contra hjt'
          have htj : t ≤ j := by omega
          have hq := pumpW_of_le P hij htj
          rw [hq] at hth
          change hHeight m ≤ ps P t 1 at hth
          have htP : t < P.length := by omega
          have hle := MW17.F9.height_le S m hbelow hP t htP
          have heq : ps P t 1 = hHeight m := by omega
          have hlast := (hP.2 t htP).1 heq
          omega
        let r := t - (j - i)
        have hir : i < r := by
          dsimp [r]
          omega
        have hrn : r < n := by
          dsimp [r]
          omega
        have hper := pumpW_period P hij (t := r) hir
        have hrIndex : r + (j - i) = t := by
          dsimp [r]
          omega
        rw [hrIndex] at hper
        have hy := congrFun (congrArg (fun a : PTile Label => a.1) hper) 1
        have hx := congrFun (congrArg (fun a : PTile Label => a.1) hper) 0
        simp only [trT, Pi.add_apply] at hy hx
        have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
        have hth10 : 10 * (m : ℤ) ≤ (pumpW P i j t).1 1 := by
          simpa [hHeight] using hth
        have hdyU : delta P i j 1 ≤ 3 * (m : ℤ) := by
          have hh := (abs_le.mp hdy).2
          simpa [delta] using hh
        have htHigh : 2 * (m : ℤ) ≤ (pumpW P i j t).1 1 := by
          nlinarith
        have hrHigh : 2 * (m : ℤ) ≤ (pumpW P i j r).1 1 := by
          nlinarith [hy, hdyU]
        by_cases hzt : (pumpW P i j t).1 ∈ simulationZone m N
        · by_cases hzr : (pumpW P i j r).1 ∈ simulationZone m N
          · have hCt := zone_high_C m N hzt htHigh
            have hCr := zone_high_C m N hzr hrHigh
            exfalso
            cases s with
            | plus =>
                simp only at hsep
                have hdx : 3 * (m : ℤ) ≤ delta P i j 0 := by
                  simpa [delta] using hsep.2
                nlinarith [hCr.1, hCt.2.1, hx, hdx]
            | minus =>
                simp only at hsep
                have hdx : delta P i j 0 ≤ -(3 * (m : ℤ)) := by
                  have hh := hsep.2
                  simp only [delta, Pi.sub_apply] at hh ⊢
                  omega
                nlinarith [hCt.1, hCr.2.1, hx, hdx]
          · exact Or.inl ⟨pumpL P i j n, hnGrow,
              pumpW P i j r, pumpW_mem_pumpL hrn, hzr⟩
        · exact Or.inl ⟨pumpL P i j n, hnGrow,
            pumpW P i j t, pumpW_mem_pumpL htn, hzt⟩
  · push_neg at hPzone
    rcases hPzone with ⟨a, ha, hout⟩
    exact Or.inl ⟨P, hG, a, ha, hout⟩

end MW17.PumpStop
