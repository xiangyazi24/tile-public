/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.BigOperators.Fin

/-!
# Primitive recursive least-length search over finite sequences

A finite-seed compiler must select, among all placement histories of bounded
length over a finite alphabet, one of *least length* that passes a decidable
check.  This module provides that search generically.

* `firstBelow P m`: the least `k < m` with `P k`, by primitive recursion, with
  its exact specification.
* `anyBelow P m`: bounded existential.
* `seqAt A idx j`: the `j`-th base-`A` digit of `idx`; every sequence
  `Fin len → Fin A` is `seqAt A idx` for `idx = finFunctionFinEquiv f < A ^ len`
  (exhaustive enumeration, `seqAt_finFunctionFinEquiv`).
* `leastLength A Lmax valid`: the least `len ≤ Lmax` admitting an index
  `idx < A ^ len` with `valid len idx`, together with the least such index;
  `leastLength_spec` states soundness, existence and minimality of the length.
-/

namespace Tile
namespace Simulation
namespace BoundedLengthSearch

/-- The least `k < m` with `P k`, by primitive recursion on `m`. -/
def firstBelow (P : ℕ → Bool) (m : ℕ) : Option ℕ :=
  Nat.rec (motive := fun _ => Option ℕ) none
    (fun k acc => Option.casesOn (motive := fun _ => Option ℕ) acc
      (bif P k then some k else none) some) m

theorem firstBelow_spec (P : ℕ → Bool) (m : ℕ) :
    (firstBelow P m = none ↔ ∀ j < m, P j = false) ∧
      ∀ k, firstBelow P m = some k ↔
        k < m ∧ P k = true ∧ ∀ j < k, P j = false := by
  induction m with
  | zero =>
      have h0 : firstBelow P 0 = none := rfl
      rw [h0]
      exact ⟨⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => rfl⟩,
        fun k => ⟨fun h => absurd h (by simp), fun h => absurd h.1 (Nat.not_lt_zero k)⟩⟩
  | succ m ih =>
      obtain ⟨ihn, ihs⟩ := ih
      rcases hcase : firstBelow P m with _ | j
      · have hall := ihn.1 hcase
        have hstep : firstBelow P (m + 1) = bif P m then some m else none := by
          show Option.casesOn (motive := fun _ => Option ℕ) (firstBelow P m) _ some = _
          rw [hcase]
        rw [hstep]
        cases hp : P m
        · refine ⟨⟨fun _ j hj => ?_, fun _ => rfl⟩,
            fun k => ⟨fun h => absurd h (by simp), ?_⟩⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact hall j hj
            · exact hp
          · rintro ⟨hk, hpk, _⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
            · rw [hall k hk] at hpk; exact absurd hpk (by simp)
            · rw [hp] at hpk; exact absurd hpk (by simp)
        · refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun k => ⟨?_, ?_⟩⟩
          · have := h m (Nat.lt_succ_self m)
            rw [hp] at this; exact absurd this (by simp)
          · intro h
            have hk : m = k := Option.some.inj h
            subst hk
            exact ⟨Nat.lt_succ_self _, hp, hall⟩
          · rintro ⟨hk, hpk, _⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
            · rw [hall k hk] at hpk; exact absurd hpk (by simp)
            · rfl
      · obtain ⟨hjm, hpj, hbj⟩ := (ihs j).1 hcase
        have hstep : firstBelow P (m + 1) = some j := by
          show Option.casesOn (motive := fun _ => Option ℕ) (firstBelow P m) _ some = _
          rw [hcase]
        rw [hstep]
        refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun k => ⟨?_, ?_⟩⟩
        · have := h j (by omega)
          rw [hpj] at this; exact absurd this (by simp)
        · intro h
          have hk : j = k := Option.some.inj h
          subst hk
          exact ⟨by omega, hpj, hbj⟩
        · rintro ⟨hk, hpk, hbk⟩
          rcases lt_trichotomy j k with h | h | h
          · rw [hbk j h] at hpj; exact absurd hpj (by simp)
          · rw [h]
          · rw [hbj k h] at hpk; exact absurd hpk (by simp)

/-- A witness below `m` makes the search succeed. -/
theorem firstBelow_isSome {P : ℕ → Bool} {m k : ℕ} (hk : k < m) (hP : P k = true) :
    ∃ j, firstBelow P m = some j ∧ j ≤ k := by
  cases h : firstBelow P m with
  | none =>
      have := ((firstBelow_spec P m).1.1 h) k hk
      rw [hP] at this; exact absurd this (by simp)
  | some j =>
      obtain ⟨_, hj, hbelow⟩ := ((firstBelow_spec P m).2 j).1 h
      refine ⟨j, rfl, ?_⟩
      by_contra hlt
      have := hbelow k (by omega)
      rw [hP] at this; exact absurd this (by simp)

/-- Bounded existential. -/
def anyBelow (P : ℕ → Bool) (m : ℕ) : Bool := (firstBelow P m).isSome

theorem anyBelow_iff (P : ℕ → Bool) (m : ℕ) :
    anyBelow P m = true ↔ ∃ k < m, P k = true := by
  unfold anyBelow
  constructor
  · intro h
    cases hf : firstBelow P m with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some k =>
        obtain ⟨hk, hp, _⟩ := ((firstBelow_spec P m).2 k).1 hf
        exact ⟨k, hk, hp⟩
  · rintro ⟨k, hk, hp⟩
    obtain ⟨j, hj, _⟩ := firstBelow_isSome hk hp
    rw [hj]; rfl

/-- The `j`-th base-`A` digit of `idx`. -/
def seqAt (A idx j : ℕ) : ℕ := idx / A ^ j % A

/-- Exhaustive enumeration: every sequence of length `len` over `Fin A` is read
off its own index below `A ^ len`. -/
theorem seqAt_finFunctionFinEquiv {A len : ℕ} (f : Fin len → Fin A) (j : Fin len) :
    seqAt A (finFunctionFinEquiv f) j = f j := by
  unfold seqAt
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) j
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The least admissible length with its least admissible index. -/
def leastLength (A Lmax : ℕ) (valid : ℕ → ℕ → Bool) : Option (ℕ × ℕ) :=
  Option.casesOn (motive := fun _ => Option (ℕ × ℕ))
    (firstBelow (fun len => anyBelow (valid len) (A ^ len)) (Lmax + 1)) none
    fun len => (firstBelow (valid len) (A ^ len)).map fun idx => (len, idx)

/-- **Specification of the least-length search.**  If some admissible pair
exists with length at most `Lmax`, the search returns an admissible pair whose
length is at most the length of every admissible pair. -/
theorem leastLength_spec (A Lmax : ℕ) (valid : ℕ → ℕ → Bool)
    {len₀ idx₀ : ℕ} (hlen₀ : len₀ ≤ Lmax) (hidx₀ : idx₀ < A ^ len₀)
    (hvalid₀ : valid len₀ idx₀ = true) :
    ∃ len idx, leastLength A Lmax valid = some (len, idx) ∧
      idx < A ^ len ∧ valid len idx = true ∧
      ∀ len' idx', len' ≤ Lmax → idx' < A ^ len' → valid len' idx' = true →
        len ≤ len' := by
  have hany : (fun len => anyBelow (valid len) (A ^ len)) len₀ = true :=
    (anyBelow_iff _ _).2 ⟨idx₀, hidx₀, hvalid₀⟩
  obtain ⟨len, hlen, _⟩ := firstBelow_isSome
    (P := fun len => anyBelow (valid len) (A ^ len)) (by omega : len₀ < Lmax + 1) hany
  obtain ⟨_, hlenAny, hbelow⟩ := ((firstBelow_spec _ _).2 len).1 hlen
  obtain ⟨idx, hidx, hvalid⟩ := (anyBelow_iff _ _).1 hlenAny
  obtain ⟨idx', hidx', _⟩ := firstBelow_isSome hidx hvalid
  obtain ⟨hlt', hvalid', _⟩ := ((firstBelow_spec _ _).2 idx').1 hidx'
  refine ⟨len, idx', ?_, hlt', hvalid', ?_⟩
  · unfold leastLength
    rw [hlen]
    show Option.map _ (firstBelow (valid len) (A ^ len)) = _
    rw [hidx']
    rfl
  · intro len' idx' hle hlt hv
    by_contra hcon
    have := hbelow len' (by omega)
    rw [(anyBelow_iff _ _).2 ⟨idx', hlt, hv⟩] at this
    exact absurd this (by simp)

/-! ## Primitive recursion -/

theorem firstBelow_primrec {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    {m : α → ℕ} (hP : Primrec₂ P) (hm : Primrec m) :
    Primrec (fun a => firstBelow (P a) (m a)) := by
  unfold firstBelow
  refine Primrec.nat_rec' (h := fun a p => Option.casesOn (motive := fun _ => Option ℕ) p.2
    (bif P a p.1 then some p.1 else none) some) hm (Primrec.const none) ?_
  exact (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd)
    (Primrec.cond (hP.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const none))
    (Primrec.option_some.comp Primrec.snd).to₂).to₂

theorem anyBelow_primrec {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    {m : α → ℕ} (hP : Primrec₂ P) (hm : Primrec m) :
    Primrec (fun a => anyBelow (P a) (m a)) :=
  Primrec.option_isSome.comp (firstBelow_primrec hP hm)

theorem nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem seqAt_primrec : Primrec (fun q : ℕ × ℕ × ℕ => seqAt q.1 q.2.1 q.2.2) := by
  unfold seqAt
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (nat_pow_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    Primrec.fst

theorem leastLength_primrec {α : Type*} [Primcodable α] {A Lmax : α → ℕ}
    {valid : α → ℕ → ℕ → Bool} (hA : Primrec A) (hL : Primrec Lmax)
    (hvalid : Primrec (fun x : α × ℕ × ℕ => valid x.1 x.2.1 x.2.2)) :
    Primrec (fun a => leastLength (A a) (Lmax a) (valid a)) := by
  have hpow : Primrec₂ (fun (a : α) (len : ℕ) => A a ^ len) :=
    (nat_pow_primrec.comp (hA.comp Primrec.fst) Primrec.snd).to₂
  have hinner : Primrec₂ (fun (y : α × ℕ) (idx : ℕ) => valid y.1 y.2 idx) :=
    (hvalid.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  have hany : Primrec₂ (fun (a : α) (len : ℕ) => anyBelow (valid a len) (A a ^ len)) :=
    (anyBelow_primrec hinner (hpow.comp Primrec.fst Primrec.snd)).to₂
  have hfirst : Primrec (fun a => firstBelow (fun len => anyBelow (valid a len) (A a ^ len))
      (Lmax a + 1)) :=
    firstBelow_primrec hany (Primrec.succ.comp hL)
  have hbranch : Primrec₂ (fun (a : α) (len : ℕ) =>
      (firstBelow (valid a len) (A a ^ len)).map fun idx => (len, idx)) := by
    have hfb : Primrec (fun y : α × ℕ => firstBelow (valid y.1 y.2) (A y.1 ^ y.2)) :=
      firstBelow_primrec hinner (hpow.comp Primrec.fst Primrec.snd)
    exact (Primrec.option_map hfb
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  unfold leastLength
  exact Primrec.option_casesOn hfirst (Primrec.const none) hbranch

#print axioms firstBelow_spec
#print axioms anyBelow_iff
#print axioms seqAt_finFunctionFinEquiv
#print axioms leastLength_spec
#print axioms leastLength_primrec

end BoundedLengthSearch
end Simulation
end Tile
