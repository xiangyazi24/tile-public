/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F12: composition of turns and a latest member

Turns of a path (`TurnAt`), their composition (`compose`, S18 of the proof of MW17 Lemma 5.10),
transitivity and irreflexivity of `turnsFrom`, existence of a latest member (`exists_latest`), the
index bound `turn_index_ge` and translation invariance (`turnAt_translate`).  No hypothesis beyond
the stated ones; the file is complete: no `sorry`, no `admit`, no `native_decide`, no new axiom.
-/

namespace MW17.Turns

open Tile Tile.ATAM MW17

variable {Label : Type*} [DecidableEq Label]

/-- Turn of side s. -/
def TurnAt (S : System 2 Label) (s : Side)
    (W : List (PTile Label)) (i : ℕ) (x : PTile Label) : Prop :=
  match s with
  | .plus => RightTurnAt S W i x
  | .minus => LeftTurnAt S W i x

private theorem take_eq_of_take_eq
    {P Q : List (PTile Label)} {n m : ℕ}
    (h : P.take n = Q.take n) (hm : m ≤ n) :
    P.take m = Q.take m := by
  have h' := congrArg (fun L : List (PTile Label) => L.take m) h
  simpa [List.take_take, Nat.min_eq_left hm] using h'

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg
    (fun L : List (PTile Label) => L.getD k default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hk] using h'

private theorem ps_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    ps P k = ps Q k := by
  exact congrArg Prod.fst (tl_eq_of_take_eq h hk)

private theorem turnAt_length
    {S : System 2 Label} {s : Side}
    {W : List (PTile Label)} {i : ℕ} {x : PTile Label}
    (h : TurnAt S s W i x) : i + 1 < W.length := by
  cases s with
  | plus => exact h.2.1
  | minus => exact h.2.1

/-- Transfer a turn along an identical prefix, including its proposed
successor's position. The tile type of the proposed successor does not
matter to the ordering, while the appended actual tile must remain the
same and its path condition comes from the original turn. -/
private theorem turnAt_transfer
    {S : System 2 Label} {s : Side}
    {V W : List (PTile Label)} {i : ℕ} {x : PTile Label}
    (hpre : V.take (i + 1) = W.take (i + 1))
    (hprev : ps V (i - 1) = ps W (i - 1))
    (hcur : ps V i = ps W i)
    (hnext : ps V (i + 1) = ps W (i + 1))
    (hlen : i + 1 < V.length)
    (ht : TurnAt S s W i x) :
    TurnAt S s V i x := by
  cases s with
  | plus =>
      change RightTurnAt S W i x at ht
      change RightTurnAt S V i x
      rcases ht with ⟨hi, _, hpath, hpos, hstrict⟩
      refine ⟨hi, hlen, ?_, ?_, ?_⟩
      · simpa only [hpre] using hpath
      · simpa only [hprev, hcur, hnext] using hpos
      · simpa only [hprev, hcur, hnext] using hstrict
  | minus =>
      change LeftTurnAt S W i x at ht
      change LeftTurnAt S V i x
      rcases ht with ⟨hi, _, hpath, hpos, hstrict⟩
      refine ⟨hi, hlen, ?_, ?_, ?_⟩
      · simpa only [hpre] using hpath
      · simpa only [hprev, hcur, hnext] using hpos
      · simpa only [hprev, hcur, hnext] using hstrict

/-- Composition at a common departure index. The strict inequalities in
the tau ordering compose, with the path condition supplied by the second
turn and the reference prefix supplied by the first agreement. -/
private theorem turnAt_comp_same
    {S : System 2 Label} {s : Side}
    {W1 W2 W3 : List (PTile Label)} {i : ℕ}
    (hpre : W2.take (i + 1) = W1.take (i + 1))
    (h12 : TurnAt S s W1 i (tl W2 (i + 1)))
    (h23 : TurnAt S s W2 i (tl W3 (i + 1))) :
    TurnAt S s W1 i (tl W3 (i + 1)) := by
  have hprev : ps W2 (i - 1) = ps W1 (i - 1) :=
    ps_eq_of_take_eq hpre (by omega)
  have hcur : ps W2 i = ps W1 i :=
    ps_eq_of_take_eq hpre (by omega)
  cases s with
  | plus =>
      change RightTurnAt S W1 i (tl W2 (i + 1)) at h12
      change RightTurnAt S W2 i (tl W3 (i + 1)) at h23
      change RightTurnAt S W1 i (tl W3 (i + 1))
      rcases h12 with ⟨hi, hlen, _, hpos12, hstrict12⟩
      rcases h23 with ⟨_, _, hpath23, _, hstrict23⟩
      rw [hprev, hcur] at hstrict23
      refine ⟨hi, hlen, ?_, hpos12, ?_⟩
      · simpa only [hpre] using hpath23
      · exact lt_trans hstrict12 hstrict23
  | minus =>
      change LeftTurnAt S W1 i (tl W2 (i + 1)) at h12
      change LeftTurnAt S W2 i (tl W3 (i + 1)) at h23
      change LeftTurnAt S W1 i (tl W3 (i + 1))
      rcases h12 with ⟨hi, hlen, _, _, hstrict12⟩
      rcases h23 with ⟨_, _, hpath23, hpos23, hstrict23⟩
      rw [hprev, hcur] at hpos23 hstrict23
      refine ⟨hi, hlen, ?_, hpos23, ?_⟩
      · simpa only [hpre] using hpath23
      · exact lt_trans hstrict23 hstrict12

/-- S18: the composition lemma. -/
theorem compose {S : System 2 Label} {s : Side}
    {W1 W2 W3 : List (PTile Label)} {a b : ℕ}
    (hb : b + 1 < W2.length)
    (h12 : W2.take (b + 1) = W1.take (b + 1))
    (t12 : TurnAt S s W1 b (tl W2 (b + 1)))
    (ha : a + 1 < W3.length)
    (h23 : W3.take (a + 1) = W2.take (a + 1))
    (t23 : TurnAt S s W2 a (tl W3 (a + 1))) :
    min a b + 1 < W1.length ∧ min a b + 1 < W3.length ∧
      W3.take (min a b + 1) = W1.take (min a b + 1) ∧
      TurnAt S s W1 (min a b) (tl W3 (min a b + 1)) := by
  rcases lt_trichotomy a b with hab | hab | hba
  · -- a < b: W2 and W1 agree even at the proposed successor a+1.
    have hmin : min a b = a :=
      Nat.min_eq_left (by omega)
    rw [hmin]
    have hlen1 : a + 1 < W1.length := by
      have hlenb := turnAt_length t12
      omega
    have hpre : W1.take (a + 1) = W2.take (a + 1) :=
      (take_eq_of_take_eq h12 (by omega)).symm
    have hpre2 : W1.take (a + 2) = W2.take (a + 2) :=
      (take_eq_of_take_eq h12 (by omega)).symm
    have hprev : ps W1 (a - 1) = ps W2 (a - 1) :=
      ps_eq_of_take_eq hpre2 (by omega)
    have hcur : ps W1 a = ps W2 a :=
      ps_eq_of_take_eq hpre2 (by omega)
    have hnext : ps W1 (a + 1) = ps W2 (a + 1) :=
      ps_eq_of_take_eq hpre2 (by omega)
    refine ⟨hlen1, ha, ?_, ?_⟩
    · exact h23.trans hpre.symm
    · exact turnAt_transfer hpre hprev hcur hnext hlen1 t23
  · -- a = b: compose the two strict inequalities in the same tau.
    subst a
    have hlen1 : b + 1 < W1.length :=
      turnAt_length t12
    have hpre : W3.take (b + 1) = W1.take (b + 1) :=
      h23.trans h12
    have hturn : TurnAt S s W1 b (tl W3 (b + 1)) :=
      turnAt_comp_same h12 t12 t23
    simpa using
      (show b + 1 < W1.length ∧ b + 1 < W3.length ∧
          W3.take (b + 1) = W1.take (b + 1) ∧
          TurnAt S s W1 b (tl W3 (b + 1))
        from ⟨hlen1, ha, hpre, hturn⟩)
  · -- b < a: W3 already contains W2's first departing successor.
    have hmin : min a b = b :=
      Nat.min_eq_right (by omega)
    rw [hmin]
    have hlen1 : b + 1 < W1.length :=
      turnAt_length t12
    have hlen3 : b + 1 < W3.length := by omega
    have hpre : W3.take (b + 1) = W2.take (b + 1) :=
      take_eq_of_take_eq h23 (by omega)
    have hpre2 : W3.take (b + 2) = W2.take (b + 2) :=
      take_eq_of_take_eq h23 (by omega)
    have hsucc : tl W3 (b + 1) = tl W2 (b + 1) :=
      tl_eq_of_take_eq hpre2 (by omega)
    refine ⟨hlen1, hlen3, hpre.trans h12, ?_⟩
    simpa only [hsucc] using t12

/-- TurnsFrom is transitive. -/
theorem turnsFrom_trans {S : System 2 Label} {s : Side}
    {A B C : List (PTile Label)}
    (h1 : TurnsFrom S s B A)
    (h2 : TurnsFrom S s C B) :
    TurnsFrom S s C A := by
  rcases h1 with ⟨b, hb, h12, t12⟩
  rcases h2 with ⟨a, ha, h23, t23⟩
  have ht12 : TurnAt S s A b (tl B (b + 1)) := by
    cases s <;> simpa [TurnAt] using t12
  have ht23 : TurnAt S s B a (tl C (a + 1)) := by
    cases s <;> simpa [TurnAt] using t23
  obtain ⟨_, hc, hp, ht⟩ :=
    compose (S := S) (s := s) (W1 := A) (W2 := B) (W3 := C)
      (a := a) (b := b) hb h12 ht12 ha h23 ht23
  refine ⟨min a b, hc, hp, ?_⟩
  cases s <;> simpa [TurnAt] using ht

theorem turnsFrom_irrefl {S : System 2 Label} {s : Side}
    (A : List (PTile Label)) :
    ¬ TurnsFrom S s A A := by
  intro h
  rcases h with ⟨i, _, _, ht⟩
  cases s with
  | plus =>
      change RightTurnAt S A i (tl A (i + 1)) at ht
      rcases ht with ⟨_, _, _, _, hstrict⟩
      simpa [ps] using hstrict
  | minus =>
      change LeftTurnAt S A i (tl A (i + 1)) at ht
      rcases ht with ⟨_, _, _, _, hstrict⟩
      simpa [ps] using hstrict

/-- A finite nonempty family has a member from which no other member turns. -/
theorem exists_latest {S : System 2 Label} {s : Side}
    {F : Set (List (PTile Label))}
    (hfin : F.Finite) (hne : F.Nonempty) :
    ∃ A ∈ F, ∀ H ∈ F, ¬ TurnsFrom S s H A := by
  classical
  -- The induction is a finite strict-order maximality argument. It avoids
  -- choosing a new comparison order on tile types.
  have aux :
      ∀ t : Finset (List (PTile Label)),
        t.Nonempty → ∃ A ∈ t, ∀ H ∈ t, ¬ TurnsFrom S s H A := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro ht
        rcases ht with ⟨x, hx⟩
        simp at hx
    | @insert x t hx ih =>
        intro _
        by_cases ht : t.Nonempty
        · obtain ⟨y, hy, hymax⟩ := ih ht
          by_cases hxy : TurnsFrom S s x y
          · refine ⟨x, Finset.mem_insert_self x t, ?_⟩
            intro z hz hzx
            rcases Finset.mem_insert.mp hz with hzeq | hz
            · rw [hzeq] at hzx
              exact turnsFrom_irrefl (S := S) (s := s) x hzx
            · exact hymax z hz (turnsFrom_trans hxy hzx)
          · refine ⟨y, Finset.mem_insert_of_mem hy, ?_⟩
            intro z hz hzy
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hxy hzy
            · exact hymax z hz hzy
        · refine ⟨x, Finset.mem_insert_self x t, ?_⟩
          intro z hz hzx
          rcases Finset.mem_insert.mp hz with hzeq | hz
          · rw [hzeq] at hzx
            exact turnsFrom_irrefl (S := S) (s := s) x hzx
          · exact (ht ⟨z, hz⟩).elim
  have hne' : hfin.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨x, hx, hmax⟩ := aux hfin.toFinset hne'
  refine ⟨x, hfin.mem_toFinset.mp hx, ?_⟩
  intro y hy
  exact hmax y (hfin.mem_toFinset.mpr hy)

/-- Where a turn can occur for a word that agrees with the reference through b:
not before b. -/
theorem turn_index_ge {S : System 2 Label} {s : Side}
    {E Q : List (PTile Label)} {b i : ℕ}
    (hagree : Q.take (b + 1) = E.take (b + 1))
    (hb : b < Q.length) (hbE : b < E.length)
    (hi : i + 1 < Q.length)
    (hti : TurnAt S s E i (tl Q (i + 1))) :
    b ≤ i := by
  by_contra hbi
  have hs : tl Q (i + 1) = tl E (i + 1) :=
    tl_eq_of_take_eq hagree (by omega)
  cases s with
  | plus =>
      change RightTurnAt S E i (tl Q (i + 1)) at hti
      rcases hti with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict
  | minus =>
      change LeftTurnAt S E i (tl Q (i + 1)) at hti
      rcases hti with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict

/-- Turn predicates are translation invariant. -/
theorem turnAt_translate {S : System 2 Label} {s : Side}
    {W W' : List (PTile Label)} {i : ℕ}
    {x x' : PTile Label} (v : MW17.Pos)
    (hlen : W'.length = W.length)
    (hW : ∀ u, u ≤ i + 1 → ps W' u = ps W u + v)
    (hx : x'.1 = x.1 + v)
    (hpath : IsPath S (W'.take (i + 1) ++ [x']))
    (h : TurnAt S s W i x) :
    TurnAt S s W' i x' := by
  have hlenW : i + 1 < W.length :=
    turnAt_length h
  have hlenW' : i + 1 < W'.length := by omega
  have hprev :
      ps W' (i - 1) - ps W' i =
        ps W (i - 1) - ps W i := by
    rw [hW (i - 1) (by omega), hW i (by omega)]
    abel
  have hnext :
      ps W' (i + 1) - ps W' i =
        ps W (i + 1) - ps W i := by
    rw [hW (i + 1) (by omega), hW i (by omega)]
    abel
  have hactual :
      x'.1 - ps W' i = x.1 - ps W i := by
    rw [hx, hW i (by omega)]
    abel
  cases s with
  | plus =>
      change RightTurnAt S W i x at h
      change RightTurnAt S W' i x'
      rcases h with ⟨hi, _, _, hpos, hstrict⟩
      refine ⟨hi, hlenW', hpath, ?_, ?_⟩
      · simpa only [hprev, hnext] using hpos
      · simpa only [hprev, hnext, hactual] using hstrict
  | minus =>
      change LeftTurnAt S W i x at h
      change LeftTurnAt S W' i x'
      rcases h with ⟨hi, _, _, hpos, hstrict⟩
      refine ⟨hi, hlenW', hpath, ?_, ?_⟩
      · simpa only [hprev, hactual] using hpos
      · simpa only [hprev, hnext, hactual] using hstrict

end MW17.Turns
