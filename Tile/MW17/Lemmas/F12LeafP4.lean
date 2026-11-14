/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.F12Stop
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17.LeafP4

open Tile Tile.ATAM MW17 MW17.Pump MW17.PumpStop
open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- Everything the earlier steps give at P4. `n` is the stopping index. -/
structure P4Data (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side)
    (i j n : ℕ) : Prop where
  hP : HSuccessful S m P
  hvis : VisibleOnEllIn S m P s
  pair : Lemma58Pair S m P s i j
  hn : j + 2 ≤ n
  grows : GrowsFrom S S.seedState (pumpL P i j n)
  low : ∀ t, t < n → (pumpW P i j t).1 1 < hHeight m
  chain : ∀ t, Interacts S (pumpW P i j t) (pumpW P i j (t + 1))
  inv : (pumpW P i j n).2 ∈ S.tileSet
  stop : S.seed (pumpW P i j n).1 ≠ none ∨
    ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1
  simple : ∀ u v, u < n → v < n →
    (pumpW P i j u).1 = (pumpW P i j v).1 → u = v
  visI : Visible (pumpL P i j n) i
  visJ : Visible (pumpL P i j n) j
  same : SameVisibleGlueOnEll S m (pumpL P i j n) P

/-- The branch of the leaf. -/
def branchD (P : List (PTile Label)) (i j n : ℕ) : List (PTile Label) :=
  (pumpL P i j (n + 1)).drop (j + 1)

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg
    (fun L : List (PTile Label) => L.getD k default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hk] using h'

private theorem tl_drop (L : List (PTile Label)) (r k : ℕ) :
    tl (L.drop r) k = tl L (r + k) := by
  simp [tl, List.getD, List.getElem?_drop]

private theorem exists_index_tl_of_mem {L : List (PTile Label)} {a : PTile Label}
    (ha : a ∈ L) : ∃ t, t < L.length ∧ tl L t = a := by
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨t, ht, hta⟩
  refine ⟨t, ht, ?_⟩
  simpa [tl, ht] using hta

private theorem pumpL_succ (P : List (PTile Label)) (i j n : ℕ) :
    pumpL P i j (n + 1) = pumpL P i j n ++ [pumpW P i j n] := by
  simp [pumpL, List.range_succ]

private theorem pumpL_take (P : List (PTile Label)) (i j : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    (pumpL P i j b).take a = pumpL P i j a := by
  simp only [pumpL, ← List.map_take, List.take_range, Nat.min_eq_left hab]

private theorem pumpL_small_eq_take (P : List (PTile Label)) {i j : ℕ}
    (hij : i < j) (hjP : j + 1 < P.length) :
    pumpL P i j (j + 1) = P.take (j + 1) := by
  apply List.ext_getElem
  · simp [pumpL_length, Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
  · intro k hk₁ hk₂
    have hk : k ≤ j := by
      simpa [pumpL_length] using hk₁
    have hkP : k < P.length := by omega
    have hl : (pumpL P i j (j + 1))[k] = pumpW P i j k := by
      simp [pumpL]
    have hr : (P.take (j + 1))[k] = tl P k := by
      simp [tl, hk, hkP]
    rw [hl, hr]
    exact pumpW_of_le P hij hk

private theorem pumpL_prefix (P : List (PTile Label)) {i j N : ℕ}
    (hij : i < j) (hjP : j + 1 < P.length) (hN : j + 1 ≤ N) :
    (pumpL P i j N).take (j + 1) = P.take (j + 1) := by
  rw [pumpL_take P i j hN, pumpL_small_eq_take P hij hjP]

private theorem mid2_pumpL_eq {P : List (PTile Label)} {i j N t : ℕ}
    (ht : t + 1 < N) :
    mid2 (pumpL P i j N) t =
      (pumpW P i j t).1 + (pumpW P i j (t + 1)).1 := by
  rw [mid2,
    ps_pumpL P (i := i) (j := j) (n := N) (t := t) (by omega),
    ps_pumpL P (i := i) (j := j) (n := N) (t := t + 1) ht]

private theorem tl_branchD {P : List (PTile Label)} {i j n a : ℕ}
    (ha : j + 1 + a < n + 1) :
    tl (branchD P i j n) a = pumpW P i j (j + 1 + a) := by
  rw [branchD, tl_drop]
  exact tl_pumpL P (i := i) (j := j) (n := n + 1)
    (t := j + 1 + a) ha

private theorem branchD_length (P : List (PTile Label)) (i j n : ℕ) :
    (branchD P i j n).length = n - j := by
  simp [branchD, pumpL_length]

private theorem branchD_dropLast {P : List (PTile Label)} {i j n : ℕ}
    (hjn : j + 1 ≤ n) :
    (branchD P i j n).dropLast = (pumpL P i j n).drop (j + 1) := by
  rw [branchD, pumpL_succ]
  rw [List.drop_append_of_le_length (by simpa [pumpL_length] using hjn)]
  rw [List.dropLast_append_of_ne_nil
    (by simp : [pumpW P i j n] ≠ [])]
  simp

private theorem pumpW_mem_pumpL {P : List (PTile Label)} {i j n t : ℕ}
    (ht : t < n) : pumpW P i j t ∈ pumpL P i j n := by
  have hlt : t < (pumpL P i j n).length := by
    rw [pumpL_length]; exact ht
  have hm : (pumpL P i j n)[t] ∈ pumpL P i j n :=
    List.getElem_mem hlt
  have hm' : tl (pumpL P i j n) t ∈ pumpL P i j n := by
    simpa [tl, pumpL_length, ht] using hm
  rw [tl_pumpL P (i := i) (j := j) (n := n) (t := t) ht] at hm'
  exact hm'

private theorem agreed_prefix_of_append_take {α : Type*}
    (A D R : List α) {a : ℕ} (ha : a ≤ D.length) :
    (A ++ D.take a ++ R).take (A.length + a) =
      (A ++ D).take (A.length + a) := by
  have hlen : (D.take a).length = a := by
    simp [List.length_take, Nat.min_eq_left ha]
  calc
    (A ++ D.take a ++ R).take (A.length + a)
        = A ++ D.take a := by
            rw [show A.length + a = (A ++ D.take a).length by simp [hlen]]
            exact List.take_append_length
    _ = (A ++ D).take (A.length + a) := by
          symm
          simpa using (List.take_length_add_append (l₁ := A) (l₂ := D) a)

private theorem visibleGlueOn_row_eq {Q : List (PTile Label)} {x2 : ℤ} {v w : ℕ}
    (hv : VisibleGlueOn Q x2 v) (hw : VisibleGlueOn Q x2 w) :
    mid2 Q v 1 = mid2 Q w 1 := by
  by_cases hvw : v = w
  · subst w
    rfl
  · have h₁ := hv.2.2 w hw.1 (fun h => hvw h.symm) hw.2.1
    have h₂ := hw.2.2 v hv.1 hvw hv.2.1
    omega

private theorem same_visible_of_prefix_no_lower
    {S : System 2 Label} {m : ℕ+} {P H : List (PTile Label)} {j v : ℕ}
    (hHlen : j + 1 ≤ H.length)
    (hpre : H.take (j + 1) = P.take (j + 1))
    (hvP : VisibleGlueOn P (ell2 S m) v)
    (hvj : v + 1 ≤ j)
    (hnlower : ¬ LowerVisibleGlueOnEll S m H P) :
    SameVisibleGlueOnEll S m H P := by
  classical
  have htv : tl H v = tl P v :=
    tl_eq_of_take_eq hpre (by omega)
  have htv₁ : tl H (v + 1) = tl P (v + 1) :=
    tl_eq_of_take_eq hpre (by omega)
  have hmid : mid2 H v = mid2 P v := by
    simp only [mid2, ps]
    rw [htv, htv₁]
  have hvH : HasGlue H v := by
    unfold HasGlue
    omega
  have hvx : mid2 H v 0 = ell2 S m := by
    rw [hmid]
    exact hvP.2.1
  have hvlt : v < H.length := by
    unfold HasGlue at hvH
    omega
  let I : Finset ℕ :=
    (Finset.range H.length).filter
      (fun r => HasGlue H r ∧ mid2 H r 0 = ell2 S m)
  have hvI : v ∈ I := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr hvlt, ⟨hvH, hvx⟩⟩
  obtain ⟨r, hrI, hrmin⟩ :=
    I.exists_min_image (fun r => mid2 H r 1) ⟨v, hvI⟩
  have hrPair := (Finset.mem_filter.mp hrI).2
  have hrHas : HasGlue H r := hrPair.1
  have hrx : mid2 H r 0 = ell2 S m := hrPair.2
  have hrVisible : VisibleGlueOn H (ell2 S m) r := by
    refine ⟨hrHas, hrx, ?_⟩
    intro w hw hwr hwx
    have hwI : w ∈ I := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ⟨hw, hwx⟩⟩
      unfold HasGlue at hw
      omega
    have hminw := hrmin w hwI
    omega
  by_cases hlow : mid2 H r 1 < mid2 P v 1
  · exfalso
    apply hnlower
    refine ⟨r, hrVisible, ?_⟩
    intro w hwP
    have hrow := visibleGlueOn_row_eq hvP hwP
    omega
  · have hminv := hrmin v hvI
    have hvrow : mid2 H v 1 = mid2 P v 1 := congrFun hmid 1
    have hrrow : mid2 H r 1 = mid2 H v 1 := by omega
    have hvVisible : VisibleGlueOn H (ell2 S m) v := by
      refine ⟨hvH, hvx, ?_⟩
      intro w hw hwv hwx
      have hwI : w ∈ I := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ?_, ⟨hw, hwx⟩⟩
        unfold HasGlue at hw
        omega
      have hminw := hrmin w hwI
      intro hwbelow
      omega
    exact ⟨v, hvP, hvVisible⟩

private theorem turn_index_ge
    {S : System 2 Label} {s : Side} {Q E : List (PTile Label)} {r b : ℕ}
    (hagree : Q.take (b + 1) = E.take (b + 1))
    (hturn : match s with
      | .plus => RightTurnAt S E r (tl Q (r + 1))
      | .minus => LeftTurnAt S E r (tl Q (r + 1))) :
    b ≤ r := by
  by_contra hbi
  have hs : tl Q (r + 1) = tl E (r + 1) :=
    tl_eq_of_take_eq hagree (by omega)
  cases s with
  | plus =>
      change RightTurnAt S E r (tl Q (r + 1)) at hturn
      rcases hturn with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict
  | minus =>
      change LeftTurnAt S E r (tl Q (r + 1)) at hturn
      rcases hturn with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict

private theorem turn_reference_bound
    {S : System 2 Label} {s : Side} {Q E : List (PTile Label)} {r : ℕ}
    (hturn : match s with
      | .plus => RightTurnAt S E r (tl Q (r + 1))
      | .minus => LeftTurnAt S E r (tl Q (r + 1))) :
    r + 1 < E.length := by
  cases s with
  | plus => exact hturn.2.1
  | minus => exact hturn.2.1

private theorem stopped_ne_after
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n t : ℕ} (h : P4Data S m P s i j n)
    (hjt : j < t) (htn : t < n) :
    (pumpW P i j n).1 ≠ (pumpW P i j t).1 := by
  intro heq
  have hij := h.pair.1
  rcases h.stop with hseed | ⟨u, huj, hu⟩
  · have hmem : pumpW P i j t ∈ pumpL P i j n :=
      pumpW_mem_pumpL htn
    have hvac := h.grows.2.2.1 _ hmem
    change S.seed (pumpW P i j t).1 = none at hvac
    rw [← heq] at hvac
    exact hseed hvac
  · have huq : pumpW P i j u = tl P u :=
      pumpW_of_le P hij huj
    have heq' : (pumpW P i j u).1 = (pumpW P i j t).1 := by
      rw [huq]
      change ps P u = (pumpW P i j t).1
      exact hu.trans heq
    have hut := h.simple u t (by omega) htn heq'
    omega

private theorem delta_x_ne
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : P4Data S m P s i j n) :
    delta P i j 0 ≠ 0 := by
  intro hz
  have hm : (0 : ℤ) < (m : ℤ) := by
    exact_mod_cast m.property
  have hz' : ps P j 0 - ps P i 0 = 0 := by
    simpa [delta] using hz
  cases s with
  | plus =>
      have hsep := h.pair.2.2.2.1.2
      omega
  | minus =>
      have hsep := h.pair.2.2.2.1.2
      omega

private theorem nowhere_pumpL
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : P4Data S m P s i j n) :
    NowhereHSuccessful m (pumpL P i j n) := by
  intro a ha
  rcases exists_index_tl_of_mem ha with ⟨t, ht, hta⟩
  rw [pumpL_length] at ht
  rw [← hta, tl_pumpL P (i := i) (j := j) (n := n) (t := t) ht]
  exact ne_of_lt (h.low t ht)

theorem take_append_branch {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (h : P4Data S m P s i j n) :
    P.take (j + 1) ++ branchD P i j n = pumpL P i j (n + 1) ∧
      P.take (j + 1) ++ (branchD P i j n).dropLast = pumpL P i j n := by
  have hij := h.pair.1
  have hjP := h.pair.2.1
  have hn := h.hn
  have hpre₁ := pumpL_prefix P hij hjP (N := n + 1) (by omega)
  have hpre₀ := pumpL_prefix P hij hjP (N := n) (by omega)
  constructor
  · rw [← hpre₁]
    simpa [branchD] using
      (List.take_append_drop (j + 1) (pumpL P i j (n + 1)))
  · rw [branchD_dropLast (P := P) (i := i) (j := j) (n := n) (by omega)]
    rw [← hpre₀]
    exact List.take_append_drop (j + 1) (pumpL P i j n)

/-- The reference never steps back onto the cell two steps earlier. -/
theorem no_backstep {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (h : P4Data S m P s i j n) :
    ∀ t, t + 2 < n + 1 →
      (pumpW P i j (t + 2)).1 ≠ (pumpW P i j t).1 := by
  intro t ht heq
  have hij := h.pair.1
  have hn := h.hn
  by_cases hlt : t + 2 < n
  · have hidx := h.simple (t + 2) t hlt (by omega) heq
    omega
  · have htn : t + 2 = n := by omega
    by_cases hjt : j < t
    · have hne := stopped_ne_after h hjt (by omega)
      apply hne
      simpa [htn] using heq
    · have htj : t = j := by omega
      subst t
      have hnEq : n = j + 2 := by omega
      by_cases hd₁ : j = i + 1
      · have hd : j - i = 1 := by omega
        have hp₁ := pumpW_period P hij (t := j) hij
        have hp₂ : pumpW P i j (j + 2) = trT (delta P i j) (pumpW P i j (j + 1)) := by
          have := pumpW_period P hij (t := j + 1) (by omega)
          rwa [hd] at this
        rw [hd] at hp₁
        have hx₁ := congrArg (fun a : PTile Label => a.1 0) hp₁
        have hx₂ := congrArg (fun a : PTile Label => a.1 0) hp₂
        simp only [trT, Pi.add_apply] at hx₁ hx₂
        have hex := congrFun heq 0
        apply delta_x_ne h
        omega
      · have hij₂ : i + 2 ≤ j := by omega
        have hp := pumpW_period P hij (t := i + 2) (by omega)
        rw [show i + 2 + (j - i) = j + 2 by omega] at hp
        have hpPos := congrArg (fun a : PTile Label => a.1) hp
        simp only [trT] at hpPos
        have hpi := pumpW_period_i P hij
        rw [show i + (j - i) = j by omega] at hpi
        have heqi :
            (pumpW P i j (i + 2)).1 = (pumpW P i j i).1 := by
          funext k
          have hpk := congrFun hpPos k
          have hpik := congrFun hpi k
          have hek := congrFun heq k
          simp only [Pi.add_apply] at hpk hpik
          omega
        have hidx := h.simple (i + 2) i (by omega) (by omega) heqi
        omega

/-- R6 at P4: the omitted edge does not hide glue `j`. -/
theorem full_visible {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (h : P4Data S m P s i j n) :
    Visible (pumpL P i j (n + 1)) j := by
  have hij := h.pair.1
  have hn := h.hn
  rcases h.visJ with ⟨hjGlue, hjHoriz, hjClear⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [HasGlue, pumpL_length] using
      (show j + 1 < n + 1 by omega)
  · have hnew :
        ps (pumpL P i j (n + 1)) (j + 1) 1 =
          ps (pumpL P i j (n + 1)) j 1 := by
      rw [
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := j + 1) (by omega),
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := j) (by omega)]
      rw [
        ps_pumpL P (i := i) (j := j) (n := n) (t := j + 1) (by omega),
        ps_pumpL P (i := i) (j := j) (n := n) (t := j) (by omega)] at hjHoriz
      exact hjHoriz
    exact hnew
  · intro k hkGlue hkj hbad
    have hkN : k + 1 < n + 1 := by
      simpa [HasGlue, pumpL_length] using hkGlue
    by_cases hkOld : k + 1 < n
    · have hkGlueOld : HasGlue (pumpL P i j n) k := by
        simpa [HasGlue, pumpL_length] using hkOld
      apply hjClear k hkGlueOld hkj
      rw [
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := k) hkOld,
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := j) (by omega)]
      rw [
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := k) hkN,
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := j)
          (by omega)] at hbad
      exact hbad
    · have hkEq : k = n - 1 := by omega
      subst k
      let r := n - 1 - (j - i)
      have hdle : j - i ≤ n - 1 := by omega
      have hradd : r + (j - i) = n - 1 := by
        dsimp [r]
        omega
      have hr₁add : r + 1 + (j - i) = n := by
        dsimp [r]
        omega
      have hir : i < r := by
        dsimp [r]
        omega
      have hrn : r + 1 < n := by
        dsimp [r]
        omega
      have hpR := pumpW_period P hij (t := r) hir
      rw [hradd] at hpR
      have hpR₁ := pumpW_period P hij (t := r + 1) (by omega)
      rw [hr₁add] at hpR₁
      have hpI := pumpW_period_i P hij
      rw [show i + (j - i) = j by omega] at hpI
      have hpI₁ := pumpW_period P hij (t := i + 1) (by omega)
      rw [show i + 1 + (j - i) = j + 1 by omega] at hpI₁
      have hR0 := congrArg (fun a : PTile Label => a.1 0) hpR
      have hR1 := congrArg (fun a : PTile Label => a.1 1) hpR
      have hR₁0 := congrArg (fun a : PTile Label => a.1 0) hpR₁
      have hR₁1 := congrArg (fun a : PTile Label => a.1 1) hpR₁
      have hI0 := congrFun hpI 0
      have hI1 := congrFun hpI 1
      have hI₁0 := congrArg (fun a : PTile Label => a.1 0) hpI₁
      have hI₁1 := congrArg (fun a : PTile Label => a.1 1) hpI₁
      simp only [trT, Pi.add_apply] at hR0 hR1 hR₁0 hR₁1 hI₁0 hI₁1
      simp only [Pi.add_apply] at hI0 hI1
      rw [
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := n - 1)
          (by omega),
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := j)
          (by omega)] at hbad
      rw [show n - 1 + 1 = n by omega] at hbad
      simp only [Pi.add_apply] at hbad
      have hbadOld :
          mid2 (pumpL P i j n) r 0 = mid2 (pumpL P i j n) i 0 ∧
            mid2 (pumpL P i j n) r 1 ≤ mid2 (pumpL P i j n) i 1 := by
        rw [
          mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := r) hrn,
          mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := i)
            (by omega)]
        constructor
        · simp only [Pi.add_apply]
          have hb := hbad.1
          omega
        · simp only [Pi.add_apply]
          have hb := hbad.2
          omega
      have hrGlue : HasGlue (pumpL P i j n) r := by
        simpa [HasGlue, pumpL_length] using hrn
      exact (h.visI.2.2 r hrGlue (by omega)) hbadOld

/-- The leaf: an empty family gives the branch with all its fields. -/
theorem leaf {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ}
    (h : P4Data S m P s i j n)
    (hempty : ∀ (H : List (PTile Label)) (r : ℕ), HSuccessful S m H → j < r →
      r + 1 ≤ n → r + 1 < H.length →
      H.take (r + 1) = (pumpL P i j (n + 1)).take (r + 1) →
      (match s with
        | .plus => RightTurnAt S (pumpL P i j (n + 1)) r (tl H (r + 1))
        | .minus => LeftTurnAt S (pumpL P i j (n + 1)) r (tl H (r + 1))) →
      Visible H j → SameVisibleGlueOnEll S m H P → False) :
    let D := branchD P i j n
    EnclosingBranch S m P j D ∧
      NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (j + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (j + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (j + 1) ++ D) →
        ¬ Visible (P.take (j + 1) ++ D.take (a + 1) ++ Rp) j ∨
          LowerVisibleGlueOnEll S m
            (P.take (j + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (j + 1) ++ D) j := by
  classical
  let D := branchD P i j n
  change EnclosingBranch S m P j D ∧
    NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
    SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
    (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
      HSuccessful S m (P.take (j + 1) ++ D.take (a + 1) ++ Rp) →
      TurnsFrom S s (P.take (j + 1) ++ D.take (a + 1) ++ Rp)
        (P.take (j + 1) ++ D) →
      ¬ Visible (P.take (j + 1) ++ D.take (a + 1) ++ Rp) j ∨
        LowerVisibleGlueOnEll S m
          (P.take (j + 1) ++ D.take (a + 1) ++ Rp) P) ∧
    Visible (P.take (j + 1) ++ D) j
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hn := h.hn
  have hfull : P.take (j + 1) ++ D = pumpL P i j (n + 1) := by
    simpa [D] using (take_append_branch h).1
  have hret : P.take (j + 1) ++ D.dropLast = pumpL P i j n := by
    simpa [D] using (take_append_branch h).2
  have hDlen : D.length = n - j := by
    simpa [D] using branchD_length P i j n
  have hDtwo : 2 ≤ D.length := by omega
  have hDne : D ≠ [] := by
    intro hnil
    rw [hnil] at hDlen
    simp at hDlen
    omega
  have hDtl : ∀ a, a < D.length →
      tl D a = pumpW P i j (j + 1 + a) := by
    intro a ha
    have hidx : j + 1 + a < n + 1 := by
      rw [hDlen] at ha
      omega
    simpa [D] using
      (tl_branchD (P := P) (i := i) (j := j) (n := n) (a := a) hidx)
  have hDps : ∀ a, a < D.length →
      ps D a = (pumpW P i j (j + 1 + a)).1 := by
    intro a ha
    change (tl D a).1 = _
    rw [hDtl a ha]
  have hDpath : IsPath S D := by
    constructor
    · intro a ha
      have ha₀ : a < D.length := by omega
      have ha₁ : a + 1 < D.length := ha
      rw [hDtl a ha₀, hDtl (a + 1) ha₁]
      simpa [Nat.add_assoc] using h.chain (j + 1 + a)
    · intro a b ha hb heq
      rw [hDps a ha, hDps b hb] at heq
      have haLe : j + 1 + a ≤ n := by
        rw [hDlen] at ha
        omega
      have hbLe : j + 1 + b ≤ n := by
        rw [hDlen] at hb
        omega
      by_cases haN : j + 1 + a < n
      · by_cases hbN : j + 1 + b < n
        · have hab := h.simple (j + 1 + a) (j + 1 + b) haN hbN heq
          omega
        · have hbEq : j + 1 + b = n := by omega
          have hne := stopped_ne_after h (t := j + 1 + a) (by omega) haN
          exfalso
          apply hne
          rw [← hbEq]
          exact heq.symm
      · have haEq : j + 1 + a = n := by omega
        by_cases hbN : j + 1 + b < n
        · have hne := stopped_ne_after h (t := j + 1 + b) (by omega) hbN
          exfalso
          apply hne
          rw [← haEq]
          exact heq
        · omega
  have hDinv : ∀ a ∈ D, a.2 ∈ S.tileSet := by
    intro a ha
    rcases exists_index_tl_of_mem ha with ⟨r, hr, hra⟩
    rw [← hra, hDtl r hr]
    by_cases hrN : j + 1 + r < n
    · exact h.grows.2.2.2.2 _ (pumpW_mem_pumpL hrN)
    · have hrEq : j + 1 + r = n := by
        rw [hDlen] at hr
        omega
      simpa [hrEq] using h.inv
  have hbranch : EnclosingBranch S m P j D := by
    refine ⟨h.hP, ?_, hjP, hDne, hDpath, hDinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h.hvis with ⟨v, hv, _⟩
      refine ⟨v, hv, ?_⟩
      have hvi := h.pair.2.2.1 v hv
      omega
    · intro t ht
      have ht' : t + 2 < n + 1 := by
        rw [hfull, pumpL_length] at ht
        exact ht
      rw [hfull]
      rw [
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := t + 2) ht',
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := t) (by omega)]
      exact no_backstep h t ht'
    · rw [hret]
      exact h.grows
    · have h0 : 0 < D.length := by omega
      rw [hDps 0 h0]
      exact pump_succ_pos hij h.pair.2.2.2.2.1.2 h.pair.2.2.2.2.2.1.2
    · have h0 : 0 < D.length := by omega
      rw [hDtl 0 h0]
      simpa [pumpW_of_le P hij (show j ≤ j from le_rfl)] using h.chain j
    · rw [hret]
      exact h.visJ
    · have hlastLt : D.length - 1 < D.length := by omega
      have hlast := hDps (D.length - 1) hlastLt
      have hlastIdx : j + 1 + (D.length - 1) = n := by
        rw [hDlen]
        omega
      rw [hlastIdx] at hlast
      rcases h.stop with hseed | ⟨u, huj, hu⟩
      · left
        left
        rw [hlast]
        exact hseed
      · left
        right
        refine ⟨tl P u, ?_, ?_⟩
        · rw [List.mem_take_iff_getElem]
          refine ⟨u, ?_, ?_⟩
          · simp [Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
            omega
          · simp [tl, show u < P.length by omega]
        · change ps P u = ps D (D.length - 1)
          rw [hlast]
          exact hu
  refine ⟨hbranch, ?_, ?_, ?_, ?_⟩
  · rw [hret]
    exact nowhere_pumpL h
  · rw [hret]
    exact h.same
  · intro Rp a ha hHs hturn
    let H := P.take (j + 1) ++ D.take (a + 1) ++ Rp
    change ¬ Visible H j ∨ LowerVisibleGlueOnEll S m H P
    change HSuccessful S m H at hHs
    change TurnsFrom S s H (P.take (j + 1) ++ D) at hturn
    by_cases hvis : Visible H j
    · right
      by_contra hLower
      have hA : (P.take (j + 1)).length = j + 1 := by
        simp [Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
      have hHlen : j + 1 ≤ H.length := by
        dsimp [H]
        simp [hA]
      have hHP : H.take (j + 1) = P.take (j + 1) := by
        calc
          H.take (j + 1) = H.take (P.take (j + 1)).length := by rw [hA]
          _ = P.take (j + 1) := by simp [H]
      have hagree₀ := agreed_prefix_of_append_take
        (P.take (j + 1)) D Rp (a := a + 1) (by omega)
      have hagree :
          H.take ((j + 1 + a) + 1) =
            (P.take (j + 1) ++ D).take ((j + 1 + a) + 1) := by
        dsimp [H]
        simpa [hA, Nat.add_assoc] using hagree₀
      have hagreeRef := hagree
      rw [hfull] at hagreeRef
      rw [hfull] at hturn
      rcases hturn with ⟨r, hrH, hrPrefix, hrTurn⟩
      have hri : j + 1 + a ≤ r := turn_index_ge hagreeRef hrTurn
      have hrRef := turn_reference_bound hrTurn
      have hrLe : r + 1 ≤ n := by
        simpa [pumpL_length] using (show r + 1 < n + 1 by
          simpa [pumpL_length] using hrRef)
      rcases h.hvis with ⟨v, hvP, _⟩
      have hvj : v + 1 ≤ j := by
        have hvi := h.pair.2.2.1 v hvP
        omega
      have hsameH : SameVisibleGlueOnEll S m H P :=
        same_visible_of_prefix_no_lower hHlen hHP hvP hvj hLower
      exact hempty H r hHs (by omega) hrLe hrH hrPrefix
        (by cases s <;> exact hrTurn) hvis hsameH
    · exact Or.inl hvis
  · rw [hfull]
    exact full_visible h

end MW17.LeafP4
