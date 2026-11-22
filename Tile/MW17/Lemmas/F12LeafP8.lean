/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.F12Turns
import Tile.MW17.Lemmas.F12Stop
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F12 leaf P8a: the backward-translated branch

The P8a case of the proof of MW17 Lemma 5.10: `back` is the backward translation of the pumped path,
`P8Data` the hypotheses, `back_head`/`back_path` its head and path facts, `full_visible` the
omitted-edge fact (R6) for the branch `branchD` and `leaf` the resulting leaf.
The file contains no `sorry`, `admit`, axiom, unsafe definition or partial definition.
-/

namespace MW17.LeafP8

open Tile Tile.ATAM MW17 MW17.Pump MW17.PumpStop MW17.Turns
open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- The backward translate of the tail of `A` after `j`. -/
def back (P A : List (PTile Label)) (i j : ℕ) : List (PTile Label) :=
  (A.drop (j + 1)).map (trT (ps P i - ps P j))

/-- Everything the earlier steps give at P8a. `L` kept tiles, the next one fails. -/
structure P8Data (S : System 2 Label) (m : ℕ+) (P A : List (PTile Label))
    (s : Side) (i j L : ℕ) : Prop where
  hP : HSuccessful S m P
  hvis : VisibleOnEllIn S m P s
  pair : Lemma58Pair S m P s i j
  hA : HSuccessful S m A
  agreeA : A.take (j + 2) = pumpL P i j (j + 2)
  visA : Visible A j
  sameA : SameVisibleGlueOnEll S m A P
  hL1 : 1 ≤ L
  hL : L + 1 ≤ (back P A i j).length
  grows : GrowsFrom S S.seedState
    (P.take (i + 1) ++ (back P A i j).take L)
  low : NowhereHSuccessful m
    (P.take (i + 1) ++ (back P A i j).take L)
  same : SameVisibleGlueOnEll S m
    (P.take (i + 1) ++ (back P A i j).take L) P
  visI : Visible (P.take (i + 1) ++ (back P A i j).take L) i
  stop : (S.seed (tl (back P A i j) L).1 ≠ none ∨
            ∃ a ∈ P.take (i + 1) ++ (back P A i j).take L,
              a.1 = (tl (back P A i j) L).1) ∨
          (mid2 (P.take (i + 1) ++ (back P A i j).take (L + 1))
              (i + L) 0 = ell2 S m ∧
            ∀ u, HasGlue P u → mid2 P u 0 = ell2 S m →
              mid2 (P.take (i + 1) ++ (back P A i j).take (L + 1))
                (i + L) 1 < mid2 P u 1)

def branchD (P A : List (PTile Label)) (i j L : ℕ) : List (PTile Label) :=
  (back P A i j).take (L + 1)

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg
    (fun R : List (PTile Label) => R.getD k default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hk] using h'

private theorem tl_drop (R : List (PTile Label)) (r k : ℕ) :
    tl (R.drop r) k = tl R (r + k) := by
  simp [tl, List.getD, List.getElem?_drop]

private theorem tl_map_of_lt
    (f : PTile Label → PTile Label) (R : List (PTile Label)) {k : ℕ}
    (hk : k < R.length) :
    tl (R.map f) k = f (tl R k) := by
  simp [tl, List.getD, hk]

private theorem tl_take_of_lt (R : List (PTile Label)) {n k : ℕ}
    (hk : k < n) :
    tl (R.take n) k = tl R k := by
  simp [tl, List.getD, List.getElem?_take_of_lt hk]

private theorem ps_take_of_lt (R : List (PTile Label)) {n k : ℕ}
    (hk : k < n) :
    ps (R.take n) k = ps R k := by
  exact congrArg Prod.fst (tl_take_of_lt R hk)

private theorem tl_take_append_left
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) (ht : t < k) :
    tl (P.take k ++ Q) t = tl P t := by
  have hlen : (P.take k).length = k := by
    simp [Nat.min_eq_left hk]
  have htake : (P.take k ++ Q).take k = P.take k := List.take_left' hlen
  exact tl_eq_of_take_eq htake ht

private theorem ps_take_append_left
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) (ht : t < k) :
    ps (P.take k ++ Q) t = ps P t := by
  exact congrArg Prod.fst (tl_take_append_left P Q hk ht)

private theorem tl_take_append_right
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) :
    tl (P.take k ++ Q) (k + t) = tl Q t := by
  have hlen : (P.take k).length = k := by
    simp [Nat.min_eq_left hk]
  have hdrop : (P.take k ++ Q).drop k = Q := by
    rw [← hlen]
    simp
  have hd := tl_drop (P.take k ++ Q) k t
  rw [hdrop] at hd
  exact hd.symm

private theorem ps_take_append_right
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) :
    ps (P.take k ++ Q) (k + t) = ps Q t := by
  exact congrArg Prod.fst (tl_take_append_right P Q hk)

private theorem mid2_eq_of_take_eq
    {P Q : List (PTile Label)} {n t : ℕ}
    (h : P.take n = Q.take n) (ht : t + 1 < n) :
    mid2 P t = mid2 Q t := by
  unfold mid2 ps
  rw [tl_eq_of_take_eq h (by omega), tl_eq_of_take_eq h ht]

private theorem exists_index_tl_of_mem
    {R : List (PTile Label)} {a : PTile Label} (ha : a ∈ R) :
    ∃ t, t < R.length ∧ tl R t = a := by
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨t, ht, hta⟩
  refine ⟨t, ht, ?_⟩
  simpa [tl, ht] using hta

private theorem dropLast_take {α : Type*} (R : List α) (k : ℕ)
    (hk : k ≤ R.length) :
    (R.take k).dropLast = R.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1
  omega

private theorem visibleGlueOn_row_eq
    {Q : List (PTile Label)} {x2 : ℤ} {v w : ℕ}
    (hv : VisibleGlueOn Q x2 v) (hw : VisibleGlueOn Q x2 w) :
    mid2 Q v 1 = mid2 Q w 1 := by
  by_cases hvw : v = w
  · subst w
    rfl
  · have h₁ := hv.2.2 w hw.1 (fun h => hvw h.symm) hw.2.1
    have h₂ := hw.2.2 v hv.1 hvw hv.2.1
    omega

/-- If the old lowest crossing occurs in a shared prefix and the new path has no
strictly lower visible crossing, that old crossing is visible in both paths. -/
private theorem same_visible_of_prefix_no_lower
    {S : System 2 Label} {m : ℕ+} {P H : List (PTile Label)}
    {j v : ℕ}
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

private theorem back_length (P A : List (PTile Label)) (i j : ℕ) :
    (back P A i j).length = A.length - (j + 1) := by
  simp [back]

private theorem back_source_bound
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < (back P A i j).length) :
    j + 1 + t < A.length := by
  rw [back_length] at ht
  omega

private theorem tl_back
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < (back P A i j).length) :
    tl (back P A i j) t =
      trT (ps P i - ps P j) (tl A (j + 1 + t)) := by
  unfold back at ht ⊢
  have ht' : t < (A.drop (j + 1)).length := by
    simpa using ht
  rw [tl_map_of_lt _ _ ht', tl_drop]

private theorem ps_back
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < (back P A i j).length) :
    ps (back P A i j) t =
      ps A (j + 1 + t) + (ps P i - ps P j) := by
  change (tl (back P A i j) t).1 = _
  rw [tl_back h ht]
  rfl

private theorem tl_A_eq_pump
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < j + 2) :
    tl A t = pumpW P i j t := by
  have heq : tl (A.take (j + 2)) t = tl (pumpL P i j (j + 2)) t := by
    rw [h.agreeA]
  rw [tl_take_of_lt A ht,
    tl_pumpL P (i := i) (j := j) (n := j + 2) (t := t) ht] at heq
  exact heq

private theorem A_j_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl A j = tl P j := by
  rw [tl_A_eq_pump h (by omega), pumpW_of_le P h.pair.1 le_rfl]

private theorem A_succ_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl A (j + 1) = trT (delta P i j) (tl P (i + 1)) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hp := pumpW_period P h.pair.1 (t := i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega] at hp
  rw [tl_A_eq_pump h (by omega), hp,
    pumpW_of_le P h.pair.1 (by omega)]

private theorem back_head_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl (back P A i j) 0 = tl P (i + 1) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have h0 : 0 < (back P A i j).length := by omega
  have hcancel : delta P i j + (ps P i - ps P j) = 0 := by
    funext q
    simp only [delta, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    omega
  rw [tl_back h h0, A_succ_tile h, trT_trT, hcancel, trT_zero]

/-- `back` starts on the cell of `P_{i+1}`, with the tile type of `A_{j+1} = P_{j+1}`. -/
theorem back_head
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    ps (back P A i j) 0 = ps P (i + 1) := by
  exact congrArg Prod.fst (back_head_tile h)

/-- `back` is a path of inventory tiles that never steps back. -/
theorem back_path
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    IsPath S (back P A i j) ∧
      (∀ a ∈ back P A i j, a.2 ∈ S.tileSet) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hApath := h.hA.1.1
  constructor
  · constructor
    · intro t ht
      have ht0 : t < (back P A i j).length := by omega
      have ht1 : t + 1 < (back P A i j).length := ht
      rw [tl_back h ht0, tl_back h ht1]
      apply interacts_translate (ps P i - ps P j)
      have hsrc : j + 1 + t + 1 < A.length := by
        have := back_source_bound h ht1
        omega
      simpa [Nat.add_assoc] using hApath.1 (j + 1 + t) hsrc
    · intro a b ha hb heq
      change (tl (back P A i j) a).1 =
        (tl (back P A i j) b).1 at heq
      rw [tl_back h ha, tl_back h hb] at heq
      have hpos : ps A (j + 1 + a) = ps A (j + 1 + b) := by
        funext q
        have hq := congrFun heq q
        simp only [trT, Pi.add_apply] at hq
        exact add_right_cancel hq
      have haA := back_source_bound h ha
      have hbA := back_source_bound h hb
      have hab := hApath.2 (j + 1 + a) (j + 1 + b) haA hbA hpos
      omega
  · intro a ha
    have ha' : a ∈ (A.drop (j + 1)).map
        (trT (ps P i - ps P j)) := by
      simpa [back] using ha
    rcases List.mem_map.mp ha' with ⟨b, hb, rfl⟩
    have hbinv := h.hA.1.2.2.2.2 b (List.mem_of_mem_drop hb)
    simpa [trT] using hbinv

private theorem isPath_take
    {S : System 2 Label} {Q : List (PTile Label)}
    (hQ : IsPath S Q) (n : ℕ) : IsPath S (Q.take n) := by
  constructor
  · intro t ht
    have htN : t + 1 < n := by
      simp only [List.length_take] at ht
      omega
    have htQ : t + 1 < Q.length := by
      simp only [List.length_take] at ht
      omega
    rw [tl_take_of_lt Q (by omega), tl_take_of_lt Q htN]
    exact hQ.1 t htQ
  · intro a b ha hb heq
    have haN : a < n := by
      simp only [List.length_take] at ha
      omega
    have hbN : b < n := by
      simp only [List.length_take] at hb
      omega
    have haQ : a < Q.length := by
      simp only [List.length_take] at ha
      omega
    have hbQ : b < Q.length := by
      simp only [List.length_take] at hb
      omega
    rw [ps_take_of_lt Q haN, ps_take_of_lt Q hbN] at heq
    exact hQ.2 a b haQ hbQ heq

private theorem branchD_length
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    (branchD P A i j L).length = L + 1 := by
  simp [branchD, List.length_take, Nat.min_eq_left h.hL]

private theorem branchD_dropLast
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    (branchD P A i j L).dropLast = (back P A i j).take L := by
  unfold branchD
  have hd := dropLast_take (back P A i j) (L + 1) h.hL
  simpa using hd

private theorem tl_branchD
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < L + 1) :
    tl (branchD P A i j L) t = tl (back P A i j) t := by
  unfold branchD
  exact tl_take_of_lt (back P A i j) ht

private theorem ps_branchD
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < L + 1) :
    ps (branchD P A i j L) t = ps (back P A i j) t := by
  exact congrArg Prod.fst (tl_branchD h ht)

private theorem branchD_path
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    IsPath S (branchD P A i j L) := by
  simpa [branchD] using isPath_take (back_path h).1 (L + 1)

private theorem branchD_inventory
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    ∀ a ∈ branchD P A i j L, a.2 ∈ S.tileSet := by
  intro a ha
  apply (back_path h).2 a
  apply List.mem_of_mem_take
  simpa [branchD] using ha

private theorem branch_head_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl (branchD P A i j L) 0 = tl P (i + 1) := by
  rw [tl_branchD h (by omega), back_head_tile h]

private theorem branch_last_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl (branchD P A i j L) ((branchD P A i j L).length - 1) =
      tl (back P A i j) L := by
  rw [branchD_length h]
  have hsub : L + 1 - 1 = L := by omega
  rw [hsub, tl_branchD h (by omega)]

private theorem branchD_eq_retained_append
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    branchD P A i j L =
      (back P A i j).take L ++ [tl (back P A i j) L] := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  unfold branchD
  have hLt : L < (back P A i j).length := by omega
  rw [List.take_succ_eq_append_getElem hLt]
  simp [tl, hLt]

private theorem full_eq_retained_append
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    P.take (i + 1) ++ branchD P A i j L =
      (P.take (i + 1) ++ (back P A i j).take L) ++
        [tl (back P A i j) L] := by
  rw [branchD_eq_retained_append h, List.append_assoc]

private theorem ps_Pi_eq_shift_Aj
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    ps P i = ps A j + (ps P i - ps P j) := by
  have hAj := A_j_tile h
  change (tl P i).1 = (tl A j).1 + (ps P i - ps P j)
  rw [hAj]
  funext q
  simp only [ps, Pi.add_apply, Pi.sub_apply]
  omega

private theorem target_mid2_shift
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L)
    (q : Fin 2) :
    mid2 (P.take (i + 1) ++ branchD P A i j L) i q =
      mid2 A j q + 2 * (ps P i - ps P j) q := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hleft :
      ps (P.take (i + 1) ++ branchD P A i j L) i = ps P i :=
    ps_take_append_left P (branchD P A i j L) hiP (by omega)
  have hright :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + 1) =
        ps (branchD P A i j L) 0 := by
    simpa using
      (ps_take_append_right P (branchD P A i j L) hiP (t := 0))
  have hD0 : ps (branchD P A i j L) 0 = ps (back P A i j) 0 :=
    ps_branchD h (by omega)
  have hB0 := ps_back h (t := 0) (by omega)
  have hPi := ps_Pi_eq_shift_Aj h
  have e1 := congrFun hleft q
  have e2 := congrFun hright q
  have e3 := congrFun hD0 q
  have e4 := congrFun hB0 q
  have e5 := congrFun hPi q
  unfold mid2
  simp only [Pi.add_apply, Pi.sub_apply, Nat.add_zero] at e1 e2 e3 e4 e5 ⊢
  omega

private theorem omitted_mid2_shift
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L)
    (q : Fin 2) :
    mid2 (P.take (i + 1) ++ branchD P A i j L) (i + L) q =
      mid2 A (j + L) q + 2 * (ps P i - ps P j) q := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hleft :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L) =
        ps (branchD P A i j L) (L - 1) := by
    rw [show i + L = i + 1 + (L - 1) by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  have hright :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L + 1) =
        ps (branchD P A i j L) L := by
    rw [show i + L + 1 = i + 1 + L by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  have hDleft :
      ps (branchD P A i j L) (L - 1) =
        ps (back P A i j) (L - 1) :=
    ps_branchD h (by omega)
  have hDright :
      ps (branchD P A i j L) L = ps (back P A i j) L :=
    ps_branchD h (by omega)
  have hBleft := ps_back h (t := L - 1) (by omega)
  have hBright := ps_back h (t := L) (by omega)
  have hBleft' :
      ps (back P A i j) (L - 1) =
        ps A (j + L) + (ps P i - ps P j) := by
    rw [hBleft, show j + 1 + (L - 1) = j + L by omega]
  have hBright' :
      ps (back P A i j) L =
        ps A (j + L + 1) + (ps P i - ps P j) := by
    rw [hBright, show j + 1 + L = j + L + 1 by omega]
  unfold mid2
  rw [hleft, hright, hDleft, hDright, hBleft', hBright']
  simp only [Pi.add_apply]
  ring

private theorem omitted_mid2_eq_branch
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    mid2 (P.take (i + 1) ++ branchD P A i j L) (i + L) =
      mid2 (branchD P A i j L)
        ((branchD P A i j L).length - 2) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hDlen := branchD_length h
  have hleft :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L) =
        ps (branchD P A i j L) (L - 1) := by
    rw [show i + L = i + 1 + (L - 1) by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  have hright :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L + 1) =
        ps (branchD P A i j L) L := by
    rw [show i + L + 1 = i + 1 + L by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  unfold mid2
  rw [hleft, hright, hDlen]
  have hsub₀ : L + 1 - 2 = L - 1 := by omega
  have hsub₁ : L + 1 - 2 + 1 = L := by omega
  rw [hsub₀, show L - 1 + 1 = L by omega]

private theorem reference_no_backstep
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    ∀ t, t + 2 < (P.take (i + 1) ++ branchD P A i j L).length →
      ps (P.take (i + 1) ++ branchD P A i j L) (t + 2) ≠
        ps (P.take (i + 1) ++ branchD P A i j L) t := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  intro t ht heq
  let D := branchD P A i j L
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hDpath : IsPath S D := by
    simpa [D] using branchD_path h
  have hDlen : D.length = L + 1 := by
    simpa [D] using branchD_length h
  have hfullLen : (P.take (i + 1) ++ D).length = i + 1 + D.length := by
    simp [Nat.min_eq_left hiP]
  change ps (P.take (i + 1) ++ D) (t + 2) =
    ps (P.take (i + 1) ++ D) t at heq
  change t + 2 < (P.take (i + 1) ++ D).length at ht
  by_cases hleft : t + 2 < i + 1
  · have ht0 : t < i + 1 := by omega
    have hp0 := ps_take_append_left P D hiP ht0
    have hp2 := ps_take_append_left P D hiP hleft
    rw [hp2, hp0] at heq
    have hidx := h.hP.1.1.2 (t + 2) t (by omega) (by omega) heq
    omega
  · by_cases hjoin0 : t + 2 = i + 1
    · have ht0 : t < i + 1 := by omega
      have hp0 := ps_take_append_left P D hiP ht0
      have hp2 : ps (P.take (i + 1) ++ D) (t + 2) = ps D 0 := by
        rw [hjoin0]
        simpa using (ps_take_append_right P D hiP (t := 0))
      have hD0 : ps D 0 = ps P (i + 1) := by
        change (tl D 0).1 = (tl P (i + 1)).1
        simpa [D] using congrArg Prod.fst (branch_head_tile h)
      rw [hp2, hp0, hD0] at heq
      have hidx := h.hP.1.1.2 (i + 1) t (by omega) (by omega) heq
      omega
    · have hgt : i + 1 < t + 2 := by omega
      by_cases htleft : t < i + 1
      · have hti : t = i := by omega
        subst t
        have hp0 := ps_take_append_left P D hiP (show i < i + 1 by omega)
        have hp2 : ps (P.take (i + 1) ++ D) (i + 2) = ps D 1 := by
          rw [show i + 2 = i + 1 + 1 by omega]
          exact ps_take_append_right P D hiP
        have hD1 : ps D 1 = ps (back P A i j) 1 := by
          simpa [D] using ps_branchD h (show 1 < L + 1 by omega)
        have hB1 := ps_back h (t := 1) (by omega)
        have hB1' : ps (back P A i j) 1 =
            ps A (j + 2) + (ps P i - ps P j) := by
          simpa using hB1
        have hPi := ps_Pi_eq_shift_Aj h
        rw [hp2, hp0, hD1, hB1'] at heq
        have hAeq : ps A (j + 2) = ps A j := by
          funext q
          have hq := congrFun heq q
          have hPq := congrFun hPi q
          simp only [Pi.add_apply, Pi.sub_apply] at hq hPq
          omega
        have hjA : j < A.length := by
          have := h.visA.1
          unfold HasGlue at this
          omega
        have hj2A : j + 2 < A.length := by
          have hb1 : 1 < (back P A i j).length := by omega
          have := back_source_bound h hb1
          omega
        have hidx := h.hA.1.1.2 (j + 2) j hj2A hjA hAeq
        omega
      · have htRight : i + 1 ≤ t := by omega
        let r := t - (i + 1)
        have htr : t = i + 1 + r := by
          dsimp [r]
          omega
        have hr2 : r + 2 < D.length := by
          rw [hfullLen, htr] at ht
          omega
        have hp0 : ps (P.take (i + 1) ++ D) t = ps D r := by
          rw [htr]
          exact ps_take_append_right P D hiP
        have hp2 : ps (P.take (i + 1) ++ D) (t + 2) = ps D (r + 2) := by
          rw [htr, show i + 1 + r + 2 = i + 1 + (r + 2) by omega]
          exact ps_take_append_right P D hiP
        rw [hp2, hp0] at heq
        have hidx := hDpath.2 (r + 2) r hr2 (by omega) heq
        omega

/-- R6 at P8a: the omitted edge does not hide glue `i`. -/
theorem full_visible
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    Visible (P.take (i + 1) ++ branchD P A i j L) i := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  let B := back P A i j
  let E := P.take (i + 1) ++ B.take L
  let F := P.take (i + 1) ++ branchD P A i j L
  change Visible F i
  have hEvis : Visible E i := by
    simpa [E, B] using h.visI
  have hFappend : F = E ++ [tl B L] := by
    simpa [F, E, B] using full_eq_retained_append h
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hElen : E.length = i + 1 + L := by
    dsimp [E, B]
    simp [Nat.min_eq_left hiP,
      Nat.min_eq_left (show L ≤ (back P A i j).length by omega)]
  have hpre : F.take E.length = E.take E.length := by
    rw [hFappend]
    simp
  refine ⟨?_, ?_, ?_⟩
  · unfold HasGlue
    rw [hFappend]
    simp
    have hi := hEvis.1
    unfold HasGlue at hi
    omega
  · have hti : tl F i = tl E i :=
      tl_eq_of_take_eq hpre (by
        have hi := hEvis.1
        unfold HasGlue at hi
        omega)
    have hti₁ : tl F (i + 1) = tl E (i + 1) :=
      tl_eq_of_take_eq hpre hEvis.1
    simpa [ps, hti, hti₁] using hEvis.2.1
  · intro k hkGlue hki hbad
    have hkF : k + 1 < F.length := hkGlue
    by_cases hkOld : k + 1 < E.length
    · have hkGlueE : HasGlue E k := hkOld
      apply hEvis.2.2 k hkGlueE hki
      rw [mid2_eq_of_take_eq hpre hkOld,
        mid2_eq_of_take_eq hpre hEvis.1] at hbad
      exact hbad
    · have hkEq : k + 1 = E.length := by
        rw [hFappend] at hkF
        simp at hkF
        omega
      have hk : k = i + L := by omega
      subst k
      have hAjL : HasGlue A (j + L) := by
        unfold HasGlue
        have hBL := h.hL
        rw [back_length] at hBL
        omega
      have hbadA :
          mid2 A (j + L) 0 = mid2 A j 0 ∧
            mid2 A (j + L) 1 ≤ mid2 A j 1 := by
        constructor
        · have hb := hbad.1
          rw [omitted_mid2_shift h 0, target_mid2_shift h 0] at hb
          omega
        · have hb := hbad.2
          rw [omitted_mid2_shift h 1, target_mid2_shift h 1] at hb
          omega
      exact (h.visA.2.2 (j + L) hAjL (by omega)) hbadA

/-- The leaf. -/
theorem leaf
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ}
    (h : P8Data S m P A s i j L)
    (hempty : ∀ (H : List (PTile Label)) (a : ℕ),
      a + 2 ≤ (branchD P A i j L).length →
      HSuccessful S m
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H) →
      TurnsFrom S s
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H)
        (P.take (i + 1) ++ branchD P A i j L) →
      Visible
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H) i →
      SameVisibleGlueOnEll S m
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H) P →
      False) :
    let D := branchD P A i j L
    EnclosingBranch S m P i D ∧
      NowhereHSuccessful m (P.take (i + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (i + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (i + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (i + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (i + 1) ++ D) →
        ¬ Visible (P.take (i + 1) ++ D.take (a + 1) ++ Rp) i ∨
          LowerVisibleGlueOnEll S m
            (P.take (i + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (i + 1) ++ D) i := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  classical
  let D := branchD P A i j L
  change EnclosingBranch S m P i D ∧
    NowhereHSuccessful m (P.take (i + 1) ++ D.dropLast) ∧
    SameVisibleGlueOnEll S m (P.take (i + 1) ++ D.dropLast) P ∧
    (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
      HSuccessful S m (P.take (i + 1) ++ D.take (a + 1) ++ Rp) →
      TurnsFrom S s (P.take (i + 1) ++ D.take (a + 1) ++ Rp)
        (P.take (i + 1) ++ D) →
      ¬ Visible (P.take (i + 1) ++ D.take (a + 1) ++ Rp) i ∨
        LowerVisibleGlueOnEll S m
          (P.take (i + 1) ++ D.take (a + 1) ++ Rp) P) ∧
    Visible (P.take (i + 1) ++ D) i
  have hiP : i + 1 < P.length := by
    have hij := h.pair.1
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hDlen : D.length = L + 1 := by
    simpa [D] using branchD_length h
  have hDtwo : 2 ≤ D.length := by omega
  have hDne : D ≠ [] := by
    intro hnil
    rw [hnil] at hDlen
    simp at hDlen
  have hDpath : IsPath S D := by
    simpa [D] using branchD_path h
  have hDinv : ∀ a ∈ D, a.2 ∈ S.tileSet := by
    simpa [D] using branchD_inventory h
  have hret :
      P.take (i + 1) ++ D.dropLast =
        P.take (i + 1) ++ (back P A i j).take L := by
    change P.take (i + 1) ++ (branchD P A i j L).dropLast = _
    rw [branchD_dropLast h]
  have hD0tile : tl D 0 = tl P (i + 1) := by
    simpa [D] using branch_head_tile h
  have hDlast :
      tl D (D.length - 1) = tl (back P A i j) L := by
    simpa [D] using branch_last_tile h
  have hDlastPos :
      ps D (D.length - 1) = (tl (back P A i j) L).1 := by
    exact congrArg Prod.fst hDlast
  have hOmitEq :
      mid2 (P.take (i + 1) ++ D) (i + L) =
        mid2 D (D.length - 2) := by
    simpa [D] using omitted_mid2_eq_branch h
  have hbranch : EnclosingBranch S m P i D := by
    refine ⟨h.hP, ?_, hiP, hDne, hDpath, hDinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h.hvis with ⟨v, hv, _⟩
      refine ⟨v, hv, ?_⟩
      have hvi := h.pair.2.2.1 v hv
      omega
    · simpa [D] using reference_no_backstep h
    · rw [hret]
      exact h.grows
    · change (tl D 0).1 = (tl P (i + 1)).1
      rw [hD0tile]
    · have hint := h.hP.1.1.1 i hiP
      rw [hD0tile]
      exact hint
    · rw [hret]
      exact h.visI
    · rcases h.stop with hcontact | hline
      · rcases hcontact with hseed | ⟨a, ha, haz⟩
        · left
          left
          rw [hDlastPos]
          exact hseed
        · rcases List.mem_append.mp ha with haP | haB
          · left
            right
            refine ⟨a, haP, ?_⟩
            rw [hDlastPos]
            exact haz
          · exfalso
            have hBpath := (back_path h).1
            rcases exists_index_tl_of_mem haB with ⟨r, hr, hra⟩
            have htakeLen : ((back P A i j).take L).length = L := by
              simp [List.length_take,
                Nat.min_eq_left (show L ≤ (back P A i j).length by omega)]
            have hrL : r < L := by omega
            have hraB : tl (back P A i j) r = a := by
              calc
                tl (back P A i j) r =
                    tl ((back P A i j).take L) r :=
                  (tl_take_of_lt (back P A i j) hrL).symm
                _ = a := hra
            have heq : ps (back P A i j) r = ps (back P A i j) L := by
              change (tl (back P A i j) r).1 =
                (tl (back P A i j) L).1
              rw [hraB]
              exact haz
            have hidx := hBpath.2 r L (by omega) (by omega) heq
            omega
      · right
        refine ⟨hDtwo, ?_, ?_⟩
        · rw [← congrFun hOmitEq 0]
          exact hline.1
        · intro u hu hux
          rw [← congrFun hOmitEq 1]
          exact hline.2 u hu hux
  refine ⟨hbranch, ?_, ?_, ?_, ?_⟩
  · rw [hret]
    exact h.low
  · rw [hret]
    exact h.same
  · intro Rp a ha hHs hturn
    let H := P.take (i + 1) ++ D.take (a + 1) ++ Rp
    change ¬ Visible H i ∨ LowerVisibleGlueOnEll S m H P
    change HSuccessful S m H at hHs
    change TurnsFrom S s H (P.take (i + 1) ++ D) at hturn
    by_cases hvis : Visible H i
    · right
      by_contra hLower
      rcases h.hvis with ⟨v, hvP, _⟩
      have hvi := h.pair.2.2.1 v hvP
      have hvle : v + 1 ≤ i := by omega
      have hprefixLen : (P.take (i + 1)).length = i + 1 := by
        simp [Nat.min_eq_left (show i + 1 ≤ P.length by omega)]
      have hHlen : i + 1 ≤ H.length := by
        dsimp [H]
        simp [hprefixLen]
      have hHP : H.take (i + 1) = P.take (i + 1) := by
        calc
          H.take (i + 1) = H.take (P.take (i + 1)).length := by
            rw [hprefixLen]
          _ = P.take (i + 1) := by simp [H]
      have hsameH : SameVisibleGlueOnEll S m H P :=
        same_visible_of_prefix_no_lower hHlen hHP hvP hvle hLower
      exact hempty Rp a (by simpa [D] using ha)
        (by simpa [H, D] using hHs)
        (by simpa [H, D] using hturn)
        (by simpa [H, D] using hvis)
        (by simpa [H, D] using hsameH)
    · exact Or.inl hvis
  · simpa [D] using full_visible h

end MW17.LeafP8
