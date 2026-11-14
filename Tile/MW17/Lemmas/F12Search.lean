/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.F12StopB
import Tile.MW17.Lemmas.F12LeafP4
import Tile.MW17.Lemmas.F12LeafP8
import Tile.MW17.Lemmas.F12LeafP9
import Tile.MW17.Lemmas.F11Vis
import Tile.MW17.Lemmas.F9PUFinite
import Tile.MW17.Lemmas.Z3Zone
import Tile.MW17.Lemmas.CurveKit
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F12: the P1--P9 search driver

This file contains only the search/selection layer.  The three branch leaves and their
endpoint-aware turn clauses are supplied by `F12LeafP4`, `F12LeafP8`, and `F12LeafP9`.
The two finite prefix searches below use the *least failing length*.  This is equivalent
to the paper's largest admissible prefix because the proof uses only the retained prefix
and its first excluded tile; it also avoids any dependency on a particular finite-max API.
-/

namespace MW17

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry Tile.Blocks
open MW17.Pump MW17.PumpStop MW17.Turns
open MW17.Curve MW17.Planar

variable {Label : Type*} [DecidableEq Label]

private abbrev Outside (S : System 2 Label) (m : ℕ+) (N : ℕ) : Prop :=
  ∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
    ∃ a ∈ Q, a.1 ∉ simulationZone m N

/-! ## Elementary accessors -/

private theorem tl_take_of_lt (W : List (PTile Label)) {n q : ℕ} (hq : q < n) :
    tl (W.take n) q = tl W q := by
  simp [tl, List.getD, List.getElem?_take_of_lt hq]

private theorem ps_take_of_lt (W : List (PTile Label)) {n q : ℕ} (hq : q < n) :
    ps (W.take n) q = ps W q := by
  exact congrArg Prod.fst (tl_take_of_lt W hq)

private theorem tl_drop (W : List (PTile Label)) (n q : ℕ) :
    tl (W.drop n) q = tl W (n + q) := by
  simp [tl, List.getD, List.getElem?_drop]

private theorem tl_map_of_lt (f : PTile Label → PTile Label)
    (W : List (PTile Label)) {q : ℕ} (hq : q < W.length) :
    tl (W.map f) q = f (tl W q) := by
  simp [tl, List.getD, hq]

private theorem tl_append_left (A B : List (PTile Label)) {q : ℕ}
    (hq : q < A.length) : tl (A ++ B) q = tl A q := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hq]

private theorem tl_append_right (A B : List (PTile Label)) (q : ℕ) :
    tl (A ++ B) (A.length + q) = tl B q := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private theorem ps_append_left (A B : List (PTile Label)) {q : ℕ}
    (hq : q < A.length) : ps (A ++ B) q = ps A q := by
  exact congrArg Prod.fst (tl_append_left A B hq)

private theorem ps_append_right (A B : List (PTile Label)) (q : ℕ) :
    ps (A ++ B) (A.length + q) = ps B q := by
  exact congrArg Prod.fst (tl_append_right A B q)

private theorem ps_append_last (A : List (PTile Label)) (z : PTile Label) :
    ps (A ++ [z]) A.length = z.1 := by
  have := ps_append_right A [z] 0
  simpa [ps, tl] using this

private theorem tl_eq_of_take_eq {A B : List (PTile Label)} {n q : ℕ}
    (h : A.take n = B.take n) (hq : q < n) : tl A q = tl B q := by
  have h' := congrArg (fun W : List (PTile Label) => W.getD q default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hq] using h'

private theorem ps_eq_of_take_eq {A B : List (PTile Label)} {n q : ℕ}
    (h : A.take n = B.take n) (hq : q < n) : ps A q = ps B q := by
  exact congrArg Prod.fst (tl_eq_of_take_eq h hq)

private theorem mid2_eq_of_take_eq {A B : List (PTile Label)} {n q : ℕ}
    (h : A.take n = B.take n) (hq : q + 1 < n) : mid2 A q = mid2 B q := by
  unfold mid2
  rw [ps_eq_of_take_eq h (by omega), ps_eq_of_take_eq h hq]

private theorem tl_mem {W : List (PTile Label)} {q : ℕ} (hq : q < W.length) :
    tl W q ∈ W := by
  unfold tl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
    Option.getD_some]
  exact List.getElem_mem hq

private theorem exists_tl_of_mem {W : List (PTile Label)} {a : PTile Label}
    (ha : a ∈ W) : ∃ q, q < W.length ∧ tl W q = a := by
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨q, hq, rfl⟩
  refine ⟨q, hq, ?_⟩
  simp [tl, hq]

private theorem take_succ_tl (W : List (PTile Label)) {q : ℕ} (hq : q < W.length) :
    W.take (q + 1) = W.take q ++ [tl W q] := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_singleton]
    omega
  · intro r hr₁ hr₂
    by_cases hrq : r < q
    · simp [hrq, tl, hq]
    · have : r = q := by
        simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hq)] at hr₁
        omega
      subst r
      simp [tl, hq]

private theorem prefix_append_take {α : Type*} (A B : List α) {q : ℕ}
    (hq : q ≤ B.length) :
    A ++ B.take q = (A ++ B).take (A.length + q) := by
  symm
  simpa [List.length_take, Nat.min_eq_left hq] using
    (List.take_length_add_append (l₁ := A) (l₂ := B) q)

/-! ## Prefix closure -/

private theorem isPath_take {S : System 2 Label} {W : List (PTile Label)}
    (hW : IsPath S W) {n : ℕ} (hn : n ≤ W.length) : IsPath S (W.take n) := by
  have hlen : (W.take n).length = n := by simp [Nat.min_eq_left hn]
  constructor
  · intro q hq
    have hqW : q + 1 < W.length := by rw [hlen] at hq; omega
    simpa [tl_take_of_lt W (show q < n by omega), tl_take_of_lt W (show q + 1 < n by omega)]
      using hW.1 q hqW
  · intro a b ha hb hab
    rw [hlen] at ha hb
    apply hW.2 a b (by omega) (by omega)
    simpa [ps_take_of_lt W ha, ps_take_of_lt W hb] using hab

private theorem grows_take {S : System 2 Label} {α : S.State}
    {W : List (PTile Label)} (hW : GrowsFrom S α W)
    {n : ℕ} (hn0 : 0 < n) (hn : n ≤ W.length) :
    GrowsFrom S α (W.take n) := by
  rcases hW with ⟨hpath, hne, hvac, ⟨q, t, hq, hint⟩, hinv⟩
  have hlen : (W.take n).length = n := by simp [Nat.min_eq_left hn]
  refine ⟨isPath_take hpath hn, ?_, ?_, ?_, ?_⟩
  · intro hnil
    have := congrArg List.length hnil
    simp [hlen] at this
    omega
  · intro a ha
    exact hvac a (List.mem_of_mem_take ha)
  · refine ⟨q, t, hq, ?_⟩
    have h0 : tl (W.take n) 0 = tl W 0 := tl_take_of_lt W hn0
    rwa [h0]
  · intro a ha
    exact hinv a (List.mem_of_mem_take ha)

private theorem visibleGlueOn_take {W : List (PTile Label)} {x2 : ℤ} {q n : ℕ}
    (hq : VisibleGlueOn W x2 q) (hn : n ≤ W.length) (hqn : q + 1 < n) :
    VisibleGlueOn (W.take n) x2 q := by
  have hlen : (W.take n).length = n := by simp [Nat.min_eq_left hn]
  have hm : mid2 (W.take n) q = mid2 W q := by
    unfold mid2
    rw [ps_take_of_lt W (by omega), ps_take_of_lt W hqn]
  refine ⟨by unfold HasGlue; rw [hlen]; exact hqn, by rw [hm]; exact hq.2.1, ?_⟩
  intro r hr hrq hrx hrlt
  have hrn : r + 1 < n := by unfold HasGlue at hr; rwa [hlen] at hr
  have hrW : HasGlue W r := by unfold HasGlue; omega
  have hrm : mid2 (W.take n) r = mid2 W r := by
    unfold mid2
    rw [ps_take_of_lt W (by omega), ps_take_of_lt W hrn]
  exact hq.2.2 r hrW hrq (by rw [← hrm]; exact hrx) (by rw [← hm, ← hrm]; exact hrlt)

private theorem visibleGlueOn_row_eq {W : List (PTile Label)} {x2 : ℤ} {a b : ℕ}
    (ha : VisibleGlueOn W x2 a) (hb : VisibleGlueOn W x2 b) :
    mid2 W a 1 = mid2 W b 1 := by
  by_cases hab : a = b
  · subst b; rfl
  · have h₁ := ha.2.2 b hb.1 (fun h => hab h.symm) hb.2.1
    have h₂ := hb.2.2 a ha.1 hab ha.2.1
    omega

private theorem lowest_le {W : List (PTile Label)} {x2 : ℤ} {a b : ℕ}
    (ha : VisibleGlueOn W x2 a) (hb : HasGlue W b)
    (hbx : mid2 W b 0 = x2) : mid2 W a 1 ≤ mid2 W b 1 := by
  by_cases hab : a = b
  · subst b; exact le_rfl
  · exact not_lt.mp (ha.2.2 b hb (Ne.symm hab) hbx)

private theorem same_visible_take {S : System 2 Label} {m : ℕ+}
    {W P : List (PTile Label)} (h : SameVisibleGlueOnEll S m W P)
    {n : ℕ} (hn : n ≤ W.length)
    (hbefore : ∀ q, VisibleGlueOn P (ell2 S m) q → q + 1 < n) :
    SameVisibleGlueOnEll S m (W.take n) P := by
  rcases h with ⟨q, hqP, hqW⟩
  exact ⟨q, hqP, visibleGlueOn_take hqW hn (hbefore q hqP)⟩

/-! ## Adding one prescribed tile -/

private theorem isPath_append_one {S : System 2 Label}
    {W : List (PTile Label)} {z : PTile Label}
    (hW : IsPath S W) (hne : W ≠ [])
    (hint : Interacts S (tl W (W.length - 1)) z)
    (hfresh : ∀ a ∈ W, a.1 ≠ z.1) : IsPath S (W ++ [z]) := by
  have hpos : 0 < W.length := List.length_pos_of_ne_nil hne
  constructor
  · intro q hq
    by_cases hqi : q + 1 < W.length
    · simpa [tl_append_left W [z] (show q < W.length by omega),
        tl_append_left W [z] hqi] using hW.1 q hqi
    · have hqeq : q = W.length - 1 := by simp at hq; omega
      subst q
      rw [tl_append_left W [z] (show W.length - 1 < W.length by omega),
        show W.length - 1 + 1 = W.length + 0 by omega, tl_append_right W [z] 0]
      exact hint
  · intro a b ha hb hab
    simp only [List.length_append, List.length_singleton] at ha hb
    by_cases haW : a < W.length
    · by_cases hbW : b < W.length
      · apply hW.2 a b haW hbW
        simpa [ps_append_left W [z] haW, ps_append_left W [z] hbW] using hab
      · have hbEq : b = W.length := by omega
        subst b
        have hmem := tl_mem (W := W) haW
        have hnepos := hfresh (tl W a) hmem
        apply False.elim
        apply hnepos
        rw [ps_append_left W [z] haW, ps_append_last] at hab
        exact hab
    · have haEq : a = W.length := by omega
      subst a
      by_cases hbW : b < W.length
      · have hmem := tl_mem (W := W) hbW
        have hnepos := hfresh (tl W b) hmem
        apply False.elim
        apply hnepos
        rw [ps_append_left W [z] hbW, ps_append_last] at hab
        exact hab.symm
      · omega

private theorem grows_append_one {S : System 2 Label} {α : S.State}
    {W : List (PTile Label)} {z : PTile Label}
    (hW : GrowsFrom S α W)
    (hint : Interacts S (tl W (W.length - 1)) z)
    (hzvac : α.1 z.1 = none)
    (hfresh : ∀ a ∈ W, a.1 ≠ z.1)
    (hinv : z.2 ∈ S.tileSet) : GrowsFrom S α (W ++ [z]) := by
  rcases hW with ⟨hpath, hne, hvac, hanchor, htiles⟩
  refine ⟨isPath_append_one hpath hne hint hfresh, by simp [hne], ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hvac a ha
    · rw [List.mem_singleton] at ha
      subst ha
      exact hzvac
  · rcases hanchor with ⟨q, t, hq, hi⟩
    refine ⟨q, t, hq, ?_⟩
    have h0 : tl (W ++ [z]) 0 = tl W 0 :=
      tl_append_left W [z] (List.length_pos_of_ne_nil hne)
    rwa [h0]
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact htiles a ha
    · rw [List.mem_singleton] at ha
      subst ha
      exact hinv

private theorem contact_of_not_grows' {S : System 2 Label}
    {W : List (PTile Label)} {z : PTile Label}
    (hW : GrowsFrom S S.seedState W)
    (hint : Interacts S (tl W (W.length - 1)) z)
    (hinv : z.2 ∈ S.tileSet)
    (hbad : ¬ GrowsFrom S S.seedState (W ++ [z])) :
    S.seed z.1 ≠ none ∨ ∃ a ∈ W, a.1 = z.1 := by
  by_cases hs : S.seed z.1 = none
  · by_cases hf : ∃ a ∈ W, a.1 = z.1
    · exact Or.inr hf
    · exfalso
      exact hbad (grows_append_one hW hint hs
        (fun a ha hpos => hf ⟨a, ha, hpos⟩) hinv)
  · exact Or.inl hs

private theorem glue_eq_of_path {S : System 2 Label} {W : List (PTile Label)}
    (hW : IsPath S W) {a b : ℕ}
    (ha : HasGlue W a) (hb : HasGlue W b)
    (h0 : mid2 W a 0 = mid2 W b 0)
    (h1 : mid2 W a 1 = mid2 W b 1) : a = b := by
  have he : midP (ps W a) (ps W (a + 1)) =
      midP (ps W b) (ps W (b + 1)) := by
    rw [midP_eq_iff_mid2, midP_eq_iff_mid2, h0, h1]
  rcases midP_inj (nbr_of_isPath hW ha) (nbr_of_isPath hW hb) he with
      h | h
  · exact hW.2 a b (by unfold HasGlue at ha; omega)
      (by unfold HasGlue at hb; omega) h.1
  · have h₁ := hW.2 a (b + 1) (by unfold HasGlue at ha; omega)
      (by unfold HasGlue at hb; omega) h.1
    have h₂ := hW.2 (a + 1) b (by unfold HasGlue at ha; omega)
      (by unfold HasGlue at hb; omega) h.2
    omega

private theorem mid2_head_append (P R : List (PTile Label)) {k v : ℕ}
    (hk : k + 1 ≤ P.length) (hv : v < k) :
    mid2 (P.take (k + 1) ++ R) v = mid2 P v := by
  have hl : (P.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left hk]
  unfold mid2
  rw [ps_append_left _ _ (by omega : v < (P.take (k + 1)).length),
    ps_append_left _ _ (by omega : v + 1 < (P.take (k + 1)).length),
    ps_take_of_lt P (by omega), ps_take_of_lt P (by omega)]

private theorem lower_last_of_same_failure {S : System 2 Label} {m : ℕ+}
    {P W : List (PTile Label)} {z : PTile Label}
    (hW : GrowsFrom S S.seedState W)
    (hWz : GrowsFrom S S.seedState (W ++ [z]))
    (hsame : SameVisibleGlueOnEll S m W P)
    (hpre : ∀ v, VisibleGlueOn P (ell2 S m) v → mid2 W v = mid2 P v)
    (hnsame : ¬ SameVisibleGlueOnEll S m (W ++ [z]) P) :
    mid2 (W ++ [z]) (W.length - 1) 0 = ell2 S m ∧
      ∀ q, HasGlue P q → mid2 P q 0 = ell2 S m →
        mid2 (W ++ [z]) (W.length - 1) 1 < mid2 P q 1 := by
  rcases hsame with ⟨v, hvP, hvW⟩
  have hlen : 0 < W.length := List.length_pos_of_ne_nil hW.2.1
  have hvlen : v + 1 < W.length := hvW.1
  have hmOld : mid2 (W ++ [z]) v = mid2 W v := by
    unfold mid2
    rw [ps_append_left W [z] (by omega), ps_append_left W [z] hvlen]
  have hhide :
      mid2 (W ++ [z]) (W.length - 1) 0 = ell2 S m ∧
      mid2 (W ++ [z]) (W.length - 1) 1 ≤ mid2 W v 1 := by
    by_contra hno
    apply hnsame
    refine ⟨v, hvP, ?_⟩
    refine ⟨by unfold HasGlue; simp; omega, by rw [hmOld]; exact hvW.2.1, ?_⟩
    intro q hq hqv hqx hqy
    have hqbd : q < W.length := by unfold HasGlue at hq; simp at hq; omega
    by_cases hqold : q + 1 < W.length
    · have hmq : mid2 (W ++ [z]) q = mid2 W q := by
        unfold mid2
        rw [ps_append_left W [z] (by omega), ps_append_left W [z] hqold]
      have hqx' : mid2 W q 0 = ell2 S m := by rw [← congrFun hmq 0]; exact hqx
      have hqy' : mid2 W q 1 < mid2 W v 1 := by
        have e := congrFun hmq 1
        first
          | (rw [← e]; exact hqy)
          | (rw [← e, ← congrFun hmOld 1]; exact hqy)
      exact hvW.2.2 q hqold hqv hqx' hqy'
    · have hqeq : q = W.length - 1 := by omega
      subst q
      first
        | exact hno ⟨hqx, le_of_lt hqy⟩
        | exact hno ⟨hqx, by rw [← congrFun hmOld 1]; exact le_of_lt hqy⟩
  have hstrict :
      mid2 (W ++ [z]) (W.length - 1) 1 < mid2 W v 1 := by
    rcases lt_or_eq_of_le hhide.2 with h | h
    · exact h
    · have heq := glue_eq_of_path hWz.1
        (a := W.length - 1) (b := v)
        (by unfold HasGlue; simp; omega)
        (by unfold HasGlue; simp; omega)
        (by rw [hhide.1, hmOld]; exact hvW.2.1.symm)
        (by rw [h, hmOld])
      omega
  refine ⟨hhide.1, ?_⟩
  intro q hq hqx
  have hlow := lowest_le hvP hq hqx
  have hWP := congrFun (hpre v hvP) 1
  exact lt_of_lt_of_le (lt_of_lt_of_eq hstrict hWP) hlow

private theorem first_failure {p : ℕ → Prop} {n : ℕ} (hbad : ¬ p n) :
    ∃ r, r ≤ n ∧ ¬ p r ∧ ∀ q, q < r → p q := by
  classical
  have hex : ∃ r, r ≤ n ∧ ¬ p r := ⟨n, le_rfl, hbad⟩
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  refine ⟨r, hr.1, hr.2, ?_⟩
  intro q hqr
  by_contra hnq
  exact (Nat.find_min hex hqr) ⟨by omega, hnq⟩

/-! ## Zone arithmetic and source tiles -/

/-- A displacement of horizontal magnitude at least `3m` cannot keep two points of
height at least `2m` inside the width-`3m` vertical arm. -/
private theorem zone_shift_out (m : ℕ+) (N : ℕ) (c w : Pos)
    (hc : c ∈ simulationZone m N)
    (hc2 : 2 * (m : ℤ) ≤ c 1)
    (hcw2 : 2 * (m : ℤ) ≤ (c + w) 1)
    (hw : 3 * (m : ℤ) ≤ |w 0|) :
    c + w ∉ simulationZone m N := by
  intro hcw
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  simp only [simulationZone, Set.mem_setOf_eq, Pi.add_apply] at hc hcw
  simp only [Pi.add_apply] at hcw2
  have e3 : ((N : ℤ) + 3) * m = (N : ℤ) * m + 3 * m := by ring
  have e2 : ((N : ℤ) + 2) * m = (N : ℤ) * m + 2 * m := by ring
  have hcC : (N : ℤ) * m ≤ c 0 ∧
      c 0 ≤ ((N : ℤ) + 3) * m - 1 := by
    rcases hc with hA | hB | hC
    · omega
    · omega
    · exact ⟨hC.1, hC.2.1⟩
  have hcwC : (N : ℤ) * m ≤ c 0 + w 0 ∧
      c 0 + w 0 ≤ ((N : ℤ) + 3) * m - 1 := by
    rcases hcw with hA | hB | hC
    · omega
    · omega
    · exact ⟨hC.1, hC.2.1⟩
  by_cases h0 : 0 ≤ w 0
  · rw [abs_of_nonneg h0] at hw
    omega
  · have h0' : w 0 ≤ 0 := le_of_not_ge h0
    rw [abs_of_nonpos h0'] at hw
    omega

private theorem pair_dx {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (h : Lemma58Pair S m P s i j) :
    3 * (m : ℤ) ≤ |(ps P j - ps P i) 0| := by
  rcases h with ⟨hij, hj, hv, hgeom, hi, hjv, hs, hdy⟩
  have hj : j + 1 < P.length := hj
  simp only [Pi.sub_apply]
  cases s with
  | plus =>
      simp only at hgeom
      have hnonneg : 0 ≤ ps P j 0 - ps P i 0 := by omega
      rw [abs_of_nonneg hnonneg]
      exact hgeom.2
  | minus =>
      simp only at hgeom
      have hnonpos : ps P j 0 - ps P i 0 ≤ 0 := by omega
      rw [abs_of_nonpos hnonpos]
      simpa [sub_eq_add_neg, add_comm] using hgeom.2

private theorem pair_dy {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (h : Lemma58Pair S m P s i j) :
    |(ps P j - ps P i) 1| ≤ 3 * (m : ℤ) := by
  rcases h with ⟨_, _, _, _, _, _, _, hdy⟩
  simpa [Pi.sub_apply] using hdy

private theorem zone_of_growing_mem_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) : a.1 ∈ simulationZone m N := by
  obtain ⟨β, hβ, hplaced⟩ :=
    GrowsProduced.growsFrom_seed_producible S htemp hW
  apply hEP.zone_mem β hβ
  show β.1 a.1 ≠ none
  rw [hplaced a ha]
  exact Option.some_ne_none _

private theorem zone_of_growing_mem.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) : a.1 ∈ simulationZone m N := by
  exact zone_of_growing_mem_without_threshold S htemp N m hEP hW ha

private theorem translate_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) (w : Pos)
    (hsrc : 2 * (m : ℤ) ≤ a.1 1)
    (hdst : 2 * (m : ℤ) ≤ (a.1 + w) 1)
    (hw : 3 * (m : ℤ) ≤ |w 0|) :
    (trT w a).1 ∉ simulationZone m N := by
  change a.1 + w ∉ simulationZone m N
  exact zone_shift_out m N a.1 w
    (zone_of_growing_mem_without_threshold S htemp N m hEP hW ha) hsrc hdst hw

private theorem translate_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) (w : Pos)
    (hsrc : 2 * (m : ℤ) ≤ a.1 1)
    (hdst : 2 * (m : ℤ) ≤ (a.1 + w) 1)
    (hw : 3 * (m : ℤ) ≤ |w 0|) :
    (trT w a).1 ∉ simulationZone m N := by
  exact translate_outside_without_threshold S htemp N m hEP hW ha w hsrc hdst hw

/-! ## Pair/order facts and the P4 data -/

private theorem pair_ord {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (h : Lemma58Pair S m P s i j) : VIS.Side.lt s (ps P i 0) (ps P j 0) := by
  rcases h with ⟨_, _, _, hgeom, _, _, _, _⟩
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  cases s <;> simp only [VIS.Side.lt] at hgeom ⊢ <;> omega

private theorem output_x {P : List (PTile Label)} {q : ℕ} {s : Side}
    (h : OutputDir P q s.dir) :
    ps P (q + 1) 0 = ps P q 0 +
      (match s with | .plus => 1 | .minus => -1) := by
  have h0 := congrFun h.2 0
  cases s <;> simp only [Side.dir, east_step_zero, west_step_zero,
    Position.translate_apply] at h0 ⊢ <;> omega

private theorem visible_col_before_j {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j q : ℕ}
    (hpair : Lemma58Pair S m P s i j)
    (hq : VisibleGlueOn P (ell2 S m) q)
    (hdir : OutputDir P q s.dir) : VIS.Side.lt s (ps P q 0) (ps P j 0) := by
  rcases hpair with ⟨hij, hj, hqbefore, hgeom, hi, hjv, hs, hdy⟩
  have hj : j + 1 < P.length := hj
  have hx := output_x hdir
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hm : mid2 P q 0 = ps P q 0 + ps P (q + 1) 0 := rfl
  cases s with
  | plus =>
      simp only [VIS.Side.lt] at ⊢
      simp only at hgeom hx
      rw [hq.2.1] at hm
      omega
  | minus =>
      simp only [VIS.Side.lt] at ⊢
      simp only at hgeom hx
      rw [hq.2.1] at hm
      omega

private theorem ell2_isOdd (S : System 2 Label) (m : ℕ+) : Odd (ell2 S m) := by
  refine ⟨(S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1, ?_⟩
  unfold ell2
  ring

private theorem make_pumpPrefix {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (hP : HSuccessful S m P) (hpair : Lemma58Pair S m P s i j)
    (hn : j + 2 ≤ n)
    (hsimple : ∀ u v, u < n → v < n →
      (pumpW P i j u).1 = (pumpW P i j v).1 → u = v) :
    VIS.PumpPrefix S P s i j n := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hs, hdy⟩
  have hj : j + 1 < P.length := hj
  exact ⟨hP.1.1, hij, hj, hi, hjv, pair_ord
    ⟨hij, hj, hbefore, hgeom, hi, hjv, hs, hdy⟩, hn, hsimple⟩

private theorem make_P4Data {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (hP : HSuccessful S m P) (hvis : VisibleOnEllIn S m P s)
    (hpair : Lemma58Pair S m P s i j)
    (hn : j + 2 ≤ n)
    (hgrows : GrowsFrom S S.seedState (pumpL P i j n))
    (hlow : ∀ t, t < n → (pumpW P i j t).1 1 < hHeight m)
    (hinv : (pumpW P i j n).2 ∈ S.tileSet)
    (hstop : S.seed (pumpW P i j n).1 ≠ none ∨
      ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1)
    (hsimple : ∀ u v, u < n → v < n →
      (pumpW P i j u).1 = (pumpW P i j v).1 → u = v) :
    LeafP4.P4Data S m P s i j n := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩
  have hj : j + 1 < P.length := hj
  have hpp := make_pumpPrefix hP
    ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩ hn hsimple
  rcases hvis with ⟨q, hq, hqdir⟩
  have hqj : q < j := lt_trans (hbefore q hq) hij
  have hsame : SameVisibleGlueOnEll S m (pumpL P i j n) P := by
    refine ⟨q, hq, VIS.lowest_preserved hpp (ell2_isOdd S m) hq hqdir hqj ?_⟩
    exact visible_col_before_j
      ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩ hq hqdir
  exact
  { hP := hP
    hvis := ⟨q, hq, hqdir⟩
    pair := ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩
    hn := hn
    grows := hgrows
    low := hlow
    chain := pump_chain hP.1.1 hij hj hi.2 hjv.2 hglue
    inv := hinv
    stop := hstop
    simple := hsimple
    visI := VIS.visible_i hpp
    visJ := VIS.visible_j hpp
    same := hsame }

private theorem take_len (P : List (PTile Label)) {k : ℕ} (hk : k ≤ P.length) :
    (P.take k).length = k := by
  simp [Nat.min_eq_left hk]

private theorem ps_head_left (P R : List (PTile Label)) {k q : ℕ}
    (hk : k ≤ P.length) (hq : q < k) : ps (P.take k ++ R) q = ps P q := by
  rw [ps_append_left _ _ (by rw [take_len P hk]; exact hq), ps_take_of_lt P hq]

private theorem ps_head_right (P R : List (PTile Label)) {k : ℕ}
    (hk : k ≤ P.length) (q : ℕ) : ps (P.take k ++ R) (k + q) = ps R q := by
  have := ps_append_right (P.take k) R q
  rwa [take_len P hk] at this

private theorem tl_A_pump {A P : List (PTile Label)} {i j : ℕ}
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) {q : ℕ} (hq : q < j + 2) :
    tl A q = pumpW P i j q := by
  have h1 : tl (A.take (j + 2)) q = tl A q := tl_take_of_lt A hq
  rw [← h1, hagree]
  exact tl_pumpL P hq

private theorem output_diff {P : List (PTile Label)} {q q' : ℕ} {e : Direction 2}
    (h : OutputDir P q e) (h' : OutputDir P q' e) :
    ps P (q + 1) - ps P q = ps P (q' + 1) - ps P q' := by
  funext d
  have h1 := congrFun h.2 d
  have h2 := congrFun h'.2 d
  simp only [Position.translate_apply] at h1 h2
  simp only [Pi.sub_apply]
  omega

private theorem agreeA_of_memFam4 {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j n : ℕ}
    (hA : LeafP9.Fam4 S m P s i j n A) :
    A.take (j + 2) = pumpL P i j (j + 2) := by
  rcases hA with ⟨_, r, hjr, hrn, hrA, hagree, _, _, _⟩
  calc
    A.take (j + 2) = (A.take (r + 1)).take (j + 2) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    _ = ((pumpL P i j (n + 1)).take (r + 1)).take (j + 2) := by rw [hagree]
    _ = (pumpL P i j (n + 1)).take (j + 2) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    _ = pumpL P i j (j + 2) := by
      simp only [pumpL, ← List.map_take, List.take_range,
        Nat.min_eq_left (by omega : j + 2 ≤ n + 1)]

/-! ## The backward search -/

private def BackGood (S : System 2 Label) (m : ℕ+)
    (P A : List (PTile Label)) (i j q : ℕ) : Prop :=
  GrowsFrom S S.seedState
      (P.take (i + 1) ++ (LeafP8.back P A i j).take q) ∧
    SameVisibleGlueOnEll S m
      (P.take (i + 1) ++ (LeafP8.back P A i j).take q) P

private theorem back_length (P A : List (PTile Label)) (i j : ℕ) :
    (LeafP8.back P A i j).length = A.length - (j + 1) := by
  simp [LeafP8.back]

private theorem tl_back {P A : List (PTile Label)} {i j q : ℕ}
    (hq : q < (LeafP8.back P A i j).length) :
    tl (LeafP8.back P A i j) q =
      trT (ps P i - ps P j) (tl A (j + 1 + q)) := by
  unfold LeafP8.back at hq ⊢
  have hq' : q < (A.drop (j + 1)).length := by simpa using hq
  rw [tl_map_of_lt _ _ hq', tl_drop]

private theorem back_head_tile {P A : List (PTile Label)} {i j : ℕ}
    (hij : i < j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) :
    tl (LeafP8.back P A i j) 0 = tl P (i + 1) := by
  have hA : tl A (j + 1) = pumpW P i j (j + 1) :=
    tl_A_pump hagree (by omega)
  have hp := pumpW_period P hij (t := i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega,
    pumpW_of_le P hij (show i + 1 ≤ j by omega)] at hp
  have hlen : 0 < (LeafP8.back P A i j).length := by
    rw [back_length]
    have := congrArg List.length hagree
    simp [pumpL_length] at this
    omega
  rw [tl_back hlen, hA, hp, trT_trT]
  have hv : delta P i j + (ps P i - ps P j) = 0 := by
    funext d
    simp [delta]
  rw [hv, trT_zero]

private theorem back_one_word {P A : List (PTile Label)} {i j : ℕ}
    (hij : i < j) (hj : j + 1 < P.length)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) :
    P.take (i + 1) ++ (LeafP8.back P A i j).take 1 = P.take (i + 2) := by
  have hback : 0 < (LeafP8.back P A i j).length := by
    rw [back_length]
    have hlen := congrArg List.length hagree
    simp [pumpL_length] at hlen
    omega
  have hone : (LeafP8.back P A i j).take 1 =
      [tl (LeafP8.back P A i j) 0] := by
    simpa using take_succ_tl (LeafP8.back P A i j) hback
  rw [hone, back_head_tile hij hagree]
  have hi : i + 1 < P.length := by omega
  symm
  simpa [Nat.add_assoc] using take_succ_tl P hi

private theorem back_good_zero {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j : ℕ}
    (hP : HSuccessful S m P) (hvis : VisibleOnEllIn S m P s)
    (hpair : Lemma58Pair S m P s i j) : BackGood S m P A i j 0 := by
  rcases hvis with ⟨q, hq, hqdir⟩
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hiP : i + 1 ≤ P.length := by omega
  have hgrow : GrowsFrom S S.seedState (P.take (i + 1)) :=
    grows_take hP.1 (by omega) hiP
  have hqprefix : VisibleGlueOn (P.take (i + 1)) (ell2 S m) q :=
    visibleGlueOn_take hq hiP (by have := hbefore q hq; omega)
  simpa [BackGood] using And.intro hgrow ⟨q, hq, hqprefix⟩

private theorem back_good_one {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j : ℕ}
    (hP : HSuccessful S m P) (hvis : VisibleOnEllIn S m P s)
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) :
    BackGood S m P A i j 1 := by
  rcases hvis with ⟨q, hq, hqdir⟩
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hiP : i + 2 ≤ P.length := by omega
  have hword := back_one_word hij hj hagree
  have hgrow := grows_take hP.1 (n := i + 2) (by omega) hiP
  have hqprefix := visibleGlueOn_take hq hiP
    (by have := hbefore q hq; omega)
  rw [BackGood, hword]
  exact ⟨hgrow, ⟨q, hq, hqprefix⟩⟩

private theorem choose_back_cut {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {i j : ℕ}
    (h0 : BackGood S m P A i j 0)
    (h1 : BackGood S m P A i j 1)
    (hfull : ¬ BackGood S m P A i j (LeafP8.back P A i j).length) :
    ∃ L, 1 ≤ L ∧ L + 1 ≤ (LeafP8.back P A i j).length ∧
      BackGood S m P A i j L ∧ ¬ BackGood S m P A i j (L + 1) := by
  obtain ⟨r, hrlen, hrbad, hrmin⟩ := first_failure hfull
  have hr2 : 2 ≤ r := by
    by_contra h
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · exact hrbad h0
    · exact hrbad h1
  refine ⟨r - 1, by omega, by omega, hrmin (r - 1) (by omega), ?_⟩
  simpa [show r - 1 + 1 = r by omega] using hrbad

/-- Visibility of the retained cut glue under the backward translation. -/
private theorem back_visible_i {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j L : ℕ}
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hvisA : Visible A j) (hL1 : 1 ≤ L)
    (hL : L ≤ (LeafP8.back P A i j).length) :
    Visible (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hiP : i + 1 < P.length := by omega
  have hiP' : i + 1 ≤ P.length := by omega
  have hhead := back_head_tile hij hagree
  have hbacklen : ((LeafP8.back P A i j).take L).length = L := by
    simp [Nat.min_eq_left hL]
  have hAj : tl A j = tl P j := by
    rw [tl_A_pump hagree (by omega), pumpW_of_le P hij le_rfl]
  have hAj1 : ps A (j + 1) = ps P (j + 1) := by
    have h := congrArg Prod.fst (tl_A_pump hagree (show j + 1 < j + 2 by omega))
    exact h.trans (pump_succ_pos hij hi.2 hjv.2)
  have hpi : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i = ps P i :=
    ps_head_left P _ hiP' (by omega)
  have hps : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1) =
      ps P (i + 1) := by
    have h := ps_head_right P ((LeafP8.back P A i j).take L) hiP' 0
    rw [Nat.add_zero] at h
    rw [h, ps_take_of_lt _ (show 0 < L by omega)]
    exact congrArg Prod.fst hhead
  refine ⟨?_, ?_, ?_⟩
  · change i + 1 < (P.take (i + 1) ++ (LeafP8.back P A i j).take L).length
    rw [List.length_append, take_len P hiP', hbacklen]
    omega
  · rw [hpi, hps]
    exact hi.1.2.1
  · intro q hq hqi hhide
    have hqbd : q + 1 < i + 1 + L := by
      change q + 1 < (P.take (i + 1) ++ (LeafP8.back P A i j).take L).length at hq
      rw [List.length_append, take_len P hiP', hbacklen] at hq
      exact hq
    by_cases hqpre : q < i
    · have hmq : mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) q = mid2 P q :=
        mid2_head_append P _ hiP' hqpre
      have hmi : mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i = mid2 P i := by
        unfold mid2
        rw [hpi, hps]
      exact hi.1.2.2 q (by unfold HasGlue; omega) (by omega)
        (by rw [← hmq, ← hmi]; exact hhide)
    · have hiq : i < q := by omega
      obtain ⟨t, rfl⟩ : ∃ t, q = i + 1 + t := ⟨q - (i + 1), by omega⟩
      have ht : t + 1 < L := by omega
      have htback : t + 1 < (LeafP8.back P A i j).length := by omega
      have hs0 := tl_back (P := P) (A := A) (i := i) (j := j) (q := t) (by omega)
      have hs1 := tl_back (P := P) (A := A) (i := i) (j := j) (q := t + 1) htback
      have e0 : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1 + t) =
          ps A (j + 1 + t) + (ps P i - ps P j) := by
        rw [ps_head_right P _ hiP', ps_take_of_lt _ (show t < L by omega)]
        exact congrArg Prod.fst hs0
      have e1 : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1 + t + 1) =
          ps A (j + 1 + t + 1) + (ps P i - ps P j) := by
        have h := ps_head_right P ((LeafP8.back P A i j).take L) hiP' (t + 1)
        refine h.trans ?_
        rw [ps_take_of_lt _ ht]
        exact congrArg Prod.fst hs1
      have hmidShift :
          mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1 + t) =
            mid2 A (j + 1 + t) +
              ((ps P i - ps P j) + (ps P i - ps P j)) := by
        unfold mid2
        rw [e0, e1]
        abel
      have hdiff := output_diff hi.2 hjv.2
      have hcutShift :
          mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i =
            mid2 A j + ((ps P i - ps P j) + (ps P i - ps P j)) := by
        unfold mid2
        rw [hpi, hps, show ps A j = ps P j from congrArg Prod.fst hAj, hAj1]
        funext d
        have hd := congrFun hdiff d
        simp only [Pi.add_apply, Pi.sub_apply] at hd ⊢
        omega
      have hsrc : HasGlue A (j + 1 + t) := by
        unfold HasGlue
        rw [back_length] at htback
        omega
      have hsrcne : j + 1 + t ≠ j := by omega
      apply hvisA.2.2 (j + 1 + t) hsrc hsrcne
      constructor
      · have h0 := hhide.1
        rw [hmidShift, hcutShift] at h0
        simp only [Pi.add_apply] at h0
        omega
      · have h1 := hhide.2
        rw [hmidShift, hcutShift] at h1
        simp only [Pi.add_apply] at h1
        omega

private theorem back_stop {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {i j L : ℕ}
    (hA : HSuccessful S m A)
    (hiP : i + 1 ≤ P.length)
    (hvlt : ∀ v, VisibleGlueOn P (ell2 S m) v → v < i)
    (hL1 : 1 ≤ L) (hL : L + 1 ≤ (LeafP8.back P A i j).length)
    (hgood : BackGood S m P A i j L)
    (hbad : ¬ BackGood S m P A i j (L + 1)) :
    (S.seed (tl (LeafP8.back P A i j) L).1 ≠ none ∨
        ∃ a ∈ P.take (i + 1) ++ (LeafP8.back P A i j).take L,
          a.1 = (tl (LeafP8.back P A i j) L).1) ∨
      (mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take (L + 1))
          (i + L) 0 = ell2 S m ∧
        ∀ q, HasGlue P q → mid2 P q 0 = ell2 S m →
          mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take (L + 1))
            (i + L) 1 < mid2 P q 1) := by
  let W := P.take (i + 1) ++ (LeafP8.back P A i j).take L
  let z := tl (LeafP8.back P A i j) L
  have htake := take_succ_tl (LeafP8.back P A i j) (show L < _ by omega)
  have hWz : P.take (i + 1) ++ (LeafP8.back P A i j).take (L + 1) = W ++ [z] := by
    simp only [W, z]
    rw [htake, List.append_assoc]
  have hsrc0 := tl_back (P := P) (A := A) (i := i) (j := j)
    (q := L - 1) (show L - 1 < _ by omega)
  have hsrc1 := tl_back (P := P) (A := A) (i := i) (j := j)
    (q := L) (show L < _ by omega)
  have hbl := hL
  rw [back_length] at hbl
  have hIntA := hA.1.1.1 (j + 1 + (L - 1)) (by omega)
  rw [show j + 1 + (L - 1) + 1 = j + 1 + L by omega] at hIntA
  have hplen : (P.take (i + 1)).length = i + 1 := take_len P hiP
  have hblen : ((LeafP8.back P A i j).take L).length = L := by
    simp [Nat.min_eq_left (by omega : L ≤ (LeafP8.back P A i j).length)]
  have hWlen : W.length = i + 1 + L := by
    simp only [W, List.length_append, hplen, hblen]
  have hInt : Interacts S (tl W (W.length - 1)) z := by
    have hlast : tl W (W.length - 1) = tl (LeafP8.back P A i j) (L - 1) := by
      simp only [W]
      rw [show (P.take (i + 1) ++ (LeafP8.back P A i j).take L).length - 1 =
          (P.take (i + 1)).length + (L - 1) by
        rw [List.length_append, hplen, hblen]; omega,
        tl_append_right, tl_take_of_lt _ (by omega)]
    rw [hlast, hsrc0]
    change Interacts S _ (tl (LeafP8.back P A i j) L)
    rw [hsrc1]
    exact interacts_translate (ps P i - ps P j) hIntA
  have hInv : z.2 ∈ S.tileSet := by
    change (tl (LeafP8.back P A i j) L).2 ∈ S.tileSet
    rw [hsrc1]
    have hmem : tl A (j + 1 + L) ∈ A := tl_mem (by omega)
    have h := hA.1.2.2.2.2 (tl A (j + 1 + L)) hmem
    exact h
  rw [hWz]
  by_cases hg : GrowsFrom S S.seedState (W ++ [z])
  · have hns : ¬ SameVisibleGlueOnEll S m (W ++ [z]) P := by
      intro hs
      apply hbad
      refine ⟨?_, ?_⟩
      · rw [hWz]; exact hg
      · rw [hWz]; exact hs
    have hlower := lower_last_of_same_failure hgood.1 hg hgood.2
      (fun v hv => mid2_head_append P _ hiP (hvlt v hv)) hns
    right
    rw [show i + L = W.length - 1 by omega]
    exact hlower
  · left
    exact contact_of_not_grows' hgood.1 hInt hInv hg

private theorem back_high_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A : List (PTile Label)} {s : Side} {i j L : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hA : HSuccessful S m A)
    (hpair : Lemma58Pair S m P s i j)
    (hgrows : GrowsFrom S S.seedState
      (P.take (i + 1) ++ (LeafP8.back P A i j).take L))
    (hhigh : ∃ a ∈ P.take (i + 1) ++ (LeafP8.back P A i j).take L,
      hHeight m ≤ a.1 1) : Outside S m N := by
  rcases hhigh with ⟨a, ha, hah⟩
  refine ⟨P.take (i + 1) ++ (LeafP8.back P A i j).take L, hgrows,
    a, ha, ?_⟩
  have hij : i < j := hpair.1
  have hjP : j + 1 < P.length := hpair.2.1
  rcases List.mem_append.mp ha with haP | haB
  · exfalso
    obtain ⟨q, hq, hqa⟩ := exists_tl_of_mem haP
    have hqi : q < i + 1 := lt_of_lt_of_le hq (List.length_take_le _ _)
    have hqP : q < P.length := lt_of_lt_of_le hq (List.length_take_le' _ _)
    rw [tl_take_of_lt P hqi] at hqa
    have hle := F9.height_le S m hbelow hP q hqP
    have hne : ps P q 1 ≠ hHeight m := by
      intro heq
      have := (hP.2 q hqP).1 heq
      omega
    have hay : a.1 1 = ps P q 1 := by rw [← hqa]; rfl
    omega
  · have haBack : a ∈ LeafP8.back P A i j := List.mem_of_mem_take haB
    obtain ⟨t, ht, hta⟩ := exists_tl_of_mem haBack
    have hsbound : j + 1 + t < A.length := by
      rw [back_length] at ht
      omega
    have htb := tl_back (P := P) (A := A) (i := i) (j := j) ht
    have hat : a = trT (ps P i - ps P j) (tl A (j + 1 + t)) := by
      rw [← hta, htb]
    have hsrcMem : tl A (j + 1 + t) ∈ A := tl_mem hsbound
    have hdy := pair_dy hpair
    have hdx := pair_dx hpair
    have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
    have hbd := abs_le.mp hdy
    simp only [Pi.sub_apply] at hbd
    have hah' : 10 * (m : ℤ) ≤ a.1 1 := by
      unfold hHeight at hah
      exact hah
    have hay : a.1 1 = (tl A (j + 1 + t)).1 1 + (ps P i 1 - ps P j 1) := by
      rw [hat]; rfl
    have hsrcY : 2 * (m : ℤ) ≤ (tl A (j + 1 + t)).1 1 := by
      have := hbd.1
      omega
    have hdstY : 2 * (m : ℤ) ≤
        ((tl A (j + 1 + t)).1 + (ps P i - ps P j)) 1 := by
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    have hdx' : 3 * (m : ℤ) ≤ |(ps P i - ps P j) 0| := by
      simpa [abs_sub_comm, Pi.sub_apply] using hdx
    have hout := translate_outside_without_threshold S htemp N m hEP hA.1
      hsrcMem (ps P i - ps P j) hsrcY hdstY hdx'
    rw [hat]
    exact hout

private theorem back_high_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A : List (PTile Label)} {s : Side} {i j L : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hA : HSuccessful S m A)
    (hpair : Lemma58Pair S m P s i j)
    (hgrows : GrowsFrom S S.seedState
      (P.take (i + 1) ++ (LeafP8.back P A i j).take L))
    (hhigh : ∃ a ∈ P.take (i + 1) ++ (LeafP8.back P A i j).take L,
      hHeight m ≤ a.1 1) : Outside S m N := by
  exact back_high_outside_without_threshold S htemp N m hEP hbelow hP hA hpair hgrows hhigh

private theorem back_full_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A : List (PTile Label)} {s : Side} {i j : ℕ}
    (hA : HSuccessful S m A) (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hgrows : GrowsFrom S S.seedState
      (P.take (i + 1) ++ LeafP8.back P A i j)) : Outside S m N := by
  have hAl : j + 2 ≤ A.length := by
    have := congrArg List.length hagree
    simp [pumpL_length] at this
    omega
  have hbl : 0 < (LeafP8.back P A i j).length := by
    rw [back_length]; omega
  have ht : (LeafP8.back P A i j).length - 1 < (LeafP8.back P A i j).length := by
    omega
  have hsrc : j + 1 + ((LeafP8.back P A i j).length - 1) = A.length - 1 := by
    rw [back_length]; omega
  have htb := tl_back (P := P) (A := A) (i := i) (j := j) ht
  rw [hsrc] at htb
  have hamem : tl (LeafP8.back P A i j) ((LeafP8.back P A i j).length - 1) ∈
      P.take (i + 1) ++ LeafP8.back P A i j :=
    List.mem_append_right _ (tl_mem ht)
  refine ⟨P.take (i + 1) ++ LeafP8.back P A i j, hgrows,
    tl (LeafP8.back P A i j) ((LeafP8.back P A i j).length - 1), hamem, ?_⟩
  have hsrcMem : tl A (A.length - 1) ∈ A := tl_mem (by omega)
  have hsrcY : ps A (A.length - 1) 1 = hHeight m :=
    (hA.2 (A.length - 1) (by omega)).2 (by omega)
  have hdy := pair_dy hpair
  have hdx := pair_dx hpair
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hbd := abs_le.mp hdy
  simp only [Pi.sub_apply] at hbd
  have hsrc2 : 2 * (m : ℤ) ≤ (tl A (A.length - 1)).1 1 := by
    change 2 * (m : ℤ) ≤ ps A (A.length - 1) 1
    rw [hsrcY]
    unfold hHeight
    omega
  have hdst2 : 2 * (m : ℤ) ≤
      ((tl A (A.length - 1)).1 + (ps P i - ps P j)) 1 := by
    have e : ((tl A (A.length - 1)).1 + (ps P i - ps P j)) 1 =
        ps A (A.length - 1) 1 + (ps P i 1 - ps P j 1) := rfl
    rw [e, hsrcY]
    unfold hHeight
    omega
  have hdx' : 3 * (m : ℤ) ≤ |(ps P i - ps P j) 0| := by
    simpa [abs_sub_comm, Pi.sub_apply] using hdx
  have hout := translate_outside_without_threshold S htemp N m hEP hA.1
    hsrcMem (ps P i - ps P j) hsrc2 hdst2 hdx'
  rw [htb]
  exact hout

private theorem back_full_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A : List (PTile Label)} {s : Side} {i j : ℕ}
    (hA : HSuccessful S m A) (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hgrows : GrowsFrom S S.seedState
      (P.take (i + 1) ++ LeafP8.back P A i j)) : Outside S m N := by
  exact back_full_outside_without_threshold S htemp N m hEP hA hpair hagree hgrows

/-! ## Refactoring a nonempty P8 family member at its actual turn -/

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

private theorem refactor_turn {S : System 2 Label} {m : ℕ+}
    {P D Rp : List (PTile Label)} {s : Side} {i a : ℕ}
    (hiP : i + 1 ≤ P.length) (ha : a + 2 ≤ D.length)
    (hU : HSuccessful S m
      (P.take (i + 1) ++ D.take (a + 1) ++ Rp))
    (hturn : TurnsFrom S s
      (P.take (i + 1) ++ D.take (a + 1) ++ Rp)
      (P.take (i + 1) ++ D)) :
    ∃ a' Sx, a' + 2 ≤ D.length ∧
      P.take (i + 1) ++ D.take (a + 1) ++ Rp =
        P.take (i + 1) ++ D.take (a' + 1) ++ Sx ∧
      TurnAt S s (P.take (i + 1) ++ D) (i + 1 + a') (tl Sx 0) ∧
      1 ≤ Sx.length := by
  rcases hturn with ⟨r, hrU, hagree, hlocal⟩
  have hplen : (P.take (i + 1)).length = i + 1 := take_len P hiP
  have hbase :
      (P.take (i + 1) ++ D.take (a + 1) ++ Rp).take (i + 1 + a + 1) =
        (P.take (i + 1) ++ D).take (i + 1 + a + 1) := by
    have h := agreed_prefix_of_append_take (P.take (i + 1)) D Rp
        (show a + 1 ≤ D.length by omega)
    rw [hplen] at h
    exact h
  have hrge : i + 1 + a ≤ r := by
    by_contra hlt
    have htile := tl_eq_of_take_eq hbase (show r + 1 < i + 1 + a + 1 by omega)
    cases s with
    | plus =>
        change RightTurnAt S (P.take (i + 1) ++ D) r
          (tl (P.take (i + 1) ++ D.take (a + 1) ++ Rp) (r + 1)) at hlocal
        rcases hlocal with ⟨_, _, _, _, hstrict⟩
        rw [htile] at hstrict
        simpa [ps] using hstrict
    | minus =>
        change LeftTurnAt S (P.take (i + 1) ++ D) r
          (tl (P.take (i + 1) ++ D.take (a + 1) ++ Rp) (r + 1)) at hlocal
        rcases hlocal with ⟨_, _, _, _, hstrict⟩
        rw [htile] at hstrict
        simpa [ps] using hstrict
  have hrRef : r + 1 < (P.take (i + 1) ++ D).length := by
    cases s <;> exact hlocal.2.1
  rw [List.length_append, hplen] at hrRef
  obtain ⟨a', ha'r⟩ : ∃ a', r = i + 1 + a' := ⟨r - (i + 1), by omega⟩
  subst ha'r
  obtain ⟨Sx, hSxdef⟩ : ∃ Sx, Sx = (P.take (i + 1) ++ D.take (a + 1) ++ Rp).drop (i + 1 + a' + 1) :=
    ⟨_, rfl⟩
  have ha' : a' + 2 ≤ D.length := by omega
  have hprefix : (P.take (i + 1) ++ D.take (a + 1) ++ Rp).take (i + 1 + a' + 1) =
      P.take (i + 1) ++ D.take (a' + 1) := by
    rw [hagree]
    have e : i + 1 + a' + 1 = (P.take (i + 1)).length + (a' + 1) := by
      rw [hplen]; omega
    rw [e]
    exact List.take_length_add_append (l₁ := P.take (i + 1)) (l₂ := D) (a' + 1)
  have hdecomp : P.take (i + 1) ++ D.take (a + 1) ++ Rp =
      P.take (i + 1) ++ D.take (a' + 1) ++ Sx := by
    rw [hSxdef, ← hprefix]
    exact (List.take_append_drop _ _).symm
  have hSx : 1 ≤ Sx.length := by
    rw [hSxdef, List.length_drop]
    omega
  have htl : tl Sx 0 = tl (P.take (i + 1) ++ D.take (a + 1) ++ Rp) (i + 1 + a' + 1) := by
    rw [hSxdef, tl_drop]
  refine ⟨a', Sx, ha', hdecomp, ?_, hSx⟩
  rw [htl]
  cases s <;> exact hlocal

/-! ## The forward search -/

private def ForwardGood (S : System 2 Label) (m : ℕ+)
    (P A Sx : List (PTile Label)) (i j L a t : ℕ) : Prop :=
  GrowsFrom S S.seedState
    (P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)) ∧
  SameVisibleGlueOnEll S m
    (P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)) P

private theorem backW_eq_back (P A : List (PTile Label)) (i j : ℕ) :
    LeafP9.backW P A i j = LeafP8.back P A i j := by rfl

private theorem di_eq_branchD (P A : List (PTile Label)) (i j L : ℕ) :
    LeafP9.di P A i j L = LeafP8.branchD P A i j L := by rfl

private theorem eq_of_tl {X Y : List (PTile Label)}
    (hl : X.length = Y.length)
    (ht : ∀ q, q < X.length → tl X q = tl Y q) : X = Y := by
  apply List.ext_getElem hl
  intro q hq hq'
  simpa [tl, List.getD, hq, hq'] using ht q hq

private theorem tl_append_take' {X Y : List (PTile Label)} {r q : ℕ}
    (hq : q < (X ++ Y.take r).length) :
    tl (X ++ Y.take r) q = tl (X ++ Y) q := by
  by_cases hx : q < X.length
  · rw [tl_append_left _ _ hx, tl_append_left _ _ hx]
  · have hx' : X.length ≤ q := by omega
    obtain ⟨u, rfl⟩ : ∃ u, q = X.length + u := ⟨q - X.length, by omega⟩
    have hqr : u < r := by
      simp only [List.length_append, List.length_take] at hq
      omega
    rw [tl_append_right, tl_append_right]
    exact tl_take_of_lt Y hqr

private theorem fwd_di_prefix {P A : List (PTile Label)} {i j L a : ℕ}
    (ha : a + 1 ≤ (LeafP9.di P A i j L).length) :
    LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1)) =
      (A.drop (j + 1)).take (a + 1) := by
  have hdi : (LeafP9.di P A i j L).length ≤ L + 1 := List.length_take_le _ _
  have haL : a + 1 ≤ L + 1 := le_trans ha hdi
  have h1 : (LeafP9.di P A i j L).take (a + 1) =
      (LeafP9.backW P A i j).take (a + 1) := by
    unfold LeafP9.di
    rw [List.take_take, Nat.min_eq_left haL]
  have hv : (ps P i - ps P j) + (ps P j - ps P i) = 0 := by
    funext d
    simp
  unfold LeafP9.fwd
  rw [h1]
  unfold LeafP9.backW
  rw [← List.map_take, List.map_map]
  have hfun : (trT (ps P j - ps P i) ∘ trT (ps P i - ps P j) :
      PTile Label → PTile Label) = id := by
    funext x
    simp only [Function.comp, id]
    rw [trT_trT, hv, trT_zero]
  rw [hfun, List.map_id]

private theorem forward_base_word {P A : List (PTile Label)} {i j L a : ℕ}
    (hij : i < j) (hjP : j + 1 ≤ P.length)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length) :
    P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1)) =
      A.take (j + a + 2) := by
  have hAl : j + 2 ≤ A.length := by
    have := congrArg List.length hagree
    simp [pumpL_length] at this
    omega
  have hPA : P.take (j + 1) = A.take (j + 1) := by
    apply eq_of_tl
    · rw [take_len P hjP, take_len A (by omega)]
    · intro q hq
      rw [take_len P hjP] at hq
      rw [tl_take_of_lt P hq, tl_take_of_lt A hq, tl_A_pump hagree (by omega),
        pumpW_of_le P hij (by omega)]
  rw [fwd_di_prefix (show a + 1 ≤ _ by omega), hPA,
    show j + a + 2 = (j + 1) + (a + 1) by omega]
  exact (List.take_add (l := A) (i := j + 1) (j := a + 1)).symm

private theorem forward_good_zero {S : System 2 Label} {m : ℕ+}
    {P A Sx : List (PTile Label)} {s : Side} {i j L a : ℕ}
    (hA : HSuccessful S m A)
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hsameA : SameVisibleGlueOnEll S m A P)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length) :
    ForwardGood S m P A Sx i j L a 0 := by
  rcases hpair with ⟨hij, hj, hbefore, _⟩
  have hj : j + 1 < P.length := hj
  have hword := forward_base_word (L := L) (a := a) hij (by omega) hagree ha
  have hlenA : j + a + 2 ≤ A.length := by
    have hdl : (LeafP9.di P A i j L).length ≤ (LeafP9.backW P A i j).length :=
      List.length_take_le' _ _
    have hbl : (LeafP9.backW P A i j).length = A.length - (j + 1) := by
      simp [LeafP9.backW]
    omega
  have hg := grows_take hA.1 (n := j + a + 2) (by omega) hlenA
  have hs := same_visible_take hsameA hlenA (by
    intro q hq
    have := hbefore q hq
    omega)
  unfold ForwardGood
  rw [List.take_zero, List.append_nil, hword]
  exact ⟨hg, hs⟩

private theorem choose_forward_cut {S : System 2 Label} {m : ℕ+}
    {P A Sx : List (PTile Label)} {i j L a : ℕ}
    (h0 : ForwardGood S m P A Sx i j L a 0)
    (hfull : ¬ ForwardGood S m P A Sx i j L a Sx.length) :
    ∃ t, t + 1 ≤ Sx.length ∧
      ForwardGood S m P A Sx i j L a t ∧
      ¬ ForwardGood S m P A Sx i j L a (t + 1) := by
  obtain ⟨r, hrlen, hrbad, hrmin⟩ := first_failure hfull
  have hr1 : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    subst r
    exact hrbad h0
  refine ⟨r - 1, by omega, hrmin (r - 1) (by omega), ?_⟩
  simpa [show r - 1 + 1 = r by omega] using hrbad

/-- Translation of the complete P8 member transfers visibility of glue `i` to glue `j`. -/
private theorem forward_visible_j {S : System 2 Label} {m : ℕ+}
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a t : ℕ}
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (hvisU : Visible U i)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length)
    (ht : t ≤ Sx.length) :
    Visible
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)) j := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hjP : j + 1 ≤ P.length := by omega
  have hiP : i + 1 ≤ P.length := by omega
  obtain ⟨X, hXdef⟩ : ∃ X, X = (LeafP9.di P A i j L).take (a + 1) := ⟨_, rfl⟩
  rw [← hXdef] at hUeq ⊢
  have hXlen : X.length = a + 1 := by
    rw [hXdef]
    simp only [List.length_take]
    omega
  have hYlen : (X ++ Sx.take t).length = a + 1 + t := by
    simp only [List.length_append, List.length_take, hXlen]
    omega
  obtain ⟨C, hCdef⟩ : ∃ C, C = P.take (j + 1) ++
      LeafP9.fwd P i j (X ++ Sx.take t) := ⟨_, rfl⟩
  rw [← hCdef]
  have hfl : (LeafP9.fwd P i j (X ++ Sx.take t)).length = a + 1 + t := by
    unfold LeafP9.fwd
    rw [List.length_map, hYlen]
  have hClen : C.length = j + 1 + (a + 1 + t) := by
    rw [hCdef, List.length_append, take_len P hjP, hfl]
  have hUeq' : U = P.take (i + 1) ++ (X ++ Sx) := by
    rw [hUeq, List.append_assoc]
  have hUlen : U.length = i + 1 + (a + 1 + Sx.length) := by
    rw [hUeq', List.length_append, take_len P hiP, List.length_append, hXlen]
  have hUt : ∀ u, tl U (i + 1 + u) = tl (X ++ Sx) u := by
    intro u
    have h := tl_append_right (P.take (i + 1)) (X ++ Sx) u
    rw [take_len P hiP] at h
    rw [hUeq']
    exact h
  have hCt : ∀ u, u < a + 1 + t →
      tl C (j + 1 + u) = trT (ps P j - ps P i) (tl (X ++ Sx) u) := by
    intro u hu
    have h := tl_append_right (P.take (j + 1)) (LeafP9.fwd P i j (X ++ Sx.take t)) u
    rw [take_len P hjP] at h
    rw [hCdef, h]
    unfold LeafP9.fwd
    rw [tl_map_of_lt _ _ (by rw [hYlen]; exact hu), tl_append_take' (by rw [hYlen]; exact hu)]
  have hpsC : ∀ u, u < a + 1 + t →
      ps C (j + 1 + u) = ps U (i + 1 + u) + (ps P j - ps P i) := by
    intro u hu
    change (tl C (j + 1 + u)).1 = (tl U (i + 1 + u)).1 + (ps P j - ps P i)
    rw [hCt u hu, hUt u]
    rfl
  have hpsCj : ps C j = ps P j := by
    rw [hCdef]
    exact ps_head_left P _ hjP (by omega)
  have hpsUi : ps U i = ps P i := by
    rw [hUeq']
    exact ps_head_left P _ hiP (by omega)
  have hpsCj' : ps C j = ps U i + (ps P j - ps P i) := by
    rw [hpsCj, hpsUi]
    abel
  have hpsC1 : ps C (j + 1) = ps U (i + 1) + (ps P j - ps P i) := by
    have h := hpsC 0 (by omega)
    simpa only [Nat.add_zero] using h
  have hX0 : tl X 0 = tl P (i + 1) := by
    rw [hXdef, tl_take_of_lt _ (by omega : 0 < a + 1)]
    unfold LeafP9.di
    rw [tl_take_of_lt _ (by omega : 0 < L + 1)]
    exact back_head_tile hij hagree
  have hUi1 : ps U (i + 1) = ps P (i + 1) := by
    have h := hUt 0
    rw [Nat.add_zero, tl_append_left _ _ (by omega : 0 < X.length), hX0] at h
    exact congrArg Prod.fst h
  have hdiff := output_diff hi.2 hjv.2
  have hpsC1P : ps C (j + 1) = ps P (j + 1) := by
    rw [hpsC1, hUi1]
    funext d
    have hd := congrFun hdiff d
    simp only [Pi.add_apply, Pi.sub_apply] at hd ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · change j + 1 < C.length
    omega
  · rw [hpsC1P, hpsCj]
    exact hjv.1.2.1
  · intro q hq hqj hhide
    have hq' : q + 1 < j + 1 + (a + 1 + t) := by
      change q + 1 < C.length at hq
      omega
    by_cases hqlt : q < j
    · have hmq : mid2 C q = mid2 P q := by
        rw [hCdef]
        exact mid2_head_append P _ hjP hqlt
      have hmj : mid2 C j = mid2 P j := by
        unfold mid2
        rw [hpsCj, hpsC1P]
      exact hjv.1.2.2 q (by unfold HasGlue; omega) (by omega)
        (by rw [← hmq, ← hmj]; exact hhide)
    · obtain ⟨u, rfl⟩ : ∃ u, q = j + 1 + u := ⟨q - (j + 1), by omega⟩
      have e1 := hpsC u (by omega)
      have e2 : ps C (j + 1 + u + 1) = ps U (i + 1 + u + 1) + (ps P j - ps P i) :=
        hpsC (u + 1) (by omega)
      have hmq : mid2 C (j + 1 + u) = mid2 U (i + 1 + u) +
          ((ps P j - ps P i) + (ps P j - ps P i)) := by
        unfold mid2
        rw [e1, e2]
        abel
      have hmj : mid2 C j = mid2 U i + ((ps P j - ps P i) + (ps P j - ps P i)) := by
        unfold mid2
        rw [hpsCj', hpsC1]
        abel
      have hrU : HasGlue U (i + 1 + u) := by
        change i + 1 + u + 1 < U.length
        omega
      rw [hmq, hmj] at hhide
      simp only [Pi.add_apply] at hhide
      exact hvisU.2.2 (i + 1 + u) hrU (by omega) ⟨by omega, by omega⟩

private theorem tl_fwdword (P X Sx : List (PTile Label)) (i j t u : ℕ)
    (hjP : j + 1 ≤ P.length) (hu : u < (X ++ Sx.take t).length) :
    tl (P.take (j + 1) ++ LeafP9.fwd P i j (X ++ Sx.take t)) (j + 1 + u) =
      trT (ps P j - ps P i) (tl (X ++ Sx) u) := by
  have h := tl_append_right (P.take (j + 1)) (LeafP9.fwd P i j (X ++ Sx.take t)) u
  rw [take_len P hjP] at h
  rw [h]
  unfold LeafP9.fwd
  rw [tl_map_of_lt _ _ hu, tl_append_take' hu]

private theorem forward_stop {S : System 2 Label} {m : ℕ+}
    {P A U Sx : List (PTile Label)} {i j L a t : ℕ}
    (hU : HSuccessful S m U)
    (hjP : j + 1 ≤ P.length)
    (hiP : i + 1 ≤ P.length)
    (hvlt : ∀ v, VisibleGlueOn P (ell2 S m) v → v < j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length)
    (ht : t + 1 ≤ Sx.length)
    (hgood : ForwardGood S m P A Sx i j L a t)
    (hbad : ¬ ForwardGood S m P A Sx i j L a (t + 1)) :
    (S.seed (trT (ps P j - ps P i) (tl Sx t)).1 ≠ none ∨
        ∃ b ∈ P.take (j + 1) ++
          LeafP9.fwd P i j
            ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t),
          b.1 = (trT (ps P j - ps P i) (tl Sx t)).1) ∨
      (mid2 (P.take (j + 1) ++
          LeafP9.fwd P i j
            ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
          (j + a + t + 1) 0 = ell2 S m ∧
        ∀ q, HasGlue P q → mid2 P q 0 = ell2 S m →
          mid2 (P.take (j + 1) ++
            LeafP9.fwd P i j
              ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
            (j + a + t + 1) 1 < mid2 P q 1) := by
  obtain ⟨X, hXdef⟩ : ∃ X, X = (LeafP9.di P A i j L).take (a + 1) := ⟨_, rfl⟩
  unfold ForwardGood at hgood hbad
  rw [← hXdef] at hUeq hgood hbad ⊢
  have hXlen : X.length = a + 1 := by
    rw [hXdef]
    simp only [List.length_take]
    omega
  have ht' : t < Sx.length := by omega
  obtain ⟨W, hWdef⟩ : ∃ W, W = P.take (j + 1) ++ LeafP9.fwd P i j (X ++ Sx.take t) :=
    ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z, z = trT (ps P j - ps P i) (tl Sx t) := ⟨_, rfl⟩
  have hWz : P.take (j + 1) ++ LeafP9.fwd P i j (X ++ Sx.take (t + 1)) = W ++ [z] := by
    rw [hWdef, hzdef, take_succ_tl Sx ht']
    simp [LeafP9.fwd, List.map_append, List.append_assoc]
  have hYlen : (X ++ Sx.take t).length = a + 1 + t := by
    simp only [List.length_append, List.length_take, hXlen]
    omega
  have hWlen : W.length = j + 1 + (a + 1 + t) := by
    rw [hWdef, List.length_append, take_len P hjP]
    unfold LeafP9.fwd
    rw [List.length_map, hYlen]
  have hUeq' : U = P.take (i + 1) ++ (X ++ Sx) := by
    rw [hUeq, List.append_assoc]
  have hUlen : U.length = i + 1 + (a + 1 + Sx.length) := by
    rw [hUeq', List.length_append, take_len P hiP, List.length_append, hXlen]
  have hUt : ∀ u, tl U (i + 1 + u) = tl (X ++ Sx) u := by
    intro u
    have h := tl_append_right (P.take (i + 1)) (X ++ Sx) u
    rw [take_len P hiP] at h
    rw [hUeq']
    exact h
  have hIntU : Interacts S (tl U (i + 1 + (a + t))) (tl U (i + 1 + (a + t) + 1)) :=
    hU.1.1.1 (i + 1 + (a + t)) (by omega)
  have hInt : Interacts S (tl W (W.length - 1)) z := by
    have e : W.length - 1 = j + 1 + (a + t) := by omega
    have hlast : tl W (W.length - 1) =
        trT (ps P j - ps P i) (tl U (i + 1 + (a + t))) := by
      rw [e, hWdef, tl_fwdword P X Sx i j t (a + t) hjP (by omega), hUt]
    have hz : z = trT (ps P j - ps P i) (tl U (i + 1 + (a + t) + 1)) := by
      rw [hzdef, show i + 1 + (a + t) + 1 = i + 1 + (X.length + t) by omega, hUt,
        tl_append_right]
    rw [hlast, hz]
    exact interacts_translate (ps P j - ps P i) hIntU
  have hInv : z.2 ∈ S.tileSet := by
    have hmem : tl Sx t ∈ U := by
      rw [hUeq']
      exact List.mem_append_right _ (List.mem_append_right _ (tl_mem ht'))
    have h := hU.1.2.2.2.2 _ hmem
    rw [hzdef]
    exact h
  rw [hWz] at hbad ⊢
  rw [← hWdef] at hgood
  rw [← hWdef, ← hzdef]
  by_cases hg : GrowsFrom S S.seedState (W ++ [z])
  · have hns : ¬ SameVisibleGlueOnEll S m (W ++ [z]) P := by
      intro hs
      exact hbad ⟨hg, hs⟩
    have hlower := lower_last_of_same_failure hgood.1 hg hgood.2
      (fun v hv => by rw [hWdef]; exact mid2_head_append P _ hjP (hvlt v hv)) hns
    right
    rw [show j + a + t + 1 = W.length - 1 by omega]
    exact hlower
  · left
    exact contact_of_not_grows' hgood.1 hInt hInv hg

private theorem forward_high_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a t : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hU : HSuccessful S m U)
    (hpair : Lemma58Pair S m P s i j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (hgrows : GrowsFrom S S.seedState
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)))
    (hhigh : ∃ b ∈ P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t),
      hHeight m ≤ b.1 1) : Outside S m N := by
  rcases hhigh with ⟨b, hb, hbh⟩
  refine ⟨P.take (j + 1) ++
      LeafP9.fwd P i j
        ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t),
    hgrows, b, hb, ?_⟩
  have hij : i < j := hpair.1
  have hjP : j + 1 < P.length := hpair.2.1
  rcases List.mem_append.mp hb with hbP | hbF
  · exfalso
    obtain ⟨q, hq, hqb⟩ := exists_tl_of_mem hbP
    have hqj : q < j + 1 := lt_of_lt_of_le hq (List.length_take_le _ _)
    have hqP : q < P.length := lt_of_lt_of_le hq (List.length_take_le' _ _)
    rw [tl_take_of_lt P hqj] at hqb
    have hle := F9.height_le S m hbelow hP q hqP
    have hne : ps P q 1 ≠ hHeight m := by
      intro heq
      have := (hP.2 q hqP).1 heq
      omega
    have hby : b.1 1 = ps P q 1 := by rw [← hqb]; rfl
    omega
  · unfold LeafP9.fwd at hbF
    rw [List.mem_map] at hbF
    obtain ⟨c, hc, rfl⟩ := hbF
    have hcU : c ∈ U := by
      rw [hUeq]
      rcases List.mem_append.mp hc with hc | hc
      · exact List.mem_append_left _ (List.mem_append_right _ hc)
      · exact List.mem_append_right _ (List.mem_of_mem_take hc)
    have hdy := pair_dy hpair
    have hdx := pair_dx hpair
    have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
    have hbd := abs_le.mp hdy
    simp only [Pi.sub_apply] at hbd
    have hay : (trT (ps P j - ps P i) c).1 1 = c.1 1 + (ps P j 1 - ps P i 1) := rfl
    rw [hay] at hbh
    unfold hHeight at hbh
    have hsrcY : 2 * (m : ℤ) ≤ c.1 1 := by
      have := hbd.1
      omega
    have hdstY : 2 * (m : ℤ) ≤ (c.1 + (ps P j - ps P i)) 1 := by
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    exact translate_outside_without_threshold S htemp N m hEP hU.1 hcU
      (ps P j - ps P i) hsrcY hdstY hdx

private theorem forward_high_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a t : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hU : HSuccessful S m U)
    (hpair : Lemma58Pair S m P s i j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (hgrows : GrowsFrom S S.seedState
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)))
    (hhigh : ∃ b ∈ P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t),
      hHeight m ≤ b.1 1) : Outside S m N := by
  exact forward_high_outside_without_threshold S htemp N m hEP hbelow hP hU hpair hUeq hgrows hhigh

private theorem forward_full_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a : ℕ}
    (hU : HSuccessful S m U)
    (hpair : Lemma58Pair S m P s i j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length)
    (hSx : 1 ≤ Sx.length)
    (hgrows : GrowsFrom S S.seedState
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx))) : Outside S m N := by
  have hij : i < j := hpair.1
  have hjP : j + 1 < P.length := hpair.2.1
  have hUpos : 0 < U.length := List.length_pos_of_ne_nil hU.1.2.1
  have hlastU : ps U (U.length - 1) 1 = hHeight m :=
    (hU.2 (U.length - 1) (by omega)).2 (by omega)
  have hcSx : tl Sx (Sx.length - 1) ∈ Sx := tl_mem (by omega)
  have hcU : tl Sx (Sx.length - 1) ∈ U := by
    rw [hUeq]
    exact List.mem_append_right _ hcSx
  have hcLast : tl Sx (Sx.length - 1) = tl U (U.length - 1) := by
    rw [hUeq]
    have e : (P.take (i + 1) ++ (LeafP9.di P A i j L).take (a + 1) ++ Sx).length - 1 =
        (P.take (i + 1) ++ (LeafP9.di P A i j L).take (a + 1)).length +
          (Sx.length - 1) := by
      rw [List.length_append]; omega
    rw [e, tl_append_right]
  have hbF : trT (ps P j - ps P i) (tl Sx (Sx.length - 1)) ∈ LeafP9.fwd P i j
      ((LeafP9.di P A i j L).take (a + 1) ++ Sx) := by
    unfold LeafP9.fwd
    rw [List.mem_map]
    exact ⟨_, List.mem_append_right _ hcSx, rfl⟩
  have hbQ : trT (ps P j - ps P i) (tl Sx (Sx.length - 1)) ∈ P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx) :=
    List.mem_append_right _ hbF
  refine ⟨P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx),
    hgrows, _, hbQ, ?_⟩
  have hdy := pair_dy hpair
  have hdx := pair_dx hpair
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hbd := abs_le.mp hdy
  simp only [Pi.sub_apply] at hbd
  have hcy : (tl Sx (Sx.length - 1)).1 1 = hHeight m := by
    rw [hcLast]; exact hlastU
  have hsrcY : 2 * (m : ℤ) ≤ (tl Sx (Sx.length - 1)).1 1 := by
    rw [hcy]; unfold hHeight; omega
  have hdstY : 2 * (m : ℤ) ≤
      ((tl Sx (Sx.length - 1)).1 + (ps P j - ps P i)) 1 := by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hcy]; unfold hHeight; omega
  exact translate_outside_without_threshold S htemp N m hEP hU.1 hcU
    (ps P j - ps P i) hsrcY hdstY hdx

private theorem forward_full_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a : ℕ}
    (hU : HSuccessful S m U)
    (hpair : Lemma58Pair S m P s i j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length)
    (hSx : 1 ≤ Sx.length)
    (hgrows : GrowsFrom S S.seedState
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx))) : Outside S m N := by
  exact forward_full_outside_without_threshold S htemp N m hEP hU hpair hUeq ha hSx hgrows

/-! ## Main driver -/

/-- The full-visibility search depends on the shape facts, independently of the width threshold. -/
theorem lemma_5_10_fullvis_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m
            (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (k + 1) ++ D) k := by
  classical
  have hbelow := SeedBelow.seed_lt_hHeight S N m hEP
  rcases pump_stop m N hbelow hP hij with hout | hstop
  · exact Or.inl hout
  · rcases hstop with
      ⟨n, hn, hgrows, hnotgrow, hlow, hlastInt, hinv, hcontact, hsimple⟩
    have hP4 : LeafP4.P4Data S m P s i j n :=
      make_P4Data hP hvis hij hn hgrows hlow hinv hcontact hsimple
    by_cases hFam4 : ∃ A, LeafP9.Fam4 S m P s i j n A
    · have hfinPU := F9.pu_finite_instance_without_threshold S htemp N m hEP
      have hfinFam : {A : List (PTile Label) |
          LeafP9.Fam4 S m P s i j n A}.Finite :=
        hfinPU.subset (fun A hA => hA.1)
      obtain ⟨A, hmemA, hlatest⟩ :=
        Turns.exists_latest hfinFam ⟨hFam4.choose, hFam4.choose_spec⟩
      have hmemA0 := hmemA
      rcases hmemA with
        ⟨hA, rA, hjrA, hrAn, hrAlen, hagreeR, hturnA, hvisA, hsameA⟩
      have hagreeA : A.take (j + 2) = pumpL P i j (j + 2) :=
        agreeA_of_memFam4 hmemA0
      have hgood0 : BackGood S m P A i j 0 :=
        back_good_zero hP hvis hij
      have hgood1 : BackGood S m P A i j 1 :=
        back_good_one hP hvis hij hagreeA
      by_cases hbackFull : BackGood S m P A i j
          (LeafP8.back P A i j).length
      · have hword :
          P.take (i + 1) ++
              (LeafP8.back P A i j).take (LeafP8.back P A i j).length =
            P.take (i + 1) ++ LeafP8.back P A i j := by simp
        have hout := back_full_outside_without_threshold S htemp N m hEP hA hij hagreeA
          (by rw [← hword]; exact hbackFull.1)
        exact Or.inl hout
      · obtain ⟨L, hL1, hL, hgoodL, hbadL⟩ :=
          choose_back_cut hgood0 hgood1 hbackFull
        let W := P.take (i + 1) ++ (LeafP8.back P A i j).take L
        by_cases hhigh : ∃ a ∈ W, hHeight m ≤ a.1 1
        · exact Or.inl (back_high_outside_without_threshold S htemp N m hEP hbelow
            hP hA hij hgoodL.1 (by simpa [W] using hhigh))
        · have hlowW : NowhereHSuccessful m W := by
            intro a ha
            have hlt : a.1 1 < hHeight m := by
              by_contra hnlt
              exact hhigh ⟨a, ha, le_of_not_gt hnlt⟩
            exact ne_of_lt hlt
          have hiP0 : i + 1 ≤ P.length := by
            have h1 := hij.1
            have h2 : j + 1 < P.length := hij.2.1
            omega
          have hP8 : LeafP8.P8Data S m P A s i j L :=
          { hP := hP
            hvis := hvis
            pair := hij
            hA := hA
            agreeA := hagreeA
            visA := hvisA
            sameA := hsameA
            hL1 := hL1
            hL := hL
            grows := hgoodL.1
            low := by simpa [W] using hlowW
            same := hgoodL.2
            visI := back_visible_i hij hagreeA hvisA hL1 (by omega)
            stop := back_stop hA hiP0 hij.2.2.1 hL1 hL hgoodL hbadL }
          by_cases hFam8 : ∃ Rp a,
              a + 2 ≤ (LeafP8.branchD P A i j L).length ∧
              HSuccessful S m
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp) ∧
              TurnsFrom S s
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp)
                (P.take (i + 1) ++ LeafP8.branchD P A i j L) ∧
              Visible
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp) i ∧
              SameVisibleGlueOnEll S m
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp) P
          · rcases hFam8 with
              ⟨Rp, a0, ha0, hU0, hturn0, hvisU0, hsameU0⟩
            let U0 := P.take (i + 1) ++
              (LeafP8.branchD P A i j L).take (a0 + 1) ++ Rp
            have hiP : i + 1 ≤ P.length := by
              rcases hij with ⟨hijlt, hj, _, _, _, _, _, _⟩
              unfold HasGlue at hj
              omega
            have hturn0' : TurnsFrom S s U0
                (P.take (i + 1) ++ LeafP9.di P A i j L) := by
              simpa [U0, di_eq_branchD] using hturn0
            have hU0' : HSuccessful S m U0 := by simpa [U0] using hU0
            -- `refactor_turn` is height-parametric; its proof uses only `HSuccessful.1`.
            obtain ⟨a, Sx, ha, hUeq0, hturnU, hSx0⟩ :=
              refactor_turn (S := S) (m := m) (P := P)
                (D := LeafP9.di P A i j L) (Rp := Rp) (s := s)
                (i := i) (a := a0) hiP (by simpa [di_eq_branchD] using ha0)
                hU0' hturn0'
            let U := P.take (i + 1) ++
              (LeafP9.di P A i j L).take (a + 1) ++ Sx
            have hUeq : U = P.take (i + 1) ++
                (LeafP9.di P A i j L).take (a + 1) ++ Sx := rfl
            have hUorig : U = U0 := hUeq0.symm
            have hU : HSuccessful S m U := by rw [hUorig]; exact hU0'
            have hvisU : Visible U i := by rw [hUorig]; simpa [U0] using hvisU0
            have hsameU : SameVisibleGlueOnEll S m U P := by
              rw [hUorig]; simpa [U0] using hsameU0
            have hgoodF0 : ForwardGood S m P A Sx i j L a 0 :=
              forward_good_zero hA hij hagreeA hsameA ha
            by_cases hfwdFull : ForwardGood S m P A Sx i j L a Sx.length
            · have hout := forward_full_outside_without_threshold S htemp N m hEP hU hij
                hUeq ha hSx0 (by simpa using hfwdFull.1)
              exact Or.inl hout
            · obtain ⟨t, ht, hgoodT, hbadT⟩ :=
                choose_forward_cut hgoodF0 hfwdFull
              let V := P.take (j + 1) ++
                LeafP9.fwd P i j
                  ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)
              by_cases hhighV : ∃ b ∈ V, hHeight m ≤ b.1 1
              · exact Or.inl (forward_high_outside_without_threshold S htemp N m hEP
                  hbelow hP hU hij hUeq hgoodT.1 (by simpa [V] using hhighV))
              · have hlowV : NowhereHSuccessful m V := by
                  intro b hb
                  have hlt : b.1 1 < hHeight m := by
                    by_contra hnlt
                    exact hhighV ⟨b, hb, le_of_not_gt hnlt⟩
                  exact ne_of_lt hlt
                have hP9 : LeafP9.P9Data S m P A U Sx s i j n L a t :=
                { hP := hP
                  hvis := hvis
                  pair := hij
                  hn := hn
                  memA := hmemA0
                  latest := fun H hH => hlatest H hH
                  agreeA := hagreeA
                  hL := hL
                  ha := ha
                  hU := hUeq
                  memU := hU
                  turnU := by simpa [U] using hturnU
                  hSx := ht
                  visU := hvisU
                  sameU := hsameU
                  grows := hgoodT.1
                  low := by simpa [V] using hlowV
                  same := hgoodT.2
                  visJ := forward_visible_j hij hagreeA hUeq hvisU ha (by omega)
                  stop := forward_stop hU (by have : j + 1 < P.length := hij.2.1; omega) hiP
                    (fun v hv => lt_trans (hij.2.2.1 v hv) hij.1)
                    hUeq ha ht hgoodT hbadT }
                have hleaf := LeafP9.leaf hP9
                refine Or.inr ⟨j, Or.inr rfl,
                  LeafP9.branchD P A Sx i j L a t, ?_⟩
                simpa using hleaf
          · have hempty : ∀ (H : List (PTile Label)) (a : ℕ),
                a + 2 ≤ (LeafP8.branchD P A i j L).length →
                HSuccessful S m
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H) →
                TurnsFrom S s
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H)
                  (P.take (i + 1) ++ LeafP8.branchD P A i j L) →
                Visible
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H) i →
                SameVisibleGlueOnEll S m
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H) P → False := by
              intro H a ha hsucc hturn hvisH hsameH
              exact hFam8 ⟨H, a, ha, hsucc, hturn, hvisH, hsameH⟩
            have hleaf := LeafP8.leaf hP8 hempty
            refine Or.inr ⟨i, Or.inl rfl, LeafP8.branchD P A i j L, ?_⟩
            simpa using hleaf
    · have hleaf := LeafP4.leaf hP4 (by
        intro H r hH hjr hrn hrH hagree hturn hvisH hsameH
        apply hFam4
        refine ⟨H, hH, r, hjr, hrn, hrH, hagree, ?_, hvisH, hsameH⟩
        cases s <;> exact hturn)
      refine Or.inr ⟨j, Or.inr rfl, LeafP4.branchD P i j n, ?_⟩
      simpa using hleaf

/-- **Repaired Lemma 5.10, including FULL-VIS.** -/
theorem lemma_5_10_fullvis.{v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m
            (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (k + 1) ++ D) k := by
  exact lemma_5_10_fullvis_without_threshold S htemp N m hEP P hP s hvis i j hij

end MW17
