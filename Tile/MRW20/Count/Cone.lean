/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Count.Capacity
import Tile.MRW20.Count.Recurrence
import Mathlib.Data.Finset.Sort

/-!
# MRW20 Theorem 4.6: the cone count over first-occurrence classes (rows 45b, 45c, 45f–45h)

MRW20 PLAN v10 §2 rows **45b** (first-occurrence classes, mrw. 2612–2625, repaired S14:
no sentinel `x_(n+1)`), **45c** (tall-span split, mrw. 2626–2632), **45f** (Case 2
recurrence, mrw. 2741–2805, P2 G3.5 form), **45g** (witness index, mrw. 2830, S14) and
**45h** (final count, mrw. 2832–2844, S15: capacity `h + 1`).  Paper: P2 G3.2 and G3.5
(`plans/mrw20/rounds/r02-pro.md:898–976`), second party D2-COUNTS §5.

This module is the arithmetic and pigeonhole layer of Theorem 4.6.  Columns are natural
numbers measured from the western boundary of `σ ∪ asm(P)` (the paper's normalisation
`x = 0` at the westernmost tile, S10, applied as a relative coordinate: no translation
of the system).  The geometric producer supplies, on the *good* columns `a ≤ x ≤ X`,
`x ∉ E` (`E` the exceptional seed/anchor columns, `|E| ≤ s`), the class
`cls x` (orientation and first-growth glue type of the east span on column `x`) and its
height `h x`.

* `ClassRepeat`: two good columns `x < y` of one class with `h x ≤ h y` — the input of
  Lemma 4.5 (row 44).
* `IsFirstOccurrence`, `TallFirstOccurrence`: a first occurrence of its class outside the
  cone `h x ≤ 4t²(x + 4s + 6)` — the input of Case 1 (rows 45d, 45e).
* `cone_count` (rows 45b–45h): if the last glue column `X` satisfies `K ≤ X + 1` with the
  **printed** constant `K = (4t)^(4t+1)(4s+6)`, then a class repeats or a first occurrence
  is tall.  The proof enumerates the actual first occurrences (`Finset.orderEmbOfFin`, no
  sentinel), pays the `≤ s` holes once (`A = a + s`), gives each class the capacity
  `h + 1` (heights strictly decrease inside a class, S15), and runs the recurrence B12.
-/

namespace Tile
namespace MRW20

open Finset

/-- **Row 45** (mrw. 2605–2607): the printed constant `(4|T|)^(4|T|+1)(4|σ|+6)`. -/
def theorem46Bound (t s : ℕ) : ℕ := (4 * t) ^ (4 * t + 1) * (4 * s + 6)

/-- Non-vacuity constant of PLAN §5.11.7: `t = s = 1` gives `K = 4^5·10 = 10240`. -/
theorem theorem46Bound_one_one : theorem46Bound 1 1 = 10240 := by
  unfold theorem46Bound; norm_num

section Cone

variable {C : Type*}

/-- **Row 45b.** A good column: inside `[a, X]` and not exceptional. -/
def GoodColumn (a X : ℕ) (E : Finset ℕ) (x : ℕ) : Prop := a ≤ x ∧ x ≤ X ∧ x ∉ E

/-- **Row 45b** (mrw. 2612–2620, S14).  `x` is the first good column of its class. -/
def IsFirstOccurrence (a X : ℕ) (E : Finset ℕ) (cls : ℕ → C) (x : ℕ) : Prop :=
  GoodColumn a X E x ∧ ∀ y, a ≤ y → y < x → y ∉ E → cls y ≠ cls x

/-- **Row 44 input** (mrw. 2580–2584): two good columns `x < y` of one class whose heights
do not decrease. -/
def ClassRepeat (a X : ℕ) (E : Finset ℕ) (cls : ℕ → C) (h : ℕ → ℕ) : Prop :=
  ∃ x y, GoodColumn a X E x ∧ GoodColumn a X E y ∧ x < y ∧ cls x = cls y ∧ h x ≤ h y

/-- **Row 45c** (mrw. 2626–2632, Case 1): a first occurrence outside the cone
`h ≤ 4t²(x + 4s + 6)`. -/
def TallFirstOccurrence (t s a X : ℕ) (E : Finset ℕ) (cls : ℕ → C) (h : ℕ → ℕ) : Prop :=
  ∃ x, IsFirstOccurrence a X E cls x ∧ 4 * t ^ 2 * (x + 4 * s + 6) < h x

/-- **Row 45c** (P10-3 §3.4): the split over actual first occurrences is a plain case
distinction; no sentinel class is formed. -/
theorem tall_split (t s a X : ℕ) (E : Finset ℕ) (cls : ℕ → C) (h : ℕ → ℕ) :
    TallFirstOccurrence t s a X E cls h ∨
      ∀ x, IsFirstOccurrence a X E cls x → h x ≤ 4 * t ^ 2 * (x + 4 * s + 6) := by
  by_cases hT : TallFirstOccurrence t s a X E cls h
  · exact Or.inl hT
  · exact Or.inr fun x hx => not_lt.1 fun hlt => hT ⟨x, hx, hlt⟩

variable {a X : ℕ} {E : Finset ℕ} {cls : ℕ → C} {h : ℕ → ℕ}

/-- Every good column has a first occurrence of its class at or before it. -/
theorem exists_firstOccurrence_le {y : ℕ} (hy : GoodColumn a X E y) :
    ∃ z, IsFirstOccurrence a X E cls z ∧ z ≤ y ∧ cls z = cls y := by
  classical
  have hex : ∃ z, a ≤ z ∧ z ∉ E ∧ cls z = cls y := ⟨y, hy.1, hy.2.2, rfl⟩
  let z := Nat.find hex
  have hz : a ≤ z ∧ z ∉ E ∧ cls z = cls y := Nat.find_spec hex
  have hzy : z ≤ y := Nat.find_min' hex ⟨hy.1, hy.2.2, rfl⟩
  refine ⟨z, ⟨⟨hz.1, hzy.trans hy.2.1, hz.2.1⟩, fun w hw hwz hwE hcls => ?_⟩, hzy, hz.2.2⟩
  exact Nat.find_min hex hwz ⟨hw, hwE, hcls.trans hz.2.2⟩

/-- A first occurrence precedes every good column of its class. -/
theorem IsFirstOccurrence.le {z y : ℕ} (hz : IsFirstOccurrence a X E cls z)
    (hy : GoodColumn a X E y) (hcls : cls y = cls z) : z ≤ y :=
  not_lt.1 fun hlt => hz.2 y hy.1 hlt hy.2.2 hcls

/-- Without a class repeat, heights strictly decrease inside a class. -/
theorem height_lt_of_noRepeat (hno : ¬ClassRepeat a X E cls h) {x y : ℕ}
    (hx : GoodColumn a X E x) (hy : GoodColumn a X E y) (hxy : x < y) (hcls : cls x = cls y) :
    h y < h x :=
  not_le.1 fun hle => hno ⟨x, y, hx, hy, hxy, hcls, hle⟩

/-- **Row 45h** (S15).  Without a class repeat, the good columns of the class of a first
occurrence `z` inside `[a, x)` number at most `h z + 1`. -/
theorem card_classColumns_le (hno : ¬ClassRepeat a X E cls h) {z x : ℕ}
    (hz : IsFirstOccurrence a X E cls z) (hx : x ≤ X + 1) [DecidableEq C] :
    ((Ico a x \ E).filter fun y => cls y = cls z).card ≤ h z + 1 := by
  have hgood : ∀ y ∈ (Ico a x \ E).filter (fun y => cls y = cls z),
      GoodColumn a X E y ∧ cls y = cls z := by
    intro y hy
    simp only [mem_filter, mem_sdiff, mem_Ico] at hy
    exact ⟨⟨hy.1.1.1, by omega, hy.1.2⟩, hy.2⟩
  calc ((Ico a x \ E).filter fun y => cls y = cls z).card
      ≤ (range (h z + 1)).card := by
        refine card_le_card_of_injOn h (fun y hy => ?_) (fun y hy y' hy' hyy => ?_)
        · obtain ⟨hyg, hyc⟩ := hgood y hy
          have hzy := hz.le hyg hyc
          rw [mem_coe, mem_range, Nat.lt_succ_iff]
          rcases hzy.lt_or_eq with hlt | rfl
          · exact (height_lt_of_noRepeat hno hz.1 hyg hlt hyc.symm).le
          · exact le_rfl
        · obtain ⟨hyg, hyc⟩ := hgood y (by simpa using hy)
          obtain ⟨hyg', hyc'⟩ := hgood y' (by simpa using hy')
          rcases lt_trichotomy y y' with hlt | heq | hlt
          · exact absurd hyy (height_lt_of_noRepeat hno hyg hyg' hlt (hyc.trans hyc'.symm)).ne'
          · exact heq
          · exact absurd hyy (height_lt_of_noRepeat hno hyg' hyg hlt (hyc'.trans hyc.symm)).ne
    _ = h z + 1 := card_range _

/-- **Rows 45b/45g** (half-open first-occurrence accounting, B17's form).  If every good
column of `[a, x)` has the class of some `zs d`, `d < c`, and each `zs d` is a first
occurrence, then `x ≤ a + s + ∑_{d<c} (h (zs d) + 1)`. -/
theorem column_le_of_cover (hno : ¬ClassRepeat a X E cls h) (s : ℕ) (hE : E.card ≤ s)
    {x c : ℕ} (hx : x ≤ X + 1) (zs : ℕ → ℕ)
    (hzs : ∀ d < c, IsFirstOccurrence a X E cls (zs d))
    (hcov : ∀ y, a ≤ y → y < x → y ∉ E → ∃ d < c, cls y = cls (zs d)) :
    x ≤ a + s + ∑ d ∈ range c, (h (zs d) + 1) := by
  classical
  rcases lt_or_ge x a with hxa | hax
  · omega
  have hsub : Ico a x \ E ⊆ (range c).biUnion fun d =>
      (Ico a x \ E).filter fun y => cls y = cls (zs d) := by
    intro y hy
    have hy' := hy
    simp only [mem_sdiff, mem_Ico] at hy'
    obtain ⟨d, hd, hcls⟩ := hcov y hy'.1.1 hy'.1.2 hy'.2
    exact mem_biUnion.2 ⟨d, mem_range.2 hd, mem_filter.2 ⟨hy, hcls⟩⟩
  have h1 : (Ico a x \ E).card ≤ ∑ d ∈ range c, (h (zs d) + 1) :=
    (card_le_card hsub).trans <| (card_biUnion_le).trans <|
      sum_le_sum fun d hd => card_classColumns_le hno (hzs d (mem_range.1 hd)) hx
  have hcover : Ico a x ⊆ (Ico a x \ E) ∪ E := fun y hy => by
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (mem_sdiff.2 ⟨hy, hyE⟩)
  have h2 := (card_le_card hcover).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h2
  omega

/-- **Rows 45b–45h** (Theorem 4.6, Case 2 and the split, mrw. 2612–2844; repaired S14, S15,
P2 G3.5).  On the good columns of `[a, X]` (at most `s` exceptional columns, `a ≤ t + s`,
at most `2t` classes), if the last glue column satisfies `K ≤ X + 1` for the printed
constant `K = (4t)^(4t+1)(4s+6)`, then either some class repeats with nondecreasing height
(Lemma 4.5 applies) or some first occurrence is tall (Case 1 applies). -/
theorem cone_count (t s a X : ℕ) (ht : 1 ≤ t) (ha : a ≤ t + s) (E : Finset ℕ)
    (hE : E.card ≤ s) (cls : ℕ → C) (h : ℕ → ℕ) (L : Finset C) (hL : L.card ≤ 2 * t)
    (hcls : ∀ x, GoodColumn a X E x → cls x ∈ L) (hX : theorem46Bound t s ≤ X + 1) :
    ClassRepeat a X E cls h ∨ TallFirstOccurrence t s a X E cls h := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hno, htall⟩ := hcon
  have hcone : ∀ x, IsFirstOccurrence a X E cls x → h x ≤ 4 * t ^ 2 * (x + 4 * s + 6) :=
    fun x hx => not_lt.1 fun hlt => htall ⟨x, hx, hlt⟩
  -- the actual first occurrences, in increasing order (no sentinel)
  set F : Finset ℕ := (Icc a X).filter fun x => IsFirstOccurrence a X E cls x with hF
  set r := F.card with hr
  let emb := F.orderEmbOfFin hr.symm
  let xf : ℕ → ℕ := fun d => if hd : d < r then emb ⟨d, hd⟩ else 0
  have hxf_mem : ∀ d (hd : d < r), xf d = emb ⟨d, hd⟩ := fun d hd => by simp [xf, hd]
  have hmemF : ∀ {z}, z ∈ F ↔ IsFirstOccurrence a X E cls z := by
    intro z
    simp only [hF, mem_filter, mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩
  have hfirst : ∀ d < r, IsFirstOccurrence a X E cls (xf d) := fun d hd => by
    rw [hxf_mem d hd]; exact hmemF.1 (F.orderEmbOfFin_mem hr.symm _)
  -- every first occurrence is some `xf d`
  have hidx : ∀ z, IsFirstOccurrence a X E cls z → ∃ d < r, xf d = z := by
    intro z hz
    have hzF : z ∈ (F : Set ℕ) := hmemF.2 hz
    rw [← F.range_orderEmbOfFin hr.symm] at hzF
    obtain ⟨d, hd⟩ := hzF
    exact ⟨d.1, d.2, by rw [hxf_mem d.1 d.2]; exact hd⟩
  -- first occurrences have distinct classes: `r ≤ 2t`
  have hr2 : r ≤ 2 * t := by
    refine le_trans ?_ hL
    refine card_le_card_of_injOn cls (fun z hz => hcls z (hmemF.1 hz).1) ?_
    intro z hz z' hz' hzz
    have h1 := (hmemF.1 hz).le (hmemF.1 hz').1 hzz.symm
    have h2 := (hmemF.1 hz').le (hmemF.1 hz).1 hzz
    omega
  -- the column of the `c`-th first occurrence is bounded by the running sum
  set A : ℕ → ℕ := fun c => a + s + ∑ d ∈ range c, (h (xf d) + 1) with hA
  have hcol : ∀ c < r, xf c ≤ A c := by
    intro c hc
    refine column_le_of_cover hno s hE (by have := (hfirst c hc).1.2.1; omega) xf
      (fun d hd => hfirst d (by omega)) ?_
    intro y hay hyx hyE
    have hyg : GoodColumn a X E y := ⟨hay, by have := (hfirst c hc).1.2.1; omega, hyE⟩
    obtain ⟨z, hz, hzy, hzc⟩ := exists_firstOccurrence_le (cls := cls) hyg
    obtain ⟨d, hd, rfl⟩ := hidx z hz
    refine ⟨d, ?_, hzc.symm⟩
    have hlt : emb ⟨d, hd⟩ < emb ⟨c, hc⟩ := by
      rw [← hxf_mem d hd, ← hxf_mem c hc]; omega
    exact emb.lt_iff_lt.1 hlt
  -- the recurrence (row 45f) for the running sums
  have hrec : ∀ c < r, A (c + 1) ≤ (1 + 4 * t ^ 2) * A c + 4 * t ^ 2 * (4 * s + 6) + 1 := by
    intro c hc
    have hAc : A (c + 1) = A c + (h (xf c) + 1) := by
      simp only [hA, sum_range_succ]; ring
    have h1 := hcone _ (hfirst c hc)
    have h2 := hcol c hc
    have h3 : 4 * t ^ 2 * (xf c + 4 * s + 6) ≤ 4 * t ^ 2 * (A c + 4 * s + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hAc]; nlinarith
  have h0 : A 0 + 2 ≤ 4 * t * (4 * s + 6) := by
    simp only [hA, range_zero, sum_empty, add_zero]; nlinarith
  have hbound := spanClass_recurrence_bound t s r ht A h0 hrec r le_rfl
  -- all good columns of `[a, X]` (row 45h)
  have hfinal : X + 1 ≤ A r := by
    refine column_le_of_cover hno s hE le_rfl xf (fun d hd => hfirst d hd) ?_
    intro y hay hyx hyE
    have hyg : GoodColumn a X E y := ⟨hay, by omega, hyE⟩
    obtain ⟨z, hz, -, hzc⟩ := exists_firstOccurrence_le (cls := cls) hyg
    obtain ⟨d, hd, rfl⟩ := hidx z hz
    exact ⟨d, hd, hzc.symm⟩
  have hpow : (4 * t) ^ (2 * r + 1) ≤ (4 * t) ^ (4 * t + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hK : (4 * t) ^ (2 * r + 1) * (4 * s + 6) ≤ theorem46Bound t s :=
    Nat.mul_le_mul_right _ hpow
  omega

end Cone

/-! ## Case 1 arithmetic (rows 45d, 45e) -/

/-- **Row 45d** (Case 1a, mrw. 2660–2690; P2 G3.3).  From the tall threshold
`h > 4t²(x + 4s + 6)` and the Case 1a threshold `h < 4t(X' + 2) + 3s + 1` the prefix reaches
past `t(x + 3) + 3s`. -/
theorem case1a_reach (t s x h X' : ℕ) (ht : 1 ≤ t)
    (htall : 4 * t ^ 2 * (x + 4 * s + 6) < h) (hshort : h < 4 * t * (X' + 2) + 3 * s + 1) :
    t * (x + 3) + 3 * s < X' := by
  by_contra hcon
  have hcon' : X' ≤ t * (x + 3) + 3 * s := not_lt.1 hcon
  have h1 : 4 * t * X' ≤ 4 * t * (t * (x + 3) + 3 * s) := Nat.mul_le_mul_left _ hcon'
  have h16 : 12 * t + 4 ≤ 16 * t ^ 2 := by nlinarith
  have hS : s * (12 * t + 4) ≤ s * (16 * t ^ 2) := Nat.mul_le_mul_left s h16
  have ht2 : t ≤ t ^ 2 := by nlinarith
  nlinarith

/-- **Row 45d** (Case 1a count, P2 G3.3).  With `a ≤ t + s`, more than `t(x + 1)` good
columns remain in `(a + s, X']`. -/
theorem case1a_count (t s x a X' : ℕ) (ha : a ≤ t + s) (hreach : t * (x + 3) + 3 * s < X') :
    t * (x + 1) + a + s < X' := by
  nlinarith

/-- **Row 45d** (pigeonhole, mrw. 2700–2712).  Among more than `t(x + 1)` columns carrying
labels from a set of at most `t` labels, two columns of one label are at least `x + 1`
apart. -/
theorem exists_far_pair {L : Type*} [DecidableEq L] (t x : ℕ) (G : Finset ℕ)
    (lab : ℕ → L) (T : Finset L) (hT : T.card ≤ t) (hlab : ∀ u ∈ G, lab u ∈ T)
    (hG : t * (x + 1) < G.card) :
    ∃ u ∈ G, ∃ v ∈ G, lab u = lab v ∧ u + (x + 1) ≤ v := by
  classical
  have hmul : T.card * (x + 1) < G.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hT) hG
  have hfib' : ∃ ℓ ∈ T, x + 1 < (G.filter fun u => lab u = ℓ).card := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have hsub : G ⊆ T.biUnion fun ℓ => G.filter fun u => lab u = ℓ := fun u hu =>
      mem_biUnion.2 ⟨lab u, hlab u hu, mem_filter.2 ⟨hu, rfl⟩⟩
    have := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ ℓ ∈ T, (G.filter fun u => lab u = ℓ).card ≤ ∑ _ℓ ∈ T, (x + 1) := sum_le_sum hno
    rw [sum_const_nat (fun _ _ => rfl)] at h2
    omega
  obtain ⟨ℓ, -, hfib⟩ := hfib'
  set Fb := G.filter fun u => lab u = ℓ with hFb
  have hne : Fb.Nonempty := card_pos.1 (by omega)
  have hsub : Fb ⊆ Icc (Fb.min' hne) (Fb.max' hne) := fun u hu =>
    mem_Icc.2 ⟨Fb.min'_le u hu, Fb.le_max' u hu⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hmin : Fb.min' hne ∈ G ∧ lab (Fb.min' hne) = ℓ := mem_filter.1 (Fb.min'_mem hne)
  have hmax : Fb.max' hne ∈ G ∧ lab (Fb.max' hne) = ℓ := mem_filter.1 (Fb.max'_mem hne)
  exact ⟨_, hmin.1, _, hmax.1, hmin.2.trans hmax.2.symm, by omega⟩

/-- **Row 45e** (Case 1b, mrw. 2728–2734; P2 G3.4).  A span of height
`h ≥ 4t(X' + 2) + 3s + 1` whose rows are `ys ≤ yn` (with `h = yn - ys`), against a seed whose
rows lie in `[m, M]` with `M - m ≤ s - 1`, reaches `D = 2t(X' + 2) + s + 1` rows above the
highest or below the lowest seed row. -/
theorem case1b_extreme (t s X' : ℕ) (m M ys yn : ℤ) (hmM : M - m ≤ s - 1)
    (hlong : (4 * t * (X' + 2) + 3 * s + 1 : ℤ) ≤ yn - ys) :
    M + (2 * t * (X' + 2) + s + 1 : ℤ) ≤ yn ∨ ys ≤ m - (2 * t * (X' + 2) + s + 1 : ℤ) := by
  have h2 : (4 * t * (X' + 2) : ℤ) = 2 * (2 * t * (X' + 2)) := by ring
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  omega

/-- **Row 45e** (Case 1b count, P2 G3.4).  The rows from `max(M + 1, y_a)` to `M + D - 1`
with `y_a ≤ M + t + s` outnumber the `t(2(X' + 1) + 1)` width/orientation signatures of B15. -/
theorem case1b_count (t s X' : ℕ) :
    t * (2 * (X' + 1) + 1) < (2 * t * (X' + 2) + s + 1) - t - s := by
  have : 2 * t * (X' + 2) + s + 1 - t - s = 2 * t * X' + 3 * t + 1 := by
    rw [show 2 * t * (X' + 2) = 2 * t * X' + 3 * t + t by ring]; omega
  rw [this]; nlinarith

/-! ## Non-vacuity -/

/-- `cone_count` at the plan's example `t = s = 1`, `K = 10240`, east line
(PLAN §5.11.7): one class, height `0`, columns `0 … 10239`, no exceptional column.  The
conclusion is the class repeat (columns `0 < 1`, heights `0 ≤ 0`), which `cone_count`
derives from the printed bound. -/
example : ClassRepeat 0 10239 ∅ (fun _ : ℕ => ()) (fun _ => 0) ∨
    TallFirstOccurrence 1 1 0 10239 ∅ (fun _ : ℕ => ()) (fun _ => 0) :=
  cone_count 1 1 0 10239 le_rfl (by norm_num) ∅ (by simp) _ _ {()} (by simp)
    (fun _ _ => mem_singleton_self _) (by rw [theorem46Bound_one_one])

/-- `cone_count` cannot conclude a tall first occurrence on the east line: the repeat
branch is the one realised (heights `0`). -/
example : ¬TallFirstOccurrence 1 1 0 10239 ∅ (fun _ : ℕ => ()) (fun _ => 0) := by
  rintro ⟨x, -, hx⟩
  simp at hx

/-- `case1a_reach` at `t = s = 1`, `x = 0`: `h = 41 > 40` and `41 < 4(X' + 2) + 4` force
`X' > 6` (here `X' = 9`). -/
example : 1 * (0 + 3) + 3 * 1 < 9 :=
  case1a_reach 1 1 0 41 9 le_rfl (by norm_num) (by norm_num)

/-- `exists_far_pair`: five columns, one label, `t = 1`, `x = 3`: columns `0` and `4`. -/
example : ∃ u ∈ range 5, ∃ v ∈ range 5, (fun _ : ℕ => ()) u = (fun _ : ℕ => ()) v ∧
    u + (3 + 1) ≤ v :=
  exists_far_pair 1 3 (range 5) (fun _ => ()) {()} (by simp) (fun _ _ => mem_singleton_self _)
    (by simp)

end MRW20
end Tile
