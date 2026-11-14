/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.PolyPath
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.LocallyFinite

/-!
# MW17's printed finite real-plane curves

MW17, Section 2.3.1, Definitions 2.8, 2.11, 2.12 and Observations 2.9, 2.10.

The paper writes curves as total expressions on `[0,1]`.  The definitions below
are total functions `ℝ → Plane`; all curve predicates restrict them to
`Set.Icc 0 1`.

At an internal subdivision point, `printedConcat` assigns the point to the
piece beginning there.  Endpoint matching proves the paper's formula on both
closed adjacent piece intervals.  The final point `1` is assigned to the last
piece.  The zero-piece family is the constant zero curve.
-/

namespace Tile
namespace Geometry
namespace RealPlane
namespace Printed

open Set Function
open scoped ENNReal NNReal Topology unitInterval

noncomputable section

/-! ## Curve predicates -/

def IsCurve (f : ℝ → Plane) : Prop :=
  ContinuousOn f (Set.Icc 0 1)

def IsSimpleCurve (f : ℝ → Plane) : Prop :=
  IsCurve f ∧ Set.InjOn f (Set.Icc 0 1)

def IsClosedSimpleCurve (f : ℝ → Plane) : Prop :=
  IsCurve f ∧ f 0 = f 1 ∧ Set.InjOn f (Set.Ico 0 1)

def FiniteLength (f : ℝ → Plane) : Prop :=
  eVariationOn f (Set.Icc 0 1) ≠ ⊤

def curveRange (f : ℝ → Plane) : Set Plane :=
  f '' Set.Icc 0 1

/-! ## Equal-subdivision concatenation: Definition 2.8 -/

def cutTime (k i : ℕ) : ℝ :=
  (i : ℝ) / (k : ℝ)

def pieceInterval (k : ℕ) (i : Fin k) : Set ℝ :=
  Set.Icc (cutTime k i.val) (cutTime k (i.val + 1))

def lastIndex (k : ℕ) (hk : 0 < k) : Fin k :=
  ⟨k - 1, by omega⟩

noncomputable def printedIndex (k : ℕ) (hk : 0 < k) (x : ℝ) : Fin k :=
  ⟨min ⌊x * (k : ℝ)⌋₊ (k - 1), by
    have hle := Nat.min_le_right ⌊x * (k : ℝ)⌋₊ (k - 1)
    omega⟩

def localParameter (k : ℕ) (i : Fin k) (x : ℝ) : ℝ :=
  x * (k : ℝ) - (i.val : ℝ)

noncomputable def printedConcat (k : ℕ) (f : Fin k → ℝ → Plane) : ℝ → Plane :=
  fun x =>
    if hk : 0 < k then
      let i := printedIndex k hk x
      f i (localParameter k i x)
    else
      (0, 0)

def EndpointMatched {k : ℕ} (f : Fin k → ℝ → Plane) : Prop :=
  ∀ i : ℕ, (h : i + 1 < k) →
    f ⟨i, by omega⟩ 1 = f ⟨i + 1, h⟩ 0

private theorem cutTime_strictMono {k : ℕ} (hk : 0 < k) :
    StrictMono (cutTime k) := by
  intro i j hij
  unfold cutTime
  have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) hkReal

private theorem cutTime_monotone (k : ℕ) : Monotone (cutTime k) := by
  intro i j hij
  by_cases hk : k = 0
  · subst k
    simp [cutTime]
  · exact (cutTime_strictMono (Nat.pos_of_ne_zero hk)).monotone hij

private theorem localParameter_mem_Icc_of_piece
    {k : ℕ} (hk : 0 < k) (i : Fin k) {x : ℝ}
    (hx : x ∈ pieceInterval k i) :
    localParameter k i x ∈ Set.Icc (0 : ℝ) 1 := by
  have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  change cutTime k i.val ≤ x ∧ x ≤ cutTime k (i.val + 1) at hx
  unfold localParameter
  constructor
  · have hleft := (div_le_iff₀ hkReal).mp hx.1
    unfold cutTime at hleft
    linarith
  · have hright := (le_div_iff₀ hkReal).mp hx.2
    unfold cutTime at hright
    norm_num [Nat.cast_add, Nat.cast_one] at hright ⊢
    linarith

private theorem localParameter_left_endpoint
    {k : ℕ} (hk : 0 < k) (i : Fin k) :
    localParameter k i (cutTime k i.val) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold localParameter cutTime
  rw [div_mul_cancel₀ _ hk0]
  ring

private theorem localParameter_right_endpoint
    {k : ℕ} (hk : 0 < k) (i : Fin k) :
    localParameter k i (cutTime k (i.val + 1)) = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold localParameter cutTime
  rw [div_mul_cancel₀ _ hk0]
  push_cast
  ring

private theorem localParameter_last_one
    {k : ℕ} (hk : 0 < k) :
    localParameter k (lastIndex k hk) 1 = 1 := by
  unfold localParameter lastIndex
  dsimp only
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring

private theorem printedIndex_eq_of_mem_Ico
    {k : ℕ} (hk : 0 < k) (i : Fin k) {x : ℝ}
    (hx : x ∈ Set.Ico (cutTime k i.val) (cutTime k (i.val + 1))) :
    printedIndex k hk x = i := by
  apply Fin.ext
  unfold printedIndex
  simp only [Fin.val_mk]
  have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hscaled :
      x * (k : ℝ) ∈ Set.Ico (i.val : ℝ) ((i.val : ℝ) + 1) := by
    constructor
    · simpa [cutTime] using (div_le_iff₀ hkReal).mp hx.1
    · have h := (lt_div_iff₀ hkReal).mp hx.2
      norm_num [cutTime, Nat.cast_add, Nat.cast_one] at h ⊢
      exact h
  have hfloor : ⌊x * (k : ℝ)⌋₊ = i.val :=
    Nat.floor_eq_on_Ico i.val _ hscaled
  rw [hfloor, Nat.min_eq_left]
  omega

private theorem printedIndex_one {k : ℕ} (hk : 0 < k) :
    printedIndex k hk 1 = lastIndex k hk := by
  apply Fin.ext
  change min ⌊(1 : ℝ) * (k : ℝ)⌋₊ (k - 1) = k - 1
  simp [lastIndex, Nat.min_eq_right, hk]

private theorem printedIndex_val_eq_floor
    {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (printedIndex k hk x).val = ⌊x * (k : ℝ)⌋₊ := by
  unfold printedIndex
  simp only [Fin.val_mk]
  apply Nat.min_eq_left
  have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlt : x * (k : ℝ) < (k : ℝ) := by
    nlinarith [hx.2, hkReal]
  have hfloor : ⌊x * (k : ℝ)⌋₊ < k := by
    rw [Nat.floor_lt' hk.ne']
    exact hlt
  omega

private theorem selected_local_mem_Ico
    {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    localParameter k (printedIndex k hk x) x ∈ Set.Ico (0 : ℝ) 1 := by
  have hi := printedIndex_val_eq_floor hk hx
  have hnonneg : 0 ≤ x * (k : ℝ) :=
    mul_nonneg hx.1 (Nat.cast_nonneg k)
  have hfloorLe : (⌊x * (k : ℝ)⌋₊ : ℝ) ≤ x * (k : ℝ) :=
    Nat.floor_le hnonneg
  have hltFloor : x * (k : ℝ) < (⌊x * (k : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  unfold localParameter
  rw [hi]
  constructor <;> linarith

private theorem selected_local_mem_Icc
    {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    localParameter k (printedIndex k hk x) x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [printedIndex_one, localParameter_last_one]
    exact ⟨by norm_num, by norm_num⟩
  · have h := selected_local_mem_Ico hk ⟨hx.1, hlt⟩
    exact ⟨h.1, h.2.le⟩

private theorem selected_local_lt_one_of_not_last
    {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hnotLast : (printedIndex k hk x).val + 1 < k) :
    localParameter k (printedIndex k hk x) x < 1 := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · have hlast := congrArg Fin.val (printedIndex_one hk)
    simp [lastIndex] at hlast
    omega
  · exact (selected_local_mem_Ico hk ⟨hx.1, hlt⟩).2

/-- Definition 2.8 on a half-open piece interval. -/
theorem printedConcat_eq_on_Ico
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane)
    (i : Fin k) {x : ℝ}
    (hx : x ∈ Set.Ico (cutTime k i.val) (cutTime k (i.val + 1))) :
    printedConcat k f x = f i (localParameter k i x) := by
  rw [printedConcat, dif_pos hk]
  dsimp only
  rw [printedIndex_eq_of_mem_Ico hk i hx]

/-- Selector form of Definition 2.8. -/
theorem printedConcat_eq_selected
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane) (x : ℝ) :
    printedConcat k f x =
      f (printedIndex k hk x) (localParameter k (printedIndex k hk x) x) := by
  rw [printedConcat, dif_pos hk]

@[simp]
theorem printedConcat_at_zero
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane) :
    printedConcat k f 0 = f ⟨0, hk⟩ 0 := by
  have hidx : printedIndex k hk 0 = (⟨0, hk⟩ : Fin k) := by
    apply Fin.ext
    simp [printedIndex]
  rw [printedConcat_eq_selected hk f 0, hidx]
  simp [localParameter]

@[simp]
theorem printedConcat_at_one
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane) :
    printedConcat k f 1 = f (lastIndex k hk) 1 := by
  rw [printedConcat_eq_selected hk f 1, printedIndex_one]
  exact congrArg (f (lastIndex k hk)) (localParameter_last_one hk)

/-- Endpoint matching extends the formula to every printed closed interval. -/
theorem printedConcat_eq_on_Icc
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane)
    (hmatch : EndpointMatched f) (i : Fin k) {x : ℝ}
    (hx : x ∈ pieceInterval k i) :
    printedConcat k f x = f i (localParameter k i x) := by
  rcases eq_or_lt_of_le hx.2 with hright | hlt
  · subst x
    by_cases hnext : i.val + 1 < k
    · let j : Fin k := ⟨i.val + 1, hnext⟩
      have hjInterval : cutTime k j.val ∈
          Set.Ico (cutTime k j.val) (cutTime k (j.val + 1)) := by
        exact ⟨le_rfl, cutTime_strictMono hk (Nat.lt_succ_self j.val)⟩
      calc
        printedConcat k f (cutTime k (i.val + 1))
            = f j (localParameter k j (cutTime k j.val)) := by
                simpa [j] using printedConcat_eq_on_Ico hk f j hjInterval
        _ = f j 0 := by rw [localParameter_left_endpoint hk]
        _ = f i 1 := (hmatch i.val hnext).symm
        _ = f i (localParameter k i (cutTime k (i.val + 1))) := by
              rw [localParameter_right_endpoint hk]
    · have hilast : i = lastIndex k hk := by
        apply Fin.ext
        simp [lastIndex]
        omega
      subst i
      have hone : cutTime k ((lastIndex k hk).val + 1) = 1 := by
        have hidx : (lastIndex k hk).val + 1 = k := by
          simp [lastIndex]
          omega
        rw [hidx]
        simp [cutTime, hk.ne']
      have hlocal := localParameter_right_endpoint hk (lastIndex k hk)
      rw [hone] at hlocal
      rw [hone, printedConcat_at_one]
      exact congrArg (f (lastIndex k hk)) hlocal.symm
  · exact printedConcat_eq_on_Ico hk f i ⟨hx.1, hlt⟩

private theorem pieceInterval_subset_unit
    {k : ℕ} (hk : 0 < k) (i : Fin k) :
    pieceInterval k i ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  change cutTime k i.val ≤ x ∧ x ≤ cutTime k (i.val + 1) at hx
  constructor
  · have hleft : 0 ≤ cutTime k i.val := by
      unfold cutTime
      exact div_nonneg (Nat.cast_nonneg _) hkReal.le
    exact hleft.trans hx.1
  · have hnumNat : i.val + 1 ≤ k := by omega
    have hnum : ((i.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hnumNat
    have hdiv : cutTime k (i.val + 1) ≤ 1 := by
      unfold cutTime
      exact (div_le_one hkReal).2 hnum
    exact hx.2.trans hdiv

private theorem pieceInterval_cover {k : ℕ} (hk : 0 < k) :
    (⋃ i : Fin k, pieceInterval k i) = Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact pieceInterval_subset_unit hk i hi
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · refine Set.mem_iUnion.mpr ⟨lastIndex k hk, ?_⟩
      change cutTime k (lastIndex k hk).val ≤ (1 : ℝ) ∧
        (1 : ℝ) ≤ cutTime k ((lastIndex k hk).val + 1)
      have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      constructor
      · have hnum : ((lastIndex k hk).val : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (lastIndex k hk).isLt.le
        unfold cutTime
        exact (div_le_one hkReal).2 hnum
      · have hidx : (lastIndex k hk).val + 1 = k := by
          simp [lastIndex]
          omega
        rw [hidx]
        simp [cutTime, hk.ne']
    · let i := printedIndex k hk x
      have hu := selected_local_mem_Ico hk ⟨hx.1, hlt⟩
      have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change cutTime k i.val ≤ x ∧ x ≤ cutTime k (i.val + 1)
      have hu' := hu
      unfold localParameter at hu'
      constructor
      · change (i.val : ℝ) / (k : ℝ) ≤ x
        apply (div_le_iff₀ hkReal).2
        linarith [hu'.1]
      · change x ≤ ((i.val + 1 : ℕ) : ℝ) / (k : ℝ)
        apply (le_div_iff₀ hkReal).2
        norm_num [Nat.cast_add, Nat.cast_one]
        exact (le_of_lt (by linarith [hu'.2]))

/-- Observation 2.9. -/
theorem observation_2_9
    {k : ℕ} (f : Fin k → ℝ → Plane)
    (hcurve : ∀ i, IsCurve (f i))
    (hmatch : EndpointMatched f) :
    IsCurve (printedConcat k f) := by
  cases k with
  | zero =>
      unfold IsCurve
      have hzero :
          printedConcat 0 f = fun _ : ℝ => ((0, 0) : Plane) := by
        funext x
        simp [printedConcat]
      rw [hzero]
      exact continuousOn_const
  | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos _
      unfold IsCurve
      rw [← pieceInterval_cover hk]
      apply (locallyFinite_of_finite (pieceInterval (k + 1))).continuousOn_iUnion
      · intro i
        exact isClosed_Icc
      · intro i
        refine ContinuousOn.congr ?_ (fun x hx =>
          printedConcat_eq_on_Icc hk f hmatch i hx)
        refine (hcurve i).comp ?_ ?_
        · have hcont : Continuous (fun x : ℝ => localParameter (k + 1) i x) := by
            unfold localParameter
            fun_prop
          exact hcont.continuousOn
        · intro x hx
          exact localParameter_mem_Icc_of_piece hk i hx

/-- Definition 2.8's range identity. -/
theorem printedConcat_image
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane)
    (hmatch : EndpointMatched f) :
    printedConcat k f '' Set.Icc (0 : ℝ) 1 =
      ⋃ i : Fin k, curveRange (f i) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hcover : x ∈ ⋃ i : Fin k, pieceInterval k i := by
      rw [pieceInterval_cover hk]
      exact hx
    rcases Set.mem_iUnion.mp hcover with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    refine ⟨localParameter k i x, localParameter_mem_Icc_of_piece hk i hi, ?_⟩
    exact (printedConcat_eq_on_Icc hk f hmatch i hi).symm
  · intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, u, hu, rfl⟩
    have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    let x : ℝ := ((i.val : ℝ) + u) / (k : ℝ)
    have hpiece : x ∈ pieceInterval k i := by
      change (i.val : ℝ) / (k : ℝ) ≤ x ∧
        x ≤ ((i.val + 1 : ℕ) : ℝ) / (k : ℝ)
      unfold x
      constructor
      · exact (div_le_div_iff_of_pos_right hkReal).2 (by linarith [hu.1])
      · apply (div_le_div_iff_of_pos_right hkReal).2
        norm_num [Nat.cast_add, Nat.cast_one]
        linarith [hu.2]
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := pieceInterval_subset_unit hk i hpiece
    refine ⟨x, hx, ?_⟩
    have hformula := printedConcat_eq_on_Icc hk f hmatch i hpiece
    have hlocal : localParameter k i x = u := by
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkReal
      unfold localParameter x
      rw [div_mul_cancel₀ _ hk0]
      ring
    simpa [hlocal] using hformula

private theorem printedConcat_finiteLength
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane)
    (hmatch : EndpointMatched f)
    (hfinite : ∀ i, FiniteLength (f i)) :
    FiniteLength (printedConcat k f) := by
  unfold FiniteLength
  let T : ℕ → ℝ := cutTime k
  have hT : Monotone T := cutTime_monotone k
  have hsum := eVariationOn.sum' (printedConcat k f) hT (n := k)
  have hsum' :
      (∑ i ∈ Finset.range k,
          eVariationOn (printedConcat k f) (Set.Icc (T i) (T (i + 1)))) =
        eVariationOn (printedConcat k f) (Set.Icc (0 : ℝ) 1) := by
    simpa [T, cutTime, hk.ne'] using hsum
  rw [← hsum']
  apply ENNReal.sum_ne_top.2
  intro i hi
  have hi' : i < k := Finset.mem_range.mp hi
  let ii : Fin k := ⟨i, hi'⟩
  let φ : ℝ → ℝ := fun x => localParameter k ii x
  have heq :
      eVariationOn (printedConcat k f) (Set.Icc (T i) (T (i + 1))) =
        eVariationOn (f ii ∘ φ) (Set.Icc (T i) (T (i + 1))) := by
    apply eVariationOn.eq_of_eqOn
    intro x hx
    have hxPiece : x ∈ pieceInterval k ii := by
      change cutTime k ii.val ≤ x ∧ x ≤ cutTime k (ii.val + 1)
      simpa [T, ii] using hx
    simpa [Function.comp_apply, φ] using
      printedConcat_eq_on_Icc hk f hmatch ii hxPiece
  rw [heq]
  have hmono : MonotoneOn φ (Set.Icc (T i) (T (i + 1))) := by
    intro x hx y hy hxy
    unfold φ localParameter
    have hkReal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hmaps : MapsTo φ (Set.Icc (T i) (T (i + 1))) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    have hxPiece : x ∈ pieceInterval k ii := by
      change cutTime k ii.val ≤ x ∧ x ≤ cutTime k (ii.val + 1)
      simpa [T, ii] using hx
    exact localParameter_mem_Icc_of_piece hk ii hxPiece
  exact ne_top_of_le_ne_top (hfinite ii)
    (eVariationOn.comp_le_of_monotoneOn (f ii) φ hmono hmaps)

/-! ## Observation 2.10 -/

def cyclicShared {k : ℕ} (f : Fin k → ℝ → Plane) (i j : Fin k) : Set Plane :=
  {p |
    (i.val + 1 = j.val ∧ p = f i 1) ∨
    (j.val + 1 = i.val ∧ p = f j 1) ∨
    (i.val + 1 = k ∧ j.val = 0 ∧ p = f i 1) ∨
    (j.val + 1 = k ∧ i.val = 0 ∧ p = f j 1)}

def OnlyCyclicIntersections {k : ℕ} (f : Fin k → ℝ → Plane) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    curveRange (f i) ∩ curveRange (f j) = cyclicShared f i j

private theorem printedConcat_injOn_Ico
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane)
    (hsimple : ∀ i, IsSimpleCurve (f i))
    (hinter : OnlyCyclicIntersections f) :
    Set.InjOn (printedConcat k f) (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  let ix := printedIndex k hk x
  let iy := printedIndex k hk y
  let ux := localParameter k ix x
  let uy := localParameter k iy y
  have hux : ux ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [ix, ux] using selected_local_mem_Ico hk hx
  have huy : uy ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [iy, uy] using selected_local_mem_Ico hk hy
  have huxIcc : ux ∈ Set.Icc (0 : ℝ) 1 := ⟨hux.1, hux.2.le⟩
  have huyIcc : uy ∈ Set.Icc (0 : ℝ) 1 := ⟨huy.1, huy.2.le⟩
  have hxFormula : printedConcat k f x = f ix ux := by
    simpa [ix, ux] using printedConcat_eq_selected hk f x
  have hyFormula : printedConcat k f y = f iy uy := by
    simpa [iy, uy] using printedConcat_eq_selected hk f y
  by_cases hs : ix = iy
  · have hyFormula' : printedConcat k f y = f ix uy := by
      rw [← hs] at hyFormula
      exact hyFormula
    have huv : ux = uy :=
      (hsimple ix).2 huxIcc huyIcc
        (hxFormula.symm.trans (hxy.trans hyFormula'))
    have hval : ix.val = iy.val := congrArg Fin.val hs
    have hvalReal : (ix.val : ℝ) = (iy.val : ℝ) := by exact_mod_cast hval
    change x * (k : ℝ) - (ix.val : ℝ) =
      y * (k : ℝ) - (iy.val : ℝ) at huv
    have hmul : x * (k : ℝ) = y * (k : ℝ) := by
      linarith [huv, hvalReal]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    exact mul_right_cancel₀ hk0 hmul
  · have hp : printedConcat k f x ∈ curveRange (f ix) ∩ curveRange (f iy) := by
      constructor
      · exact ⟨ux, huxIcc, hxFormula.symm⟩
      · exact ⟨uy, huyIcc, (hxy.trans hyFormula).symm⟩
    have hpShared : printedConcat k f x ∈ cyclicShared f ix iy := by
      rw [← hinter ix iy hs]
      exact hp
    change
      (ix.val + 1 = iy.val ∧ printedConcat k f x = f ix 1) ∨
      (iy.val + 1 = ix.val ∧ printedConcat k f x = f iy 1) ∨
      (ix.val + 1 = k ∧ iy.val = 0 ∧ printedConcat k f x = f ix 1) ∨
      (iy.val + 1 = k ∧ ix.val = 0 ∧ printedConcat k f x = f iy 1)
      at hpShared
    rcases hpShared with hpShared | hpShared | hpShared | hpShared
    · have huOne : ux = 1 :=
        (hsimple ix).2 huxIcc (by norm_num)
          (hxFormula.symm.trans hpShared.2)
      exact ((ne_of_lt hux.2) huOne).elim
    · have huOne : uy = 1 :=
        (hsimple iy).2 huyIcc (by norm_num)
          (hyFormula.symm.trans (hxy.symm.trans hpShared.2))
      exact ((ne_of_lt huy.2) huOne).elim
    · have huOne : ux = 1 :=
        (hsimple ix).2 huxIcc (by norm_num)
          (hxFormula.symm.trans hpShared.2.2)
      exact ((ne_of_lt hux.2) huOne).elim
    · have huOne : uy = 1 :=
        (hsimple iy).2 huyIcc (by norm_num)
          (hyFormula.symm.trans (hxy.symm.trans hpShared.2.2))
      exact ((ne_of_lt huy.2) huOne).elim

theorem single_piece_hypotheses_false
    (f : Fin 1 → ℝ → Plane)
    (hsimple : IsSimpleCurve (f 0))
    (hclose : f 0 1 = f 0 0) : False := by
  have h01 : (0 : ℝ) = 1 :=
    hsimple.2 (by norm_num) (by norm_num) hclose.symm
  norm_num at h01

theorem observation_2_10
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane)
    (hsimple : ∀ i, IsSimpleCurve (f i))
    (hfinite : ∀ i, FiniteLength (f i))
    (hmatch : EndpointMatched f)
    (hclose : f (lastIndex k hk) 1 = f ⟨0, hk⟩ 0)
    (hinter : OnlyCyclicIntersections f) :
    IsClosedSimpleCurve (printedConcat k f) ∧
      FiniteLength (printedConcat k f) := by
  constructor
  · refine ⟨observation_2_9 f (fun i => (hsimple i).1) hmatch, ?_,
        printedConcat_injOn_Ico hk f hsimple hinter⟩
    rw [printedConcat_at_zero, printedConcat_at_one]
    exact hclose.symm
  · exact printedConcat_finiteLength hk f hmatch hfinite

/-! ## Definition 2.11 -/

def lineSegment (A B : Plane) : ℝ → Plane :=
  fun x => A + x • (B - A)

@[simp]
theorem lineSegment_eq_lineMap (A B : Plane) (x : ℝ) :
    lineSegment A B x = AffineMap.lineMap A B x := by
  simp [lineSegment, AffineMap.lineMap_apply_module', add_comm]

theorem lineSegment_isCurve (A B : Plane) : IsCurve (lineSegment A B) := by
  unfold IsCurve
  have hcont : Continuous (fun x : ℝ => A + x • (B - A)) := by
    fun_prop
  exact hcont.continuousOn

theorem lineSegment_isSimple {A B : Plane} (hne : A ≠ B) :
    IsSimpleCurve (lineSegment A B) := by
  refine ⟨lineSegment_isCurve A B, ?_⟩
  intro x hx y hy hxy
  have hpath :
      segmentPath A B ⟨x, hx⟩ = segmentPath A B ⟨y, hy⟩ := by
    simpa [segmentPath_apply, lineSegment_eq_lineMap] using hxy
  have hsub : (⟨x, hx⟩ : unitInterval) = ⟨y, hy⟩ :=
    segmentPath_injective hne hpath
  exact congrArg Subtype.val hsub

theorem lineSegment_finiteLength (A B : Plane) :
    FiniteLength (lineSegment A B) := by
  have hloc :
      LocallyBoundedVariationOn (AffineMap.lineMap A B : ℝ → Plane)
        (Set.univ : Set ℝ) :=
    (lipschitzWith_lineMap A B).locallyBoundedVariationOn Set.univ
  have hvar :
      BoundedVariationOn (AffineMap.lineMap A B : ℝ → Plane)
        (Set.Icc (0 : ℝ) 1) := by
    simpa only [Set.univ_inter] using hloc 0 1 (by simp) (by simp)
  unfold FiniteLength
  have heq :
      eVariationOn (lineSegment A B) (Set.Icc (0 : ℝ) 1) =
        eVariationOn (AffineMap.lineMap A B) (Set.Icc (0 : ℝ) 1) := by
    apply eVariationOn.eq_of_eqOn
    intro x hx
    exact lineSegment_eq_lineMap A B x
  rw [heq]
  exact hvar

@[simp]
theorem lineSegment_image (A B : Plane) :
    lineSegment A B '' Set.Icc (0 : ℝ) 1 = segment ℝ A B := by
  simpa only [lineSegment_eq_lineMap] using
    (segment_eq_image_lineMap (𝕜 := ℝ) A B).symm

/-! ## Definition 2.12 -/

@[simp]
theorem vertexAt_map
    {α β : Type*} (g : α → β) (a : α) (rest : List α) (n : ℕ) :
    vertexAt (g a) (rest.map g) n = g (vertexAt a rest n) := by
  induction rest generalizing a n with
  | nil => simp [vertexAt]
  | cons b rest ih =>
      cases n with
      | zero => simp [vertexAt]
      | succ n => simpa [vertexAt] using ih (a := b) (n := n)

def edgePieces (a : Position 2) (rest : List (Position 2))
    (i : Fin rest.length) : ℝ → Plane :=
  lineSegment (toReal (vertexAt a rest i.val))
    (toReal (vertexAt a rest (i.val + 1)))

private theorem edgePieces_matched
    (a : Position 2) (rest : List (Position 2)) :
    EndpointMatched (edgePieces a rest) := by
  intro i hi
  simp [edgePieces, lineSegment]

noncomputable def E (a : Position 2) (rest : List (Position 2)) : ℝ → Plane :=
  fun s =>
    if hrest : rest = [] then
      toReal a
    else if hs : s = 1 then
      toReal (vertexAt a rest rest.length)
    else
      let hk : 0 < rest.length := List.length_pos_of_ne_nil hrest
      let i := printedIndex rest.length hk s
      edgePieces a rest i (localParameter rest.length i s)

@[simp]
theorem E_singleton (a : Position 2) : E a [] = fun _ => toReal a := by
  funext s
  simp [E]

@[simp]
theorem E_at_one (a : Position 2) (rest : List (Position 2)) :
    E a rest 1 = toReal (vertexAt a rest rest.length) := by
  by_cases hrest : rest = []
  · subst rest
    simp [E]
  · simp [E, hrest]

theorem E_eq_floor_formula
    (a : Position 2) (rest : List (Position 2))
    (hne : rest ≠ []) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    E a rest s =
      lineSegment
        (toReal (vertexAt a rest ⌊s * (rest.length : ℝ)⌋₊))
        (toReal (vertexAt a rest (⌊s * (rest.length : ℝ)⌋₊ + 1)))
        (s * (rest.length : ℝ) - (⌊s * (rest.length : ℝ)⌋₊ : ℝ)) := by
  have hk : 0 < rest.length := List.length_pos_of_ne_nil hne
  have hs1 : s ≠ 1 := ne_of_lt hs.2
  rw [E, dif_neg hne, dif_neg hs1]
  dsimp only
  have hi := printedIndex_val_eq_floor hk hs
  simp only [edgePieces, localParameter]
  rw [hi]

theorem E_eq_printedConcat
    (a : Position 2) (rest : List (Position 2)) (hne : rest ≠ []) :
    Set.EqOn (E a rest)
      (printedConcat rest.length (edgePieces a rest)) (Set.Icc (0 : ℝ) 1) := by
  intro s hs
  have hk : 0 < rest.length := List.length_pos_of_ne_nil hne
  by_cases hs1 : s = 1
  · subst s
    rw [E_at_one, printedConcat_at_one hk]
    have hidx : (lastIndex rest.length hk).val + 1 = rest.length := by
      simp [lastIndex]
      omega
    simp only [edgePieces, lineSegment_eq_lineMap, AffineMap.lineMap_apply_one]
    rw [hidx]
  · rw [E, dif_neg hne, dif_neg hs1]
    dsimp only
    exact (printedConcat_eq_selected hk (edgePieces a rest) s).symm

theorem E_isCurve (a : Position 2) (rest : List (Position 2)) :
    IsCurve (E a rest) := by
  by_cases hne : rest = []
  · subst rest
    have hcont : Continuous (fun _ : ℝ => toReal a) := continuous_const
    simpa [IsCurve, E] using hcont.continuousOn
  · have hcat := observation_2_9 (edgePieces a rest)
      (fun i => lineSegment_isCurve _ _) (edgePieces_matched a rest)
    exact ContinuousOn.congr hcat (E_eq_printedConcat a rest hne)

private theorem edgeSegment_cons_succ
    (a b : Plane) (rest : List Plane) (i : ℕ) :
    edgeSegment a (b :: rest) (i + 1) = edgeSegment b rest i := by
  simp [edgeSegment, vertexAt, Nat.add_assoc]

private theorem polyCarrier_eq_iUnion_edgeSegment (a : Plane) :
    ∀ rest : List Plane, rest ≠ [] →
      polyCarrier a rest = ⋃ i : Fin rest.length, edgeSegment a rest i.val
  | [], hne => False.elim (hne rfl)
  | [b], _ => by
      ext x
      simp [polyCarrier, edgeSegment, vertexAt]
  | b :: c :: rest, _ => by
      have ih := polyCarrier_eq_iUnion_edgeSegment b (c :: rest) (by simp)
      ext x
      constructor
      · intro hx
        change x ∈ segment ℝ a b ∪ polyCarrier b (c :: rest) at hx
        rcases hx with hx | hx
        · refine Set.mem_iUnion.mpr ⟨⟨0, by simp⟩, ?_⟩
          simpa [edgeSegment, vertexAt] using hx
        · rw [ih] at hx
          rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
          refine Set.mem_iUnion.mpr ⟨i.succ, ?_⟩
          simpa [edgeSegment_cons_succ] using hi
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        revert hi
        refine Fin.cases ?_ (fun j hi => ?_) i
        · intro hi
          left
          simpa [edgeSegment, vertexAt] using hi
        · right
          rw [ih]
          exact Set.mem_iUnion.mpr ⟨j, by
            simpa [edgeSegment_cons_succ] using hi⟩

private theorem edgePieces_image_union
    (a : Position 2) (rest : List (Position 2)) (hne : rest ≠ []) :
    (⋃ i : Fin rest.length, curveRange (edgePieces a rest i)) =
      polyCarrier (toReal a) (rest.map toReal) := by
  rw [polyCarrier_eq_iUnion_edgeSegment (toReal a) (rest.map toReal)
    (by simpa using hne)]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast (by simp) i, ?_⟩
    change x ∈ lineSegment
      (toReal (vertexAt a rest i.val))
      (toReal (vertexAt a rest (i.val + 1))) '' Set.Icc (0 : ℝ) 1 at hi
    rw [lineSegment_image] at hi
    simpa only [edgeSegment, vertexAt_map, Fin.coe_cast] using hi
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast (by simp) i, ?_⟩
    have hi' : x ∈ segment ℝ
        (toReal (vertexAt a rest i.val))
        (toReal (vertexAt a rest (i.val + 1))) := by
      simpa only [edgeSegment, vertexAt_map] using hi
    change x ∈ lineSegment
      (toReal (vertexAt a rest i.val))
      (toReal (vertexAt a rest (i.val + 1))) '' Set.Icc (0 : ℝ) 1
    rw [lineSegment_image]
    exact hi'

theorem E_image (a : Position 2) (rest : List (Position 2)) :
    E a rest '' Set.Icc (0 : ℝ) 1 =
      Set.range (canonicalEmbedding a rest) := by
  by_cases hne : rest = []
  · subst rest
    rw [range_canonicalEmbedding]
    simp [E, polyCarrier]
  · calc
      E a rest '' Set.Icc (0 : ℝ) 1
          = printedConcat rest.length (edgePieces a rest) '' Set.Icc (0 : ℝ) 1 :=
              Set.image_congr (E_eq_printedConcat a rest hne)
      _ = ⋃ i : Fin rest.length, curveRange (edgePieces a rest i) :=
              printedConcat_image (List.length_pos_of_ne_nil hne) _
                (edgePieces_matched a rest)
      _ = polyCarrier (toReal a) (rest.map toReal) :=
              edgePieces_image_union a rest hne
      _ = Set.range (canonicalEmbedding a rest) :=
              (range_canonicalEmbedding a rest).symm

private theorem edgeEndpoints_ne_of_simple (a : Plane) :
    ∀ {rest : List Plane}, SimplePolyline a rest →
      ∀ {i : ℕ}, i < rest.length →
        vertexAt a rest i ≠ vertexAt a rest (i + 1)
  | [], _, i, hi => by simp at hi
  | [b], hsimple, i, hi => by
      have hi0 : i = 0 := by
        simp only [List.length_cons, List.length_nil] at hi
        omega
      subst i
      simpa [SimplePolyline, vertexAt] using hsimple
  | b :: c :: rest, hsimple, 0, _ => by
      simpa [SimplePolyline, vertexAt] using hsimple.1
  | b :: c :: rest, hsimple, i + 1, hi => by
      apply edgeEndpoints_ne_of_simple b hsimple.2.2
      simp only [List.length_cons] at hi ⊢
      omega

private theorem firstPoint_not_mem_tailCarrier
    {a b : Plane} {rest : List Plane}
    (hsimple : SimplePolyline a (b :: rest)) :
    a ∉ polyCarrier b rest := by
  cases rest with
  | nil =>
      change a ≠ b at hsimple
      simpa [polyCarrier] using hsimple
  | cons c rest =>
      intro ha
      have hfirst : a ∈ Set.range (segmentPath a b) :=
        ⟨0, (segmentPath a b).source⟩
      have htail : a ∈ Set.range (polyPath b (c :: rest)) := by
        rw [range_polyPath]
        exact ha
      have hsingle : a ∈ ({b} : Set Plane) := by
        rw [← hsimple.2.1]
        exact ⟨hfirst, htail⟩
      exact hsimple.1 (Set.mem_singleton_iff.mp hsingle)

private theorem edgeSegment_intersection_of_simple_of_lt (a : Plane) :
    ∀ {rest : List Plane}, (hsimple : SimplePolyline a rest) →
      ∀ {i j : ℕ}, i < rest.length → j < rest.length → i < j →
        edgeSegment a rest i ∩ edgeSegment a rest j =
          if i + 1 = j then ({vertexAt a rest j} : Set Plane) else ∅
  | [], _, i, j, hi, _, _ => by simp at hi
  | [b], _, i, j, hi, hj, hij => by
      simp only [List.length_cons, List.length_nil] at hi hj
      omega
  | b :: c :: rest, hsimple, 0, 1, _, _, _ => by
      simp only [if_pos rfl]
      apply Set.Subset.antisymm
      · rintro x ⟨hx, hy⟩
        have hxFirst : x ∈ Set.range (segmentPath a b) := by
          rw [range_segmentPath]
          simpa [edgeSegment, vertexAt] using hx
        have hyEdge : x ∈ edgeSegment b (c :: rest) 0 := by
          simpa [edgeSegment_cons_succ] using hy
        have hyCarrier : x ∈ polyCarrier b (c :: rest) :=
          edgeSegment_subset_polyCarrier b (i := 0) (by simp) hyEdge
        have hyTail : x ∈ Set.range (polyPath b (c :: rest)) := by
          rw [range_polyPath]
          exact hyCarrier
        have hsingle : x ∈ ({b} : Set Plane) := by
          rw [← hsimple.2.1]
          exact ⟨hxFirst, hyTail⟩
        simpa [vertexAt] using hsingle
      · intro x hx
        have hxb : x = b := by simpa [vertexAt] using hx
        subst x
        constructor <;> simp [edgeSegment, vertexAt, left_mem_segment, right_mem_segment]
  | b :: c :: rest, hsimple, 0, j + 2, hi, hj, hij => by
      simp only [if_neg (by omega : 0 + 1 ≠ j + 2)]
      apply Set.Subset.antisymm
      · rintro x ⟨hx, hy⟩
        have hxFirst : x ∈ Set.range (segmentPath a b) := by
          rw [range_segmentPath]
          simpa [edgeSegment, vertexAt] using hx
        have hjTail : j + 1 < (c :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        have hyTailEdge : x ∈ edgeSegment b (c :: rest) (j + 1) := by
          simpa [edgeSegment_cons_succ, Nat.add_assoc] using hy
        have hyTailCarrier : x ∈ polyCarrier b (c :: rest) :=
          edgeSegment_subset_polyCarrier b hjTail hyTailEdge
        have hyTail : x ∈ Set.range (polyPath b (c :: rest)) := by
          rw [range_polyPath]
          exact hyTailCarrier
        have hsingle : x ∈ ({b} : Set Plane) := by
          rw [← hsimple.2.1]
          exact ⟨hxFirst, hyTail⟩
        have hxb : x = b := Set.mem_singleton_iff.mp hsingle
        subst x
        have hjRest : j < rest.length := by
          simp only [List.length_cons] at hj
          omega
        have hbDeep : b ∈ edgeSegment c rest j := by
          simpa [edgeSegment_cons_succ, Nat.add_assoc] using hy
        have hbCarrier : b ∈ polyCarrier c rest :=
          edgeSegment_subset_polyCarrier c hjRest hbDeep
        exact (firstPoint_not_mem_tailCarrier hsimple.2.2 hbCarrier).elim
      · simp
  | b :: c :: rest, hsimple, i + 1, j + 1, hi, hj, hij => by
      have hi' : i < (c :: rest).length := by
        simp only [List.length_cons] at hi ⊢
        omega
      have hj' : j < (c :: rest).length := by
        simp only [List.length_cons] at hj ⊢
        omega
      have hij' : i < j := by omega
      simpa [edgeSegment_cons_succ, Nat.add_assoc] using
        edgeSegment_intersection_of_simple_of_lt b hsimple.2.2 hi' hj' hij'

private theorem E_eq_selected
    (a : Position 2) (rest : List (Position 2)) (hne : rest ≠ [])
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    E a rest s =
      edgePieces a rest (printedIndex rest.length (List.length_pos_of_ne_nil hne) s)
        (localParameter rest.length
          (printedIndex rest.length (List.length_pos_of_ne_nil hne) s) s) := by
  rw [E_eq_printedConcat a rest hne hs]
  exact printedConcat_eq_selected (List.length_pos_of_ne_nil hne)
    (edgePieces a rest) s

theorem E_injOn_of_simple
    (a : Position 2) (rest : List (Position 2))
    (hne : rest ≠ [])
    (hsimple : SimplePolyline (toReal a) (rest.map toReal)) :
    IsSimpleCurve (E a rest) := by
  refine ⟨E_isCurve a rest, ?_⟩
  intro x hx y hy hxy
  let hk : 0 < rest.length := List.length_pos_of_ne_nil hne
  let ix := printedIndex rest.length hk x
  let iy := printedIndex rest.length hk y
  let ux := localParameter rest.length ix x
  let uy := localParameter rest.length iy y
  have hux : ux ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [hk, ix, ux] using selected_local_mem_Icc hk hx
  have huy : uy ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [hk, iy, uy] using selected_local_mem_Icc hk hy
  have hxFormula : E a rest x = edgePieces a rest ix ux := by
    simpa [hk, ix, ux] using E_eq_selected a rest hne hx
  have hyFormula : E a rest y = edgePieces a rest iy uy := by
    simpa [hk, iy, uy] using E_eq_selected a rest hne hy
  by_cases hindex : ix = iy
  · have hyFormula' : E a rest y = edgePieces a rest ix uy := by
      rw [← hindex] at hyFormula
      exact hyFormula
    have hixMap : ix.val < (rest.map toReal).length := by
      simpa using ix.isLt
    have hneEdge :
        toReal (vertexAt a rest ix.val) ≠
          toReal (vertexAt a rest (ix.val + 1)) := by
      simpa only [vertexAt_map] using
        edgeEndpoints_ne_of_simple (toReal a) hsimple hixMap
    have huv : ux = uy :=
      (lineSegment_isSimple hneEdge).2 hux huy
        (hxFormula.symm.trans (hxy.trans hyFormula'))
    have hval : ix.val = iy.val := congrArg Fin.val hindex
    have hvalReal : (ix.val : ℝ) = (iy.val : ℝ) := by exact_mod_cast hval
    change x * (rest.length : ℝ) - (ix.val : ℝ) =
      y * (rest.length : ℝ) - (iy.val : ℝ) at huv
    have hmul : x * (rest.length : ℝ) = y * (rest.length : ℝ) := by
      linarith [huv, hvalReal]
    have hk0 : (rest.length : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    exact mul_right_cancel₀ hk0 hmul
  · have hxEdge :
        E a rest x ∈ edgeSegment (toReal a) (rest.map toReal) ix.val := by
      rw [edgeSegment, vertexAt_map, vertexAt_map, ← lineSegment_image]
      exact ⟨ux, hux, hxFormula.symm⟩
    have hyEdge :
        E a rest x ∈ edgeSegment (toReal a) (rest.map toReal) iy.val := by
      rw [edgeSegment, vertexAt_map, vertexAt_map, ← lineSegment_image]
      exact ⟨uy, huy, (hxy.trans hyFormula).symm⟩
    have hixMap : ix.val < (rest.map toReal).length := by simpa using ix.isLt
    have hiyMap : iy.val < (rest.map toReal).length := by simpa using iy.isLt
    rcases lt_trichotomy ix.val iy.val with hlt | heq | hgt
    · have hinter := edgeSegment_intersection_of_simple_of_lt (toReal a)
          hsimple hixMap hiyMap hlt
      have hmem : E a rest x ∈
          if ix.val + 1 = iy.val then
            ({vertexAt (toReal a) (rest.map toReal) iy.val} : Set Plane)
          else ∅ := by
        rw [← hinter]
        exact ⟨hxEdge, hyEdge⟩
      by_cases hadj : ix.val + 1 = iy.val
      · rw [if_pos hadj] at hmem
        have hp : E a rest x = toReal (vertexAt a rest iy.val) := by
          simpa only [vertexAt_map] using Set.mem_singleton_iff.mp hmem
        have hneEdge :
            toReal (vertexAt a rest ix.val) ≠
              toReal (vertexAt a rest (ix.val + 1)) := by
          simpa only [vertexAt_map] using
            edgeEndpoints_ne_of_simple (toReal a) hsimple hixMap
        have hpEnd : E a rest x = edgePieces a rest ix 1 := by
          simp only [edgePieces, lineSegment_eq_lineMap,
            AffineMap.lineMap_apply_one]
          simpa [hadj] using hp
        have huOne : ux = 1 :=
          (lineSegment_isSimple hneEdge).2 hux (by norm_num)
            (hxFormula.symm.trans hpEnd)
        have hnotLast : ix.val + 1 < rest.length := by omega
        have hltOne : ux < 1 := by
          simpa [ix, ux] using
            selected_local_lt_one_of_not_last hk hx hnotLast
        exact ((ne_of_lt hltOne) huOne).elim
      · rw [if_neg hadj] at hmem
        exact False.elim hmem
    · exact (hindex (Fin.ext heq)).elim
    · have hinter := edgeSegment_intersection_of_simple_of_lt (toReal a)
          hsimple hiyMap hixMap hgt
      have hmem : E a rest x ∈
          if iy.val + 1 = ix.val then
            ({vertexAt (toReal a) (rest.map toReal) ix.val} : Set Plane)
          else ∅ := by
        rw [← hinter]
        exact ⟨hyEdge, hxEdge⟩
      by_cases hadj : iy.val + 1 = ix.val
      · rw [if_pos hadj] at hmem
        have hp : E a rest x = toReal (vertexAt a rest ix.val) := by
          simpa only [vertexAt_map] using Set.mem_singleton_iff.mp hmem
        have hneEdge :
            toReal (vertexAt a rest iy.val) ≠
              toReal (vertexAt a rest (iy.val + 1)) := by
          simpa only [vertexAt_map] using
            edgeEndpoints_ne_of_simple (toReal a) hsimple hiyMap
        have hpEnd : E a rest x = edgePieces a rest iy 1 := by
          simp only [edgePieces, lineSegment_eq_lineMap,
            AffineMap.lineMap_apply_one]
          simpa [hadj] using hp
        have huOne : uy = 1 :=
          (lineSegment_isSimple hneEdge).2 huy (by norm_num)
            (hyFormula.symm.trans (hxy.symm.trans hpEnd))
        have hnotLast : iy.val + 1 < rest.length := by omega
        have hltOne : uy < 1 := by
          simpa [iy, uy] using
            selected_local_lt_one_of_not_last hk hy hnotLast
        exact ((ne_of_lt hltOne) huOne).elim
      · rw [if_neg hadj] at hmem
        exact False.elim hmem

theorem E_finiteLength (a : Position 2) (rest : List (Position 2)) :
    FiniteLength (E a rest) := by
  by_cases hne : rest = []
  · subst rest
    unfold FiniteLength
    have hzero : eVariationOn (E a []) (Set.Icc (0 : ℝ) 1) = 0 := by
      apply eVariationOn.constant_on
      rintro x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩
      simp [E]
    rw [hzero]
    simp
  · have hcat := printedConcat_finiteLength
        (List.length_pos_of_ne_nil hne) (edgePieces a rest)
        (edgePieces_matched a rest) (fun i => lineSegment_finiteLength _ _)
    unfold FiniteLength at hcat ⊢
    rw [eVariationOn.eq_of_eqOn (E_eq_printedConcat a rest hne)]
    exact hcat

/-! ## Concrete checks -/

def latticePoint (x y : ℤ) : Position 2 :=
  fun i => Fin.cases x (fun j => Fin.cases y Fin.elim0 j) i

example :
    E (latticePoint 0 0) [latticePoint 1 0, latticePoint 1 1] (1 / 2) =
      toReal (latticePoint 1 0) := by
  have hne : [latticePoint 1 0, latticePoint 1 1] ≠ [] := by simp
  have hs : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  rw [E_eq_floor_formula (latticePoint 0 0)
    [latticePoint 1 0, latticePoint 1 1] hne hs]
  have hfloor :
      ⌊(1 / 2 : ℝ) *
        ([latticePoint 1 0, latticePoint 1 1].length : ℝ)⌋₊ = 1 := by
    norm_num
  rw [hfloor]
  norm_num [lineSegment, latticePoint, vertexAt, toReal]

def sampleSegmentFamily (i : Fin 2) : ℝ → Plane :=
  if i.val = 0 then
    lineSegment (0, 0) (1, 0)
  else
    lineSegment (1, 0) (1, 1)

example :
    printedConcat 2 sampleSegmentFamily (1 / 4) = ((1 / 2 : ℝ), 0) ∧
    printedConcat 2 sampleSegmentFamily (1 / 2) = ((1 : ℝ), 0) ∧
    printedConcat 2 sampleSegmentFamily (3 / 4) = ((1 : ℝ), (1 / 2 : ℝ)) := by
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  have h0 := printedConcat_eq_on_Ico (k := 2) (by omega)
    sampleSegmentFamily i0 (x := (1 / 4 : ℝ)) (by
      simpa [i0, cutTime] using
        (show (1 / 4 : ℝ) ∈ Set.Ico 0 (1 / 2) by norm_num))
  have h1 := printedConcat_eq_on_Ico (k := 2) (by omega)
    sampleSegmentFamily i1 (x := (1 / 2 : ℝ)) (by
      simpa [i1, cutTime] using
        (show (1 / 2 : ℝ) ∈ Set.Ico (1 / 2) 1 by norm_num))
  have h2 := printedConcat_eq_on_Ico (k := 2) (by omega)
    sampleSegmentFamily i1 (x := (3 / 4 : ℝ)) (by
      simpa [i1, cutTime] using
        (show (3 / 4 : ℝ) ∈ Set.Ico (1 / 2) 1 by norm_num))
  constructor
  · norm_num [i0, sampleSegmentFamily, localParameter, lineSegment] at h0 ⊢
    exact h0
  · constructor
    · norm_num [i1, sampleSegmentFamily, localParameter, lineSegment] at h1 ⊢
      exact h1
    · norm_num [i1, sampleSegmentFamily, localParameter, lineSegment] at h2 ⊢
      exact h2

end

end Printed
end RealPlane
end Geometry
end Tile
