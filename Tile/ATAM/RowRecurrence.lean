/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.ForcedPrefix
import Mathlib.Tactic

/-! # Support masks and finite history windows for row recurrence

These are coordinate contracts, not physical row constructors. Birth sets
exclude inherited parents, and vacancy masks are indexed by their live cut.
The finite history theorem retains an explicit trace-compatibility premise.
-/

namespace Tile.ATAM.RowRecurrence

abbrev Pos := Geometry.Position 3

local instance : DecidableEq Pos :=
  fun p q => Fintype.decidablePiFintype p q

/-- Translate only the y coordinate. -/
def shiftY (d : ℤ) (p : Pos) : Pos :=
  fun j => if j = 1 then p j + d else p j

/-- Translate a finite coordinate mask. -/
def moveY (d : ℤ) (A : Finset Pos) : Finset Pos := A.image (shiftY d)

/-- Required occupancy and live required vacancy against a current support. -/
def MaskAt (occupied requiredOccupied requiredVacant : Finset Pos) : Prop :=
  requiredOccupied ⊆ occupied ∧ Disjoint occupied requiredVacant

/-- All strictly earlier row birth sets at their respective offsets. -/
def pastRows (delta : ℤ) (births : ℕ → Finset Pos) (k : ℕ) : Finset Pos :=
  (Finset.range k).biUnion fun j => moveY ((j : ℤ) * delta) (births j)

/-- Seed support, all earlier row births, and the current chronological cut. -/
def atCut (seed : Finset Pos) (delta : ℤ)
    (events : ℕ → List Pos) (k t : ℕ) : Finset Pos :=
  seed ∪ pastRows delta (fun j => (events j).toFinset) k ∪
    moveY ((k : ℤ) * delta) ((events k).take t).toFinset

/-- The three masks: required occupancy, live vacancy, and still-unborn
positions. All four arguments are already in the same global coordinates. -/
def RowMask (occupied requiredOccupied requiredVacant remainingBirths : Finset Pos) : Prop :=
  MaskAt occupied requiredOccupied requiredVacant ∧ Disjoint occupied remainingBirths

/-- Instantiate the three row-local masks at one actual coordinate cut. -/
def rowMaskAtCut (seed : Finset Pos) (delta : ℤ) (events : ℕ → List Pos)
    (requiredOccupied requiredVacant : ℕ → ℕ → Finset Pos) (k t : ℕ) : Prop :=
  RowMask (atCut seed delta events k t)
    (moveY ((k : ℤ) * delta) (requiredOccupied k t))
    (moveY ((k : ℤ) * delta) (requiredVacant k t))
    (moveY ((k : ℤ) * delta) ((events k).drop t).toFinset)

/-- A finite mask lies in the closed y interval. -/
def InBand (lo hi : ℤ) (P : Finset Pos) : Prop :=
  ∀ p ∈ P, lo ≤ p 1 ∧ p 1 ≤ hi

/-- Exact restricted injectivity of (x,z,y mod delta), as in the source analysis §3.1:
distinct cells in one footprint cannot have the same residue triple. -/
def ResidueSeparated (delta : ℤ) (P : Finset Pos) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P,
    p 0 = q 0 → p 2 = q 2 → p 1 % delta = q 1 % delta → p = q

instance (delta : ℤ) (P : Finset Pos) : Decidable (ResidueSeparated delta P) := by
  unfold ResidueSeparated
  infer_instance

@[simp]
theorem shiftY_zero (p : Pos) : shiftY 0 p = p := by
  funext j
  simp [shiftY]

/-- Equality of translates is exactly equality of x,z and the shifted y. -/
theorem shiftY_eq_iff (a b : ℤ) (p q : Pos) :
    shiftY a p = shiftY b q ↔
      p 0 = q 0 ∧ p 2 = q 2 ∧ p 1 + a = q 1 + b := by
  constructor
  · intro h
    exact ⟨by simpa [shiftY] using congrFun h 0,
      by simpa [shiftY] using congrFun h 2,
      by simpa [shiftY] using congrFun h 1⟩
  · rintro ⟨hx, hz, hy⟩
    funext j
    fin_cases j
    · simpa [shiftY] using hx
    · simpa [shiftY] using hy
    · simpa [shiftY] using hz

/-- A positive same-column residue difference is a positive natural row shift. -/
private theorem positive_shift_of_equal_residue
    (delta : ℤ) (hdelta : 0 < delta) (p q : Pos)
    (hx : p 0 = q 0) (hz : p 2 = q 2)
    (hm : p 1 % delta = q 1 % delta) (hlt : p 1 < q 1) :
    ∃ r : ℕ, 0 < r ∧ shiftY 0 q = shiftY ((r : ℤ) * delta) p := by
  have hd : delta ∣ q 1 - p 1 :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm.symm)
  obtain ⟨m, hm⟩ := hd
  have hmpos : 0 < m := by
    by_contra h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hdelta.le (le_of_not_gt h)
    omega
  have hcast : (m.toNat : ℤ) = m := by omega
  refine ⟨m.toNat, by omega, (shiftY_eq_iff _ _ _ _).mpr ?_⟩
  refine ⟨hx.symm, hz.symm, ?_⟩
  rw [hcast]
  nlinarith [hm]

/-- Literal copies at all distinct natural row indices are disjoint exactly
when the finite residue triples distinguish every point of the footprint. -/
theorem periodic_disjoint_iff_residueSeparated
    (delta : ℤ) (hdelta : 0 < delta) (P : Finset Pos) :
    (∀ i j : ℕ, i < j →
      Disjoint (moveY ((i : ℤ) * delta) P)
        (moveY ((j : ℤ) * delta) P)) ↔ ResidueSeparated delta P := by
  constructor
  · intro h p hp q hq hx hz hm
    have no_lt : ∀ p ∈ P, ∀ q ∈ P,
        p 0 = q 0 → p 2 = q 2 → p 1 % delta = q 1 % delta →
        p 1 < q 1 → False := by
      intro p hp q hq hx hz hm hlt
      obtain ⟨r, hr, heq⟩ := positive_shift_of_equal_residue delta hdelta p q hx hz hm hlt
      have hd := Finset.disjoint_left.mp (h 0 r hr)
      apply hd (a := shiftY 0 q)
      · exact Finset.mem_image.mpr ⟨q, hq, by simp⟩
      · exact Finset.mem_image.mpr ⟨p, hp, heq.symm⟩
    have hy : p 1 = q 1 := by
      rcases lt_trichotomy (p 1) (q 1) with hlt | heq | hgt
      · exact (no_lt p hp q hq hx hz hm hlt).elim
      · exact heq
      · exact (no_lt q hq p hp hx.symm hz.symm hm.symm hgt).elim
    funext j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  · intro h i j hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hi
    obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hj
    obtain ⟨hx, hz, hy⟩ := (shiftY_eq_iff _ _ _ _).mp (hpx.trans hqx.symm)
    have hm := congrArg (fun y : ℤ => y % delta) hy
    simp [Int.add_emod] at hm
    have hpq := h p hp q hq hx hz hm
    subst q
    have hij' : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    nlinarith [mul_pos (sub_pos.mpr hij') hdelta]

/-- A finite compatibility gate. For literal masks and Boolean compatibility
tables its quantifiers range only over finite types, so it is decidable. -/
def WindowGate {Case : Type} (delta : ℤ) (D : ℕ)
    (born keepFree : Case → Finset Pos)
    (compatible : Fin (D + 1) → Case → Case → Bool) : Prop :=
  ∀ r : Fin (D + 1), 0 < r.val → ∀ a b, compatible r a b = true →
    Disjoint (born a) (moveY ((r.val : ℤ) * delta) (keepFree b))

instance {Case : Type} [Fintype Case] [DecidableEq Case]
    (delta : ℤ) (D : ℕ) (born keepFree : Case → Finset Pos)
    (compatible : Fin (D + 1) → Case → Case → Bool) :
    Decidable (WindowGate delta D born keepFree compatible) := by
  unfold WindowGate
  infer_instance

/-- A finite row-distance gate and a width bound exclude the entire earlier
history. The trace premise must come from the real controller; seed, same-row
cuts, and required occupied parents are separate obligations. -/
theorem finite_window_excludes_history
    {Case : Type} [Fintype Case] [DecidableEq Case]
    (delta lo hi : ℤ) (D : ℕ)
    (born keepFree : Case → Finset Pos)
    (compatible : Fin (D + 1) → Case → Case → Bool)
    (hdelta : 0 < delta)
    (hband : ∀ a, InBand lo hi (born a ∪ keepFree a))
    (hcut : hi - lo < ((D : ℤ) + 1) * delta)
    (hwindow : ∀ r : Fin (D + 1), 0 < r.val →
      ∀ a b, compatible r a b = true →
        Disjoint (born a) (moveY ((r.val : ℤ) * delta) (keepFree b)))
    (trace : ℕ → Case)
    (htrace : ∀ j k (_hjk : j < k) (hsmall : k - j ≤ D),
      compatible ⟨k - j, Nat.lt_succ_of_le hsmall⟩ (trace j) (trace k) = true) :
    ∀ k, Disjoint (pastRows delta (fun j => born (trace j)) k)
      (moveY ((k : ℤ) * delta) (keepFree (trace k))) := by
  intro k
  apply Finset.disjoint_left.mpr
  intro x hx hnew
  obtain ⟨j, hj, hold⟩ := Finset.mem_biUnion.mp hx
  have hjk : j < k := Finset.mem_range.mp hj
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hold
  obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hnew
  obtain ⟨hxx, hzz, hyy⟩ := (shiftY_eq_iff _ _ _ _).mp (hpx.trans hqx.symm)
  have hcast : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by omega
  have hlocal : p = shiftY (((k - j : ℕ) : ℤ) * delta) q := by
    rw [← shiftY_zero p]
    apply (shiftY_eq_iff _ _ _ _).mpr
    refine ⟨hxx, hzz, ?_⟩
    rw [hcast]
    nlinarith [hyy]
  by_cases hsmall : k - j ≤ D
  · have hw := hwindow ⟨k - j, Nat.lt_succ_of_le hsmall⟩ (by change 0 < k - j; omega)
      (trace j) (trace k) (htrace j k hjk hsmall)
    exact Finset.disjoint_left.mp hw hp (Finset.mem_image.mpr ⟨q, hq, hlocal.symm⟩)
  · have hpband := hband (trace j) p (Finset.mem_union_left _ hp)
    have hqband := hband (trace k) q (Finset.mem_union_right _ hq)
    have hr : (D : ℤ) + 1 ≤ ((k - j : ℕ) : ℤ) := by omega
    have hmul := mul_le_mul_of_nonneg_right hr hdelta.le
    have hy := congrFun hlocal 1
    simp [shiftY] at hy
    linarith [hpband.2, hqband.1]

end Tile.ATAM.RowRecurrence

#print axioms Tile.ATAM.RowRecurrence.shiftY_zero
#print axioms Tile.ATAM.RowRecurrence.shiftY_eq_iff
#print axioms Tile.ATAM.RowRecurrence.periodic_disjoint_iff_residueSeparated
#print axioms Tile.ATAM.RowRecurrence.finite_window_excludes_history
