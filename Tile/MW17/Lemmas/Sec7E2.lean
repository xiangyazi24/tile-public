/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7E1
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part E2: the occupied blocks of a terminal state
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem adjacent_col {b c : Pos} (h : Adjacent b c) : c 0 ≤ b 0 + 1 := by
  obtain ⟨e, rfl⟩ := h
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · rw [tr_east_0]
  · rw [tr_west_0]; omega
  · rw [tr_north_0]; omega
  · rw [tr_south_0]; omega

theorem exists_col_of_connected {τ : Type*} {a : Configuration Pos τ}
    (h : ConnectedWithin Adjacent a.support) {x y : Pos} (hx : x ∈ a.support)
    (hy : y ∈ a.support) {j : ℤ} (h1 : x 0 ≤ j) (h2 : j ≤ y 0) :
    ∃ z ∈ a.support, z 0 = j := by
  have hp := h hx hy
  induction hp with
  | refl => exact ⟨x, hx, by omega⟩
  | @tail b c _ hbc ih =>
    by_cases hj : j ≤ b 0
    · exact ih hbc.1 hj
    · have := adjacent_col hbc.2.2
      exact ⟨c, hbc.2.1, by omega⟩

theorem blockIndex_eq_of {m : ℕ+} {B : ℕ} (hm : (m : ℕ) = 2 * B) (c q : Pos)
    (h0 : q 0 * (2 * B) ≤ c 0 ∧ c 0 < (q 0 + 1) * (2 * B))
    (h1 : q 1 * (2 * B) ≤ c 1 ∧ c 1 < (q 1 + 1) * (2 * B)) (hB : 1 ≤ B) :
    blockIndex m c = q := by
  have hsc : scaleInt m = 2 * (B : ℤ) := by unfold scaleInt; rw [hm]; push_cast; ring
  have hpos : (0 : ℤ) < 2 * B := by omega
  funext i
  fin_cases i
  · show Int.ediv (c 0) (scaleInt m) = q 0
    rw [hsc]
    exact (ediv_eq_iff_bounds hpos).mpr h0
  · show Int.ediv (c 1) (scaleInt m) = q 1
    rw [hsc]
    exact (ediv_eq_iff_bounds hpos).mpr h1

theorem bounds_of_blockIndex {m : ℕ+} {B : ℕ} (hm : (m : ℕ) = 2 * B) (c q : Pos)
    (h : blockIndex m c = q) (hB : 1 ≤ B) :
    (q 0 * (2 * B) ≤ c 0 ∧ c 0 < (q 0 + 1) * (2 * B)) ∧
    (q 1 * (2 * B) ≤ c 1 ∧ c 1 < (q 1 + 1) * (2 * B)) := by
  have hsc : scaleInt m = 2 * (B : ℤ) := by unfold scaleInt; rw [hm]; push_cast; ring
  have hpos : (0 : ℤ) < 2 * B := by omega
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  change Int.ediv (c 0) (scaleInt m) = q 0 at e0
  change Int.ediv (c 1) (scaleInt m) = q 1 at e1
  rw [hsc] at e0 e1
  exact ⟨(ediv_eq_iff_bounds hpos).mp e0, (ediv_eq_iff_bounds hpos).mp e1⟩

theorem lt_of_bounds {a b c : ℤ} (hc : 0 < c) (h : a * c < b * c) : a < b :=
  lt_of_mul_lt_mul_right h hc.le

section Blocks

variable {S : System 2 Label} {H : TTy Label} {t B N : ℕ} {w : Pos}
  (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)

theorem occupied_iff_shape (hB : 1 ≤ B) (ht : 2 ≤ t) (hN : N + 1 = t / 2)
    (hw : (t % 2 = 0 ∧ w 0 = B) ∨ (t % 2 = 1 ∧ w 0 = 0)) (hw1 : w 1 = 0)
    (hg : AccGeo S H (t * B) B (((B * (t - 1) : ℕ) : ℤ) + 1))
    (hseed : S.seed.support ⊆ rectangle B B)
    {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hterm : (sys7 S H w hT hin).Terminal α) (m : ℕ+) (hm : (m : ℕ) = 2 * B) (q : Pos) :
    OccupiedBlock m α.1 q ↔ q ∈ FlippedL.shape N := by
  obtain ⟨pH, hpH⟩ := exists_H' hg hT hin hα hterm
  have hrect := H'_rect hg hT hin hα hpH
  have hlo := H'_lo hg hT hin hα hpH
  simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hrect hlo
  obtain ⟨hX1, hX2, hold, hseedcols⟩ := arith_cols hB ht hN hw hlo hrect.2.1
  have hpos : (0 : ℤ) < 2 * B := by omega
  have hpH1 : 0 ≤ pH 1 ∧ pH 1 < B := by omega
  rw [occupiedBlock_iff_exists_physical]
  simp only [FlippedL.shape, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, hc, hcs⟩
    rw [mem_cells_iff] at hc
    obtain ⟨⟨hb0, hb0'⟩, hb1, hb1'⟩ := bounds_of_blockIndex hm c q hc hB
    obtain ⟨τ, hτ⟩ : ∃ τ, α.1 c = some τ := by
      cases h : α.1 c with
      | none => exact absurd h hcs
      | some τ => exact ⟨τ, rfl⟩
    rcases invTile_of_mem α.2.1 hτ with ⟨σ, rfl⟩ | rfl | rfl
    · have hr := old_rect hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hτ) :
        oldPart H w α.1 (c - w) = some σ)
      simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hr
      obtain ⟨hc0, hc0'⟩ := hold (c 0) (by omega) hr.2.1
      have hq1 : q 1 = 0 := by
        have a1 : q 1 < 1 := lt_of_bounds hpos (by linarith [hr.2.2.1, hr.2.2.2])
        have a2 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hr.2.2.1, hr.2.2.2])
        omega
      have a1 : q 0 < (N : ℤ) + 1 + 1 := lt_of_bounds hpos (lt_of_le_of_lt hb0 hc0')
      have a2 : 0 < q 0 + 1 := lt_of_bounds hpos (by linarith)
      left
      exact ⟨hq1, by omega, by omega⟩
    · have hcol := ray_col hg hT hin hα hpH hw1 (Or.inl hτ)
      right
      have a1 : q 0 < (N : ℤ) + 1 + 1 := lt_of_bounds hpos (by rw [← hcol.1] at hX2; omega)
      have a2 : (N : ℤ) + 1 < q 0 + 1 := lt_of_bounds hpos (by rw [hcol.1] at hb0'; omega)
      have a3 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hcol.2])
      exact ⟨by omega, by omega⟩
    · have hcol := ray_col hg hT hin hα hpH hw1 (Or.inr hτ)
      right
      have a1 : q 0 < (N : ℤ) + 1 + 1 := lt_of_bounds hpos (by rw [← hcol.1] at hX2; omega)
      have a2 : (N : ℤ) + 1 < q 0 + 1 := lt_of_bounds hpos (by rw [hcol.1] at hb0'; omega)
      have a3 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hcol.2])
      exact ⟨by omega, by omega⟩
  · intro hq
    have hray : ∀ y : ℤ, pH 1 ≤ y → ∃ c : Pos, c ∈ α.1.support ∧ c 0 = pH 0 + 1 ∧ c 1 = y := by
      intro y hy
      refine ⟨![pH 0 + 1, y], ?_, by simp, by simp⟩
      have := ray_all hg hT hin hα hterm hpH (y - pH 1).toNat ![pH 0 + 1, y] (by simp)
        (by simp; omega)
      rw [Configuration.mem_support]
      rcases this with h | h <;> rw [h] <;> simp
    by_cases hq0 : q 0 = (N : ℤ) + 1
    · have hq1 : 0 ≤ q 1 := by rcases hq with h | h <;> omega
      by_cases hq1' : q 1 = 0
      · obtain ⟨c, hcs, hc0, hc1⟩ := hray (pH 1) le_rfl
        refine ⟨c, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm c q ?_ ?_ hB), hcs⟩
        · rw [hq0, hc0]; exact ⟨hX1, hX2⟩
        · rw [hq1', hc1]; constructor <;> linarith
      · have hq2 : 1 ≤ q 1 := by omega
        obtain ⟨c, hcs, hc0, hc1⟩ := hray (q 1 * (2 * B))
          (by have := le_mul_of_one_le_left hpos.le hq2; linarith)
        refine ⟨c, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm c q ?_ ?_ hB), hcs⟩
        · rw [hq0, hc0]; exact ⟨hX1, hX2⟩
        · rw [hc1]; constructor
          · exact le_rfl
          · linarith
    · have hq' : q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) := by
        rcases hq with ⟨a, b, c⟩ | ⟨a, b⟩
        · exact ⟨a, b, by omega⟩
        · exact absurd a hq0
      obtain ⟨hq1, hq00, hq0N⟩ := hq'
      obtain ⟨s, hs⟩ := S.seed_isAssembly.1
      have hsr := hseed hs
      simp only [rectangle, Set.mem_setOf_eq] at hsr
      have hseedsub : Configuration.IsSubconfiguration (sys7 S H w hT hin).seedState.1 α.1 :=
        System.Produces.isSubconfiguration _ hα
      have hcellS : α.1 (w + s) ≠ none := by
        have hs' : S.seed s ≠ none := hs
        cases h : S.seed s with
        | none => exact absurd h hs'
        | some σ =>
          have : (sys7 S H w hT hin).seedState.1 (w + s) = some (retagTile H σ) := by
            show ((retagAssembly H S.seed).translate w) (w + s) = _
            rw [translate_apply_add, retagAssembly_apply, h]; rfl
          rw [hseedsub _ _ this]; simp
      by_cases hq00' : q 0 = 0
      · obtain ⟨hs0, hs0'⟩ := hseedcols (s 0) hsr.1 hsr.2.1
        refine ⟨w + s, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm _ q ?_ ?_ hB), hcellS⟩
        · rw [hq00']; simp only [Pi.add_apply]; constructor <;> linarith
        · rw [hq1]; simp only [Pi.add_apply]; constructor <;> linarith
      · have hj : 1 ≤ q 0 := by omega
        have hqN : q 0 * (2 * B) ≤ (N : ℤ) * (2 * B) := mul_le_mul_of_nonneg_right hq0N hpos.le
        have hx0 := hseedcols (s 0) hsr.1 hsr.2.1
        obtain ⟨z, hzs, hz0⟩ := exists_col_of_connected α.2.2.1.2 (x := w + s) (y := pH)
          hcellS (by rw [Configuration.mem_support, hpH]; simp) (j := q 0 * (2 * B))
          (by simp only [Pi.add_apply]
              have := le_mul_of_one_le_left hpos.le hj
              linarith)
          (by linarith)
        obtain ⟨τ, hτ⟩ : ∃ τ, α.1 z = some τ := by
          cases h : α.1 z with
          | none => exact absurd h hzs
          | some τ => exact ⟨τ, rfl⟩
        have hzold : ∃ σ, τ = retagTile H σ := by
          rcases invTile_of_mem α.2.1 hτ with h | rfl | rfl
          · exact h
          · exfalso
            have := (ray_col hg hT hin hα hpH hw1 (Or.inl hτ)).1
            linarith
          · exfalso
            have := (ray_col hg hT hin hα hpH hw1 (Or.inr hτ)).1
            linarith
        obtain ⟨σ, rfl⟩ := hzold
        have hr := old_rect hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hτ) :
          oldPart H w α.1 (z - w) = some σ)
        simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hr
        refine ⟨z, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm z q ?_ ?_ hB), hzs⟩
        · rw [hz0]; constructor
          · exact le_rfl
          · linarith
        · rw [hq1]; constructor <;> linarith

end Blocks

end Sec7

end MW17
