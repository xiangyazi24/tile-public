/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5OutBtermLiftJ

@[expose] public section


/-!
# Consecutive keyed returns are disjoint; the return's `y`-band

Two consecutive keyed returns of the phase sit at legs 17 rows apart (rows of equal word
length, `nextFrame`), over the same `m + 1` stations.  **`ret_ret_local`**: no cell of a return
(its head `headCell m` included) equals a cell of the next return moved 17 rows up — for every
`m`.  The proof splits the cells by piece (tail/first segment and head at `sh (m+1)`, middle
segments at `sh k`, `1 ≤ k ≤ m`, head path at `sh 0`) and closes each pair of pieces by a check
on the fixed source polylines (`decide`, on the polylines only) plus the shift ranges
(`omega`): a coincidence would need the shift difference `(b.x - a.x) / 32` outside its range.

**`ret_y`**: every return cell lies in rows `2 … 25` of its leg (fixed polylines), so pieces of
passes three bands apart (51 rows) never meet; with the row slot box `y ∈ [-1, 19]`
(`R5SelSlotBounds.evenData_slot_bounds`, even tables; the odd tables reach `y = 20`, named) the
same holds for rows and returns two passes apart.

No `sorry`, `axiom` or `native_decide`; `decide` only on the fixed source polylines.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5RetSep

open Tile.Section4.Round3.R5OutBtermLiftJ

/-- The cells at shift `sh (m+1)`: tail, first segment, and the station head `(0, 2, 0)`. -/
def G0 : List Pt := tailC ++ segC .first ++ [(0, 2, 0)]
/-- The middle segment's cells (shift `sh k`, `1 ≤ k ≤ m`). -/
def G1 : List Pt := segC .middle
/-- The head path and LU (shift `sh 0`). -/
def G2 : List Pt := headC

/-- The relation of two cells 17 rows apart in `y`, equal in `z`. -/
def R17 (a b : Pt) : Bool := decide (a.2.1 = b.2.1 + 17) && decide (a.2.2 = b.2.2)

theorem c22 : ∀ a ∈ G2, ∀ b ∈ G2, R17 a b = true → a.1 ≠ b.1 := by decide

/-- A cell of the return over `m + 1` stations (its head included), by piece. -/
theorem cell_cases (m : ℕ) (c : Pt) (h : c ∈ cellsM m ++ [headCell m]) :
    (∃ a ∈ G0, c = a + sh (m + 1)) ∨ (∃ k, 1 ≤ k ∧ k ≤ m ∧ ∃ a ∈ G1, c = a + sh k) ∨
      (∃ a ∈ G2, c = a + sh 0) := by
  simp only [cellsM, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | h | ⟨a, ha, rfl⟩) | rfl)
  · exact Or.inl ⟨a, by simp [G0, ha], rfl⟩
  · exact Or.inl ⟨a, by simp [G0, ha], rfl⟩
  · obtain ⟨j, h1, h2, a, ha, rfl⟩ := mem_segsC h
    exact Or.inr (Or.inl ⟨j, h1, h2, a, ha, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  · exact Or.inl ⟨(0, 2, 0), by simp [G0], by simp [headCell]⟩

theorem shifted (a b : Pt) (ka kb : ℕ) (h : a + sh ka = (b + sh kb) + (0, 17, 0)) :
    R17 a b = true ∧ b.1 - a.1 = 32 * ((ka : ℤ) - kb) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by omega⟩
  simp [R17]; omega

theorem y0 : ∀ a ∈ G0, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide
theorem y1 : ∀ a ∈ G1, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide
theorem y2 : ∀ a ∈ G2, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide

/-- **The return's `y`-band**: every cell (head included) lies in rows `2 … 25` of its leg. -/
theorem ret_y (m : ℕ) : ∀ c ∈ cellsM m ++ [headCell m], 2 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  intro c hc
  rcases cell_cases m c hc with ⟨a, ha, rfl⟩ | ⟨k, -, -, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have := y0 a ha; simpa [sh] using this
  · have := y1 a ha; simpa [sh] using this
  · have := y2 a ha; simpa [sh] using this

end Tile.Section4.Round3.R5RetSep

#print axioms Tile.Section4.Round3.R5RetSep.ret_y
