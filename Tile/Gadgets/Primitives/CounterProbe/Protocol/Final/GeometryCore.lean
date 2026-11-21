/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Grid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Final-protocol lattice walks

This file is the geometric firewall for the final counter protocol.  It owns
the three-dimensional coordinate notation, the six oriented unit directions,
and the elementary walk calculus used by the final return.  In particular it
does not import the legacy counter inventory, seed, pass atlas, or writer atlas.

The layer is purely geometric: a direction list records adjacent lattice
cells.  It assigns no tile type or glue to a cell and proves no attachment or
scheduling statement.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Final-owned coordinates and unit directions -/

/-- A three-dimensional lattice point written in final-protocol coordinates. -/
def finalPt (x y z : ℤ) : Tile.Geometry.Position 3 := ![x, y, z]

/-- Equality of final-protocol points is coordinatewise equality. -/
theorem finalPt_eq_iff {x y z x' y' z' : ℤ} :
    finalPt x y z = finalPt x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The positive writer-lane direction. -/
def finalEast : Tile.Geometry.Direction 3 := ⟨0, .positive⟩

/-- The negative writer-lane direction. -/
def finalWest : Tile.Geometry.Direction 3 := ⟨0, .negative⟩

/-- The direction toward smaller pass-plane coordinates. -/
def finalInward : Tile.Geometry.Direction 3 := ⟨1, .negative⟩

/-- The direction toward larger pass-plane coordinates. -/
def finalOutward : Tile.Geometry.Direction 3 := ⟨1, .positive⟩

/-- The positive micro-height direction. -/
def finalUp : Tile.Geometry.Direction 3 := ⟨2, .positive⟩

/-- The negative micro-height direction. -/
def finalDown : Tile.Geometry.Direction 3 := ⟨2, .negative⟩

/-- Translating a final point east increments only its writer-lane coordinate. -/
@[simp]
theorem final_translate_east (x y z : ℤ) :
    Tile.Geometry.Position.translate finalEast.step (finalPt x y z) =
      finalPt (x + 1) y z := by
  ext i
  fin_cases i <;>
    simp [finalEast, finalPt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]; omega

/-- Translating a final point west decrements only its writer-lane coordinate. -/
@[simp]
theorem final_translate_west (x y z : ℤ) :
    Tile.Geometry.Position.translate finalWest.step (finalPt x y z) =
      finalPt (x - 1) y z := by
  ext i
  fin_cases i <;>
    simp [finalWest, finalPt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]; omega

/-- Translating inward decrements only the pass-plane coordinate. -/
@[simp]
theorem final_translate_inward (x y z : ℤ) :
    Tile.Geometry.Position.translate finalInward.step (finalPt x y z) =
      finalPt x (y - 1) z := by
  ext i
  fin_cases i <;>
    simp [finalInward, finalPt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]; omega

/-- Translating outward increments only the pass-plane coordinate. -/
@[simp]
theorem final_translate_outward (x y z : ℤ) :
    Tile.Geometry.Position.translate finalOutward.step (finalPt x y z) =
      finalPt x (y + 1) z := by
  ext i
  fin_cases i <;>
    simp [finalOutward, finalPt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]; omega

/-- Translating upward increments only the micro-height coordinate. -/
@[simp]
theorem final_translate_up (x y z : ℤ) :
    Tile.Geometry.Position.translate finalUp.step (finalPt x y z) =
      finalPt x y (z + 1) := by
  ext i
  fin_cases i <;>
    simp [finalUp, finalPt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]; omega

/-- Translating downward decrements only the micro-height coordinate. -/
@[simp]
theorem final_translate_down (x y z : ℤ) :
    Tile.Geometry.Position.translate finalDown.step (finalPt x y z) =
      finalPt x y (z - 1) := by
  ext i
  fin_cases i <;>
    simp [finalDown, finalPt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]; omega

/-! ## 2. Direction programs and their lattice traces -/

/-- The cells visited by a direction program, including both the initial cell
and the cell reached after the last direction. -/
def finalWalkCells : Tile.Geometry.Position 3 →
    List (Tile.Geometry.Direction 3) → List (Tile.Geometry.Position 3)
  | p, [] => [p]
  | p, d :: ds => p :: finalWalkCells
      (Tile.Geometry.Position.translate d.step p) ds

/-- The terminal cell reached after executing a direction program. -/
def finalWalkEnd (p : Tile.Geometry.Position 3) :
    List (Tile.Geometry.Direction 3) → Tile.Geometry.Position 3
  | [] => p
  | d :: ds => finalWalkEnd (Tile.Geometry.Position.translate d.step p) ds

/-- Every final direction program is an exact chain in the cubic grid. -/
theorem finalWalkCells_isChain (p : Tile.Geometry.Position 3)
    (ds : List (Tile.Geometry.Direction 3)) :
    List.IsChain Tile.Geometry.Adjacent (finalWalkCells p ds) := by
  induction ds generalizing p with
  | nil => simp [finalWalkCells]
  | cons d ds ih =>
      rw [finalWalkCells]
      cases ds with
      | nil =>
          simp [finalWalkCells]
          exact ⟨d, rfl⟩
      | cons e es =>
          rw [finalWalkCells]
          apply List.IsChain.cons_cons
          · exact ⟨d, rfl⟩
          · exact ih _

/-- Endpoint evaluation commutes with concatenation of direction programs. -/
theorem finalWalkEnd_append (p : Tile.Geometry.Position 3)
    (as bs : List (Tile.Geometry.Direction 3)) :
    finalWalkEnd p (as ++ bs) = finalWalkEnd (finalWalkEnd p as) bs := by
  induction as generalizing p with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.cons_append, finalWalkEnd]
      exact ih _

/-- A concatenated direction program concatenates its two traces while
counting their common endpoint only once. -/
theorem finalWalkCells_append (p : Tile.Geometry.Position 3)
    (as bs : List (Tile.Geometry.Direction 3)) :
    finalWalkCells p (as ++ bs) =
      finalWalkCells p as ++ (finalWalkCells (finalWalkEnd p as) bs).tail := by
  induction as generalizing p with
  | nil =>
      simp [finalWalkCells, finalWalkEnd]
      cases bs <;> rfl
  | cons d ds ih =>
      simp only [List.cons_append, finalWalkCells, finalWalkEnd]
      rw [ih]

/-- Removing the initial cell after appending a trace acts on the first,
always-nonempty walk segment. -/
theorem finalWalkCells_append_tail (p : Tile.Geometry.Position 3)
    (ds : List (Tile.Geometry.Direction 3))
    (xs : List (Tile.Geometry.Position 3)) :
    (finalWalkCells p ds ++ xs).tail =
      (finalWalkCells p ds).tail ++ xs := by
  cases ds <;> rfl

/-- Extending a direction word preserves every cell of its prefix trace. -/
theorem finalWalkCells_mem_append_left
    {p q : Tile.Geometry.Position 3}
    {as : List (Tile.Geometry.Direction 3)}
    (bs : List (Tile.Geometry.Direction 3))
    (h : q ∈ finalWalkCells p as) :
    q ∈ finalWalkCells p (as ++ bs) := by
  rw [finalWalkCells_append]
  exact List.mem_append_left _ h

/-- The last trace cell is the recursively computed endpoint. -/
theorem finalWalkCells_getLast (p : Tile.Geometry.Position 3)
    (ds : List (Tile.Geometry.Direction 3)) :
    (finalWalkCells p ds).getLast? = some (finalWalkEnd p ds) := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
      rw [finalWalkCells, finalWalkEnd]
      cases ds with
      | nil => rfl
      | cons e es => exact ih _

/-- A direction word with `n` edges visits exactly `n+1` cells. -/
theorem finalWalkCells_length (p : Tile.Geometry.Position 3)
    (ds : List (Tile.Geometry.Direction 3)) :
    (finalWalkCells p ds).length = ds.length + 1 := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
      simp only [finalWalkCells, List.length_cons]
      rw [ih]

/-- The initial trace cell is the program's starting point. -/
theorem finalWalkCells_head (p : Tile.Geometry.Position 3)
    (ds : List (Tile.Geometry.Direction 3)) :
    (finalWalkCells p ds).head? = some p := by
  cases ds <;> rfl

/-- The starting point belongs to every direction-program trace. -/
theorem finalWalkCells_start_mem (p : Tile.Geometry.Position 3)
    (ds : List (Tile.Geometry.Direction 3)) : p ∈ finalWalkCells p ds := by
  cases ds <;> simp [finalWalkCells]

/-- For a nonempty program, the first translated point belongs to its trace. -/
theorem finalWalkCells_first_step_mem (p : Tile.Geometry.Position 3)
    (d : Tile.Geometry.Direction 3) (ds : List (Tile.Geometry.Direction 3)) :
    Tile.Geometry.Position.translate d.step p ∈
      finalWalkCells p (d :: ds) := by
  rw [finalWalkCells]
  exact List.mem_cons_of_mem _ (finalWalkCells_start_mem _ _)

/-- Cubic adjacency is the disjunction of the six signed coordinate steps.
This coordinate form lets later clearance arguments use linear arithmetic
without repeatedly eliminating the direction witness. -/
theorem finalAdjacent_coordinate_cases
    {p q : Tile.Geometry.Position 3} (h : Tile.Geometry.Adjacent p q) :
    (q 0 = p 0 + 1 ∧ q 1 = p 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 - 1 ∧ q 1 = p 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 ∧ q 1 = p 1 + 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 ∧ q 1 = p 1 - 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 = p 2 + 1) ∨
    (q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 = p 2 - 1) := by
  rcases h with ⟨⟨axis, sign⟩, rfl⟩
  fin_cases axis <;> cases sign <;>
    simp [Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient] <;> omega

/-- If a direction-program trace has no repeated cells, its starting point
does not occur again in the tail. -/
theorem finalWalkCells_start_not_mem_tail_of_nodup
    (p : Tile.Geometry.Position 3) (ds : List (Tile.Geometry.Direction 3))
    (h : (finalWalkCells p ds).Nodup) : p ∉ (finalWalkCells p ds).tail := by
  cases ds with
  | nil => simp [finalWalkCells]
  | cons d ds =>
      rw [finalWalkCells] at h ⊢
      exact (List.nodup_cons.mp h).1

/-! ## 3. Straight-segment arithmetic -/

/-- A cell on a westward segment has a bounded distance from its head. -/
theorem finalWestWalk_mem {x y z : ℤ} {n : ℕ}
    {q : Tile.Geometry.Position 3}
    (h : q ∈ finalWalkCells (finalPt x y z) (List.replicate n finalWest)) :
    ∃ k : ℕ, k ≤ n ∧ q = finalPt (x - k) y z := by
  induction n generalizing x with
  | zero =>
      simp [finalWalkCells] at h
      exact ⟨0, by omega, by simpa using h⟩
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells] at h
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by omega, by simp⟩
      · rw [final_translate_west] at h
        obtain ⟨k, hk, rfl⟩ := ih h
        refine ⟨k + 1, by omega, ?_⟩
        ext i
        fin_cases i <;> simp [finalPt]
        all_goals omega

/-- A cell on an eastward segment has a bounded distance from its head. -/
theorem finalEastWalk_mem {x y z : ℤ} {n : ℕ}
    {q : Tile.Geometry.Position 3}
    (h : q ∈ finalWalkCells (finalPt x y z) (List.replicate n finalEast)) :
    ∃ k : ℕ, k ≤ n ∧ q = finalPt (x + k) y z := by
  induction n generalizing x with
  | zero =>
      simp [finalWalkCells] at h
      exact ⟨0, by omega, by simpa using h⟩
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells] at h
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by omega, by simp⟩
      · rw [final_translate_east] at h
        obtain ⟨k, hk, rfl⟩ := ih h
        refine ⟨k + 1, by omega, ?_⟩
        ext i
        fin_cases i <;> simp [finalPt]
        all_goals omega

/-- A cell on an inward segment has a bounded distance from its head. -/
theorem finalInwardWalk_mem {x y z : ℤ} {n : ℕ}
    {q : Tile.Geometry.Position 3}
    (h : q ∈ finalWalkCells (finalPt x y z) (List.replicate n finalInward)) :
    ∃ k : ℕ, k ≤ n ∧ q = finalPt x (y - k) z := by
  induction n generalizing y with
  | zero =>
      simp [finalWalkCells] at h
      exact ⟨0, by omega, by simpa using h⟩
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells] at h
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by omega, by simp⟩
      · rw [final_translate_inward] at h
        obtain ⟨k, hk, rfl⟩ := ih h
        refine ⟨k + 1, by omega, ?_⟩
        ext i
        fin_cases i <;> simp [finalPt]
        all_goals omega

/-- A cell on an outward segment has a bounded distance from its head. -/
theorem finalOutwardWalk_mem {x y z : ℤ} {n : ℕ}
    {q : Tile.Geometry.Position 3}
    (h : q ∈ finalWalkCells (finalPt x y z) (List.replicate n finalOutward)) :
    ∃ k : ℕ, k ≤ n ∧ q = finalPt x (y + k) z := by
  induction n generalizing y with
  | zero =>
      simp [finalWalkCells] at h
      exact ⟨0, by omega, by simpa using h⟩
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells] at h
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by omega, by simp⟩
      · rw [final_translate_outward] at h
        obtain ⟨k, hk, rfl⟩ := ih h
        refine ⟨k + 1, by omega, ?_⟩
        ext i
        fin_cases i <;> simp [finalPt]
        all_goals omega

/-- Every bounded inward offset occurs on the corresponding straight trace. -/
theorem finalInwardWalk_cell_mem (x y z : ℤ) {n k : ℕ} (hk : k ≤ n) :
    finalPt x (y - k) z ∈
      finalWalkCells (finalPt x y z) (List.replicate n finalInward) := by
  induction k generalizing y n with
  | zero =>
      cases n with
      | zero => simp [finalWalkCells]
      | succ n =>
          rw [List.replicate_succ, finalWalkCells]
          simp
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [List.replicate_succ, finalWalkCells, final_translate_inward]
          simp only [List.mem_cons]
          right
          have hk' : k ≤ n := by omega
          convert ih (y := y - 1) hk' using 1
          ext i
          fin_cases i <;> simp [finalPt]
          all_goals omega

/-- Every bounded westward offset occurs on the corresponding straight trace. -/
theorem finalWestWalk_cell_mem (x y z : ℤ) {n k : ℕ} (hk : k ≤ n) :
    finalPt (x - k) y z ∈
      finalWalkCells (finalPt x y z) (List.replicate n finalWest) := by
  induction k generalizing x n with
  | zero =>
      cases n with
      | zero => simp [finalWalkCells]
      | succ n =>
          rw [List.replicate_succ, finalWalkCells]
          simp
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [List.replicate_succ, finalWalkCells, final_translate_west]
          simp only [List.mem_cons]
          right
          have hk' : k ≤ n := by omega
          convert ih (x := x - 1) hk' using 1
          ext i
          fin_cases i <;> simp [finalPt]
          all_goals omega

/-- A westward segment never revisits a cell. -/
theorem finalWestWalk_nodup (x y z : ℤ) (n : ℕ) :
    (finalWalkCells (finalPt x y z) (List.replicate n finalWest)).Nodup := by
  induction n generalizing x with
  | zero => simp [finalWalkCells]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells, final_translate_west]
      simp only [List.nodup_cons]
      refine ⟨?_, ih (x - 1)⟩
      intro h
      obtain ⟨k, -, heq⟩ := finalWestWalk_mem h
      have hx := congrFun heq 0
      simp [finalPt] at hx
      omega

/-- An eastward segment never revisits a cell. -/
theorem finalEastWalk_nodup (x y z : ℤ) (n : ℕ) :
    (finalWalkCells (finalPt x y z) (List.replicate n finalEast)).Nodup := by
  induction n generalizing x with
  | zero => simp [finalWalkCells]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells, final_translate_east]
      simp only [List.nodup_cons]
      refine ⟨?_, ih (x + 1)⟩
      intro h
      obtain ⟨k, -, heq⟩ := finalEastWalk_mem h
      have hx := congrFun heq 0
      simp [finalPt] at hx
      omega

/-- An inward segment never revisits a cell. -/
theorem finalInwardWalk_nodup (x y z : ℤ) (n : ℕ) :
    (finalWalkCells (finalPt x y z) (List.replicate n finalInward)).Nodup := by
  induction n generalizing y with
  | zero => simp [finalWalkCells]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells, final_translate_inward]
      simp only [List.nodup_cons]
      refine ⟨?_, ih (y - 1)⟩
      intro h
      obtain ⟨k, -, heq⟩ := finalInwardWalk_mem h
      have hy := congrFun heq 1
      simp [finalPt] at hy
      omega

/-- An outward segment never revisits a cell. -/
theorem finalOutwardWalk_nodup (x y z : ℤ) (n : ℕ) :
    (finalWalkCells (finalPt x y z) (List.replicate n finalOutward)).Nodup := by
  induction n generalizing y with
  | zero => simp [finalWalkCells]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkCells, final_translate_outward]
      simp only [List.nodup_cons]
      refine ⟨?_, ih (y + 1)⟩
      intro h
      obtain ⟨k, -, heq⟩ := finalOutwardWalk_mem h
      have hy := congrFun heq 1
      simp [finalPt] at hy
      omega

/-- Endpoint formula for a westward straight segment. -/
theorem finalWalkEnd_replicate_west (x y z : ℤ) (n : ℕ) :
    finalWalkEnd (finalPt x y z) (List.replicate n finalWest) =
      finalPt (x - n) y z := by
  induction n generalizing x with
  | zero => simp [finalWalkEnd]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkEnd, final_translate_west, ih]
      ext i
      fin_cases i <;> simp [finalPt]
      all_goals omega

/-- Endpoint formula for an eastward straight segment. -/
theorem finalWalkEnd_replicate_east (x y z : ℤ) (n : ℕ) :
    finalWalkEnd (finalPt x y z) (List.replicate n finalEast) =
      finalPt (x + n) y z := by
  induction n generalizing x with
  | zero => simp [finalWalkEnd]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkEnd, final_translate_east, ih]
      ext i
      fin_cases i <;> simp [finalPt]
      all_goals omega

/-- Endpoint formula for an inward straight segment. -/
theorem finalWalkEnd_replicate_inward (x y z : ℤ) (n : ℕ) :
    finalWalkEnd (finalPt x y z) (List.replicate n finalInward) =
      finalPt x (y - n) z := by
  induction n generalizing y with
  | zero => simp [finalWalkEnd]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkEnd, final_translate_inward, ih]
      ext i
      fin_cases i <;> simp [finalPt]
      all_goals omega

/-- Endpoint formula for an outward straight segment. -/
theorem finalWalkEnd_replicate_outward (x y z : ℤ) (n : ℕ) :
    finalWalkEnd (finalPt x y z) (List.replicate n finalOutward) =
      finalPt x (y + n) z := by
  induction n generalizing y with
  | zero => simp [finalWalkEnd]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkEnd, final_translate_outward, ih]
      ext i
      fin_cases i <;> simp [finalPt]
      all_goals omega

/-- Endpoint formula for a downward straight segment. -/
theorem finalWalkEnd_replicate_down (x y z : ℤ) (n : ℕ) :
    finalWalkEnd (finalPt x y z) (List.replicate n finalDown) =
      finalPt x y (z - n) := by
  induction n generalizing z with
  | zero => simp [finalWalkEnd]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkEnd, final_translate_down, ih]
      ext i
      fin_cases i <;> simp [finalPt]
      all_goals omega

/-- Endpoint formula for an upward straight segment. -/
theorem finalWalkEnd_replicate_up (x y z : ℤ) (n : ℕ) :
    finalWalkEnd (finalPt x y z) (List.replicate n finalUp) =
      finalPt x y (z + n) := by
  induction n generalizing z with
  | zero => simp [finalWalkEnd]
  | succ n ih =>
      rw [List.replicate_succ, finalWalkEnd, final_translate_up, ih]
      ext i
      fin_cases i <;> simp [finalPt]
      all_goals omega

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
