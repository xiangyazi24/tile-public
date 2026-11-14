/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Route.Selector
import Tile.ATAM.Paths.CutTurn
import Tile.Geometry.Planar.TwoEndedCutExamples

/-!
# Non-vacuity examples for MRW20 group W (X28-c, G1.17-TB)

* `example_selector` (X28-c): a three-word finite `PositionDomain` with a proper-prefix pair, a
  turn pair and two heights; its unique `succH`-greatest element is computed and the
  uniqueness theorem is used.
* `example_g1_17_turnBeats` (G1.17-TB): the corner `(1,0)` of the L-shaped cut `exL` of
  `TwoEndedCutExamples`, incoming from `(0,0)`, leaving to `(1,1)`, probing `(1,-1)`.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM.Paths ATAM.Paths.PriorityExample
  ATAM.Paths.PositionPriorityExample

namespace SelectorExample

/-- `(0,0), (1,0), (2,0), (2,1)`: straight, then north; height `1`. -/
def wC : List (Position 2) := [pos2 0 0, pos2 1 0, pos2 2 0, pos2 2 1]

/-- The three-word family `{wL, wS, wC}`: heights `1, 0, 1`; `wS` is a proper prefix of `wC`. -/
def fam : Set (List (Position 2)) := {wL, wS, wC}

theorem fam_domain : PositionDomain fam where
  two_le := by
    intro A hA
    simp only [fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> simp [wL, wS, wC]
  nodup := by
    intro A hA
    simp only [fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> simp [wL, wS, wC]
  chain := by
    intro A hA
    simp only [fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep]))
        (List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep])) (List.isChain_singleton _))
    · exact List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep]))
        (List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep])) (List.isChain_singleton _))
    · exact List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep]))
        (List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep]))
          (List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep])) (List.isChain_singleton _)))
  firstTwo := by
    intro A hA B hB
    simp only [fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> simp [wL, wS, wC]

theorem fam_finite : fam.Finite := by
  simp [fam]

theorem height_wL : height wL = 1 := by simp [height, wL, pos2]
theorem height_wS : height wS = 0 := by simp [height, wS, pos2]
theorem height_wC : height wC = 1 := by simp [height, wC, pos2]

/-- **Non-vacuity of X28-c.**  `fam` is a finite nonempty `PositionDomain`; `wC` is its
`succH`-greatest element (`wL` has equal height and loses to `wC` at the turn at index `2`,
`wS` is lower), and by the uniqueness theorem it is the only one. -/
theorem example_selector :
    PositionDomain fam ∧ fam.Finite ∧ fam.Nonempty ∧ IsSuccHGreatest fam wC ∧
      (∀ q, IsSuccHGreatest fam q → q = wC) ∧ succH wL wC ∧ succH wS wC := by
  have hWL : succH wL wC := by
    refine Or.inr ⟨by rw [height_wL, height_wC], Or.inl ?_⟩
    exact (positionPriority_iff .positive wL wC).mpr
      ⟨2, le_rfl, rfl, pos2 0 0, pos2 1 0, pos2 1 1, pos2 2 0, rfl, rfl, rfl, rfl,
        turn_left_straight⟩
  have hWS : succH wS wC := Or.inl (by rw [height_wS, height_wC]; norm_num)
  have hmem : wC ∈ fam := by simp [fam]
  have hgreat : IsSuccHGreatest fam wC := by
    refine ⟨hmem, fun b hb hne => ?_⟩
    simp only [fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl
    · exact hWL
    · exact hWS
    · exact absurd rfl hne
  have huniq := exists_unique_succH_greatest fam_domain fam_finite ⟨wC, hmem⟩
  exact ⟨fam_domain, fam_finite, ⟨wC, hmem⟩, hgreat,
    fun q hq => huniq.unique hq hgreat, hWL, hWS⟩

end SelectorExample

namespace CutTurnExample

open TwoEndedCutExamples

/-- **Non-vacuity of G1.17-TB.**  At the corner `(1,0)` of the L-shaped cut `exL`, incoming from
`(0,0)` and leaving to `(1,1)`: the south neighbour `(1,-1)` is off the cut, the right turn
beats the left turn (`TurnBeats .positive`), and the corollary yields that `(1,-1)` is strictly
right. -/
theorem example_g1_17_turnBeats :
    TurnBeats .positive (pos2 0 0) (pos2 1 0) (pos2 1 1) (pos2 1 (-1)) ∧
      exL.StrictRight (Point.ofPosition (pos2 1 (-1))) := by
  have h01 : UnitStep ((0 : ℤ), (0 : ℤ)) (1, 0) := by simp [UnitStep]
  have h11 : UnitStep ((1 : ℤ), (0 : ℤ)) (1, 1) := by simp [UnitStep]
  have h1m : UnitStep ((1 : ℤ), (0 : ℤ)) (1, -1) := by simp [UnitStep]
  have eE := heading_pos2 h01 east (by rw [stepVector_east]; norm_num)
  have eN := heading_pos2 h11 north (by rw [stepVector_north]; norm_num)
  have eR := heading_pos2 h1m south (by rw [stepVector_south]; norm_num)
  have turn : TurnBeats .positive (pos2 0 0) (pos2 1 0) (pos2 1 1) (pos2 1 (-1)) :=
    ⟨adj_pos2 h01, adj_pos2 h11, adj_pos2 h1m, by
      unfold outgoingTurnOrder; rw [eE, eN, eR]; decide⟩
  refine ⟨turn, ?_⟩
  exact ((g1_17_turnBeats exL (u := pos2 0 0) (x := pos2 1 0) (y := pos2 1 1)
    (z := pos2 1 (-1)) ⟨0, by decide, by decide⟩ ⟨1, by decide, by decide⟩ (adj_pos2 h1m)
    exL_off_corner).1).mpr turn

end CutTurnExample

end Route
end MRW20
end Tile
