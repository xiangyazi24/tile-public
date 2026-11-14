/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5TravelJ
import Tile.Section4.Round3.R5StarTrvComponentOrient

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTrvNoninitialReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-- Positive-index moves of an original TRAVEL keyed route project to the same
actual `bodyM` occurrence and its original role, preserving the rendered tile. -/
theorem trv_route_noninitial
    (p : Tile.Section4.U4.DelayStructuralControl.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key)
    (m i : Nat) (hi : 0 < i) (move : PhysicalMove 3 String)
    (current : (R5TravelJ.trvRoute p k m)[i]? = some move) :
    ∃ (bodyMove : PhysicalMove 3 Tile.Section4.U4.FamilySelectKeyedRouteStructural.Port)
      (r : Tile.Section4.U4.FamilySelectKeyedRouteStructural.Role),
      (R5OutBtermLiftJ.bodyM m)[i - 1]? = some bodyMove ∧
      bodyMove.2 = Tile.Section4.U4.FamilySelectKeyedRouteStructural.sourceFaces r ∧
      move = (bodyMove.1, R5StarTrvComponentOrient.roleTile p k r) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simp only [R5TravelJ.trvRoute, R5TravelJ.outRouteRL, List.map_cons, List.map_map,
    Function.comp_def, List.getElem?_cons_succ] at current
  rw [List.getElem?_map] at current
  obtain ⟨bodyMove, hbody, hmove⟩ := Option.map_eq_some_iff.mp current
  have hmem : bodyMove ∈ R5OutBtermLiftJ.bodyM m := List.mem_of_getElem? hbody
  obtain ⟨r, hr⟩ := R5StarTrvComponentOrient.bodyM_role m bodyMove hmem
  refine ⟨bodyMove, r, ?_, hr, ?_⟩
  · simpa using hbody
  · rw [← hmove]
    simp only [R5Lift1J.relabelMove]
    rw [hr, R5StarTrvComponentOrient.roleTile_eq]

#check @trv_route_noninitial
#print axioms trv_route_noninitial

end Tile.Section4.Round3.R5StarTrvNoninitialReceiver
