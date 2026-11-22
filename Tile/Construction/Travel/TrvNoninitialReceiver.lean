/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Travel.J
import Tile.Construction.Travel.TrvComponentOrient

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvNoninitialReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Positive-index moves of an original TRAVEL keyed route project to the same
actual `bodyM` occurrence and its original role, preserving the rendered tile. -/
theorem trv_route_noninitial
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key)
    (m i : Nat) (hi : 0 < i) (move : PhysicalMove 3 String)
    (current : (Tile.Construction.Travel.J.trvRoute p k m)[i]? = some move) :
    ∃ (bodyMove : PhysicalMove 3 Tile.Construction.Family.SelectKeyedRoute.Port)
      (r : Tile.Construction.Family.SelectKeyedRoute.Role),
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i - 1]? = some bodyMove ∧
      bodyMove.2 = Tile.Construction.Family.SelectKeyedRoute.sourceFaces r ∧
      move = (bodyMove.1, Tile.Construction.Travel.TrvComponentOrient.roleTile p k r) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simp only [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL,
      List.map_cons, List.map_map,
    Function.comp_def, List.getElem?_cons_succ] at current
  rw [List.getElem?_map] at current
  obtain ⟨bodyMove, hbody, hmove⟩ := Option.map_eq_some_iff.mp current
  have hmem : bodyMove ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM m :=
      List.mem_of_getElem? hbody
  obtain ⟨r, hr⟩ := Tile.Construction.Travel.TrvComponentOrient.bodyM_role m bodyMove hmem
  refine ⟨bodyMove, r, ?_, hr, ?_⟩
  · simpa using hbody
  · rw [← hmove]
    simp only [Tile.Construction.Passes.Lift.Lift1J.relabelMove]
    rw [hr, Tile.Construction.Travel.TrvComponentOrient.roleTile_eq]

#check @trv_route_noninitial
#print axioms trv_route_noninitial

end Tile.Construction.Travel.TrvNoninitialReceiver
