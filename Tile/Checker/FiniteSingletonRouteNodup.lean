/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRoute

@[expose] public section


/-! A checked route already contains its position-distinctness proof.
LocalStepOK excludes every earlier occupied point, and its signed unit edge
excludes the immediate predecessor. This extracts those structural facts. -/
set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry
variable {d : Nat} {Label : Type*} [DecidableEq Label]

/-- Every cell after the first avoids the initial occupied region. The first
cell is deliberately excluded because RouteOK specifies only outgoing edges. -/
theorem routeOK_tail_avoids (S : System d Label) (index : PortIndex d Label)
    (moves : List (PhysicalMove d Label)) (occupied : Finset (Position d))
    (h : RouteOK S index occupied moves) :
    ∀ m ∈ moves.tail, m.1 ∉ occupied := by
  induction moves generalizing occupied with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail =>
      obtain ⟨⟨e,hl⟩,hr⟩ := h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hl.2.1
      · exact fun ho => ih (insert first.1 occupied) hr m hm (Finset.mem_insert_of_mem ho)

/-- RouteOK implies that no two listed positions coincide. This theorem uses
only local freshness and signed unit adjacency; stock and strength play no role. -/
theorem routeOK_positions_nodup (S : System d Label) (index : PortIndex d Label)
    (moves : List (PhysicalMove d Label)) (occupied : Finset (Position d))
    (h : RouteOK S index occupied moves) : (moves.map Prod.fst).Nodup := by
  induction moves generalizing occupied with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail =>
      obtain ⟨⟨e,hl⟩,hr⟩ := h
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (insert first.1 occupied) hr⟩
      intro hm
      obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have hh : e.step + first.1 = first.1 := hl.1.trans he
        exact e.step_ne_zero (add_right_cancel (show e.step + first.1 = 0 + first.1 by
          simpa using hh))
      · have hf := routeOK_tail_avoids S index (next :: tail)
          (insert first.1 occupied) hr m hm
        exact hf (by rw [he]; exact Finset.mem_insert_self _ _)

#print axioms routeOK_tail_avoids
#print axioms routeOK_positions_nodup
end Tile.Checker.FiniteSingletonTrace
