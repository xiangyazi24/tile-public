/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralDriver

@[expose] public section


/-! Route composition for the structural FAN station obligation.
Components carry only their local predecessors. Enlarging the occupied prefix
requires explicit disjointness, and splicing counts a shared sentinel once.
These lemmas are used by nativeStorePiece_route and the station route consumer. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FanStructuralRouteComposition
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FanStructuralCore

/-- Extra occupied cells preserve a local step when its next position stays vacant. -/
theorem localStep_enlarge (S : System 3 Label) (index : PortIndex 3 Label)
    (A B : Finset (Position 3)) (row : SingletonRow 3 Label)
    (h : LocalStepOK S index A row) (hsub : A ⊆ B) (hfresh : row.next.1 ∉ B) :
    LocalStepOK S index B row := by
  refine ⟨h.1,hfresh,h.2.2.1,?_⟩
  intro d hd
  rcases h.2.2.2 d hd with hb | he
  · exact Or.inl (hsub hb)
  · exact Or.inr he

/-- A disjoint earlier component may be added to every occupied prefix of a route. -/
theorem route_addOccupied (S : System 3 Label) (index : PortIndex 3 Label)
    (A extra : Finset (Position 3)) (moves : List (PhysicalMove 3 Label))
    (h : RouteOK S index A moves)
    (hdis : ∀ m ∈ moves, m.1 ∉ extra) : RouteOK S index (A ∪ extra) moves := by
  induction moves generalizing A with
  | nil => trivial
  | cons a moves ih =>
    cases moves with
    | nil => trivial
    | cons b rest =>
      rcases h with ⟨⟨d,hd⟩,ht⟩
      refine ⟨⟨d,localStep_enlarge S index A (A ∪ extra) _ hd Finset.subset_union_left ?_⟩,?_⟩
      · intro hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hd.2.1 hb
        · exact hdis b (by simp) hb
      · have hr := ih (insert a.1 A) ht (fun m hm => hdis m (List.mem_cons_of_mem a hm))
        simpa only [Finset.insert_union] using hr

/-- Occupied prefix after every move in a component has been placed. -/
def occupiedAfter (A : Finset (Position 3)) (moves : List (PhysicalMove 3 Label)) :
    Finset (Position 3) := moves.foldl (fun acc m => insert m.1 acc) A

/-- Two route components share one sentinel, which is consumed only by the second. -/
theorem route_splice (S : System 3 Label) (index : PortIndex 3 Label)
    (A : Finset (Position 3)) (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label) (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons b rest =>
      exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

#print axioms route_addOccupied
#print axioms route_splice
end Tile.Section4.U4.FanStructuralRouteComposition
