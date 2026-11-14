/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Gadgets.Competition.CounterRoute

@[expose] public section


/-!
# A checked singleton route gives a certified replay route

`FiniteSingletonTrace.RouteOK` checks each directed receiver edge.  At
temperature one the edge also supplies the named positive bond needed by
`CertifiedRoute`; no assertion about a singleton global frontier is used here.
The first placement still needs a support certificate from the initial core.
-/

set_option autoImplicit false

namespace Tile.Gadgets.CertifiedRouteFromRouteOK

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Gadgets.Competition
open Tile.Gadgets.SelfSupportedStep

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A checked receiver edge has a positive bond in the reverse direction used
by `Competition.PositiveBond`: the second placement is the candidate and the
first is its already installed neighbour. -/
theorem localStep_positiveBond (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position d))
    (current next : PhysicalMove (d := d) (Label := Label))
    (out : Direction d)
    (hlocal : LocalStepOK S index occupied ⟨current, out, next⟩) :
    PositiveBond S (Move.toPlacement S current) (Move.toPlacement S next) := by
  rcases hlocal with ⟨hposition, _, hfibre, _⟩
  have hmem : next.2 ∈ indexedIncoming S index current.2 out := by
    rw [hfibre]
    simp
  rw [indexedIncoming_eq_incomingTiles S index hindex] at hmem
  have hbond := (mem_incomingTiles.mp hmem).2
  refine ⟨out.opposite, ?_, ?_⟩
  · change nbr next.1 out.opposite = current.1
    rw [← hposition]
    exact nbr_nbr_opposite current.1 out
  · simpa [bondStrength] using hbond

/-- Every consecutive pair in a checked route is positively bonded.  The
last singleton row of `RouteOK` imposes no outgoing edge. -/
theorem routeOK_positiveChain (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position d))
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (hroute : RouteOK S index occupied route) :
    List.IsChain (PositiveBond S) (route.map (Move.toPlacement S)) := by
  induction route generalizing occupied with
  | nil => simp
  | cons current rest ih =>
      cases rest with
      | nil => simp
      | cons next tail =>
          obtain ⟨⟨out, hlocal⟩, htail⟩ := hroute
          simp only [List.map_cons]
          apply List.isChain_cons_cons.mpr
          exact ⟨localStep_positiveBond S index hindex occupied current next out hlocal,
            ih (insert current.1 occupied) htail⟩

/-- Receiver membership supplies stock membership for every successor.  The
first tile is not a receiver in `RouteOK`, so its membership is the one
independent inventory premise. -/
theorem routeOK_tiles_mem (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position d))
    (first : PhysicalMove (d := d) (Label := Label))
    (rest : List (PhysicalMove (d := d) (Label := Label)))
    (hfirstMem : first.2 ∈ S.tileSet)
    (hroute : RouteOK S index occupied (first :: rest)) :
    ∀ move ∈ first :: rest, move.2 ∈ S.tileSet := by
  induction rest generalizing occupied first with
  | nil =>
      intro move hmove
      have heq : move = first := by simpa using hmove
      subst move
      exact hfirstMem
  | cons next tail ih =>
      obtain ⟨⟨out, hlocal⟩, htail⟩ := hroute
      have hfibre := hlocal.2.2.1
      have hnextMem : next.2 ∈ S.tileSet := by
        have hmem : next.2 ∈ indexedIncoming S index first.2 out := by
          rw [hfibre]
          simp
        rw [indexedIncoming_eq_incomingTiles S index hindex] at hmem
        exact (mem_incomingTiles.mp hmem).1
      intro move hmove
      rcases List.mem_cons.mp hmove with rfl | hrest
      · exact hfirstMem
      · exact ih (insert first.1 occupied) next hnextMem htail move hrest

#print axioms localStep_positiveBond
#print axioms routeOK_positiveChain
#print axioms routeOK_tiles_mem
end Tile.Gadgets.CertifiedRouteFromRouteOK
