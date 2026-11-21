/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRoute
public import Tile.ATAM.LocalFrontierAdvance
public import Tile.Construction.Probe.WindowRunCompose

@[expose] public section


/-!
# Native regional route handoff

The route certificate and its occupied/vacant cut are unchanged. Only the
initial singleton frontier is scoped to a window. Unrelated enabled moves
outside the window are permitted throughout the canonical run.

The checked sentinel is enabled but never placed. It may be inside the window
for composition with a later route, or outside it for a quiet endpoint.
For an empty route, entry enablement is needed separately: a scoped frontier
cannot assert that a sentinel outside its window is enabled.

This constructs the canonical WindowRun only. Arbitrary outside interleavings
need a separate boundary rely condition and are not claimed by this theorem.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry
open Tile.Construction.Probe.CrossBlock

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Execute a checked route with uniqueness only inside W. The exact schedule,
membership of every placement in W, enabled sentinel and endpoint local
frontier are all derived. No global frontier is assumed or constructed. -/
theorem route_regional_handoff
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1)
    (W : Set (Position d))
    (exit : PhysicalMove (d := d) (Label := Label))
    (route : List (PhysicalMove (d := d) (Label := Label))) :
    ∀ (start : S.State) (occupied : Finset (Position d)),
      (∀ move ∈ route, move.1 ∈ W) →
      ((route ++ [exit]).map Prod.fst).Nodup →
      RouteCut S start occupied (route ++ [exit]) →
      (∀ p ∈ W, ∀ t, S.CanAttach start p t ↔
        (p = (route.headD exit).1 ∧ t = (route.headD exit).2)) →
      S.CanAttach start (route.headD exit).1 (route.headD exit).2 →
      RouteOK S index occupied (route ++ [exit]) →
      ∃ run : WindowRun S W route.length,
        run.state 0 = start ∧
        List.ofFn (fun i : Fin route.length =>
          ({ position := run.pos i, tile := run.tile i } : S.Placement)) =
            route.map (Move.toPlacement S) ∧
        (∀ i, run.pos i ∈ W) ∧
        S.CanAttach (run.state (Fin.last route.length)) exit.1 exit.2 ∧
        (∀ p ∈ W, ∀ t, S.CanAttach (run.state (Fin.last route.length)) p t ↔
          (p = exit.1 ∧ t = exit.2)) := by
  classical
  induction route with
  | nil =>
      intro start occupied hinside hnodup hcut hfront hen hroute
      refine ⟨WindowRun.nil start, rfl, rfl, ?_, hen, hfront⟩
      intro i
      exact i.elim0
  | cons current rest ih =>
      intro start occupied hinside hnodup hcut hfront hen hroute
      have hcurrent : current.1 ∈ W := hinside current (by simp)
      have hinsideRest : ∀ move ∈ rest, move.1 ∈ W := by
        intro move hm
        exact hinside move (List.mem_cons_of_mem _ hm)
      have hunique : ∀ p ∈ W, ∀ t,
          S.CanAttach start p t ↔ (p = current.1 ∧ t = current.2) := hfront
      have enabled : S.CanAttach start current.1 current.2 := hen
      have hn : current.1 ∉ (rest ++ [exit]).map Prod.fst ∧
          ((rest ++ [exit]).map Prod.fst).Nodup := List.nodup_cons.mp hnodup
      have hcutNext := hcut.after_attach hn.1 enabled
      obtain ⟨next, remaining, hrest⟩ : ∃ next remaining,
          rest ++ [exit] = next :: remaining := by
        cases rest with
        | nil => exact ⟨exit, [], rfl⟩
        | cons next remaining => exact ⟨next, remaining ++ [exit], rfl⟩
      have hhead : rest.headD exit = next := by
        cases rest with
        | nil => exact (List.cons.inj hrest).1
        | cons move tail => exact (List.cons.inj hrest).1
      have hparts : (∃ out, LocalStepOK S index occupied ⟨current, out, next⟩) ∧
          RouteOK S index (insert current.1 occupied) (rest ++ [exit]) := by
        simpa only [List.cons_append, hrest, RouteOK] using hroute
      obtain ⟨out, hlocal⟩ := hparts.1
      have hdelta := localNewMovesSingleton_of_localStep S index hindex
        start occupied ⟨current, out, next⟩ hlocal hcut.1
        (hcut.2 next (by simp only [List.cons_append, hrest]; simp))
      have hdelta' := hdelta.newMoves_eq_singleton
      have hfrontNext := LocalFrontier.advance_inside_singleton S hτ W current next
        hunique enabled hdelta'
      have henNext := LocalFrontier.enabled_of_newMoves_singleton S hτ current next
        enabled hdelta'
      obtain ⟨tail, htailStart, htailPlaces, htailInside, hterminal, hfinal⟩ :=
        ih (S.attachState start current.1 current.2 enabled) (insert current.1 occupied)
          hinsideRest hn.2 hcutNext
          (by simpa only [hhead] using hfrontNext)
          (by simpa only [hhead] using henNext) hparts.2
      let run := WindowRun.prepend tail start current.1 current.2
        enabled hunique htailStart.symm
      refine ⟨run, rfl, ?_, ?_, ?_, ?_⟩
      · rw [List.ofFn_succ]
        simpa [run, WindowRun.prepend, Move.toPlacement] using
          congrArg (List.cons (Move.toPlacement S current)) htailPlaces
      · intro i
        cases i using Fin.cases with
        | zero => exact hcurrent
        | succ j => exact htailInside j
      · simpa [run, WindowRun.prepend] using hterminal
      · simpa [run, WindowRun.prepend] using hfinal

/-- When the unplaced sentinel is outside W, the canonical route ends with
no attachment inside W, while that sentinel remains enabled. -/
theorem route_regional_handoff_quiet
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1)
    (W : Set (Position d))
    (exit : PhysicalMove (d := d) (Label := Label))
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (start : S.State) (occupied : Finset (Position d))
    (hinside : ∀ move ∈ route, move.1 ∈ W)
    (hexit : exit.1 ∉ W)
    (hnodup : ((route ++ [exit]).map Prod.fst).Nodup)
    (hcut : RouteCut S start occupied (route ++ [exit]))
    (hfront : ∀ p ∈ W, ∀ t, S.CanAttach start p t ↔
      (p = (route.headD exit).1 ∧ t = (route.headD exit).2))
    (hen : S.CanAttach start (route.headD exit).1 (route.headD exit).2)
    (hroute : RouteOK S index occupied (route ++ [exit])) :
    ∃ run : WindowRun S W route.length,
      run.state 0 = start ∧
      List.ofFn (fun i : Fin route.length =>
        ({ position := run.pos i, tile := run.tile i } : S.Placement)) =
          route.map (Move.toPlacement S) ∧
      (∀ i, run.pos i ∈ W) ∧
      S.CanAttach (run.state (Fin.last route.length)) exit.1 exit.2 ∧
      (LocalFrontier.silent (S := S) W).Holds (run.state (Fin.last route.length)) := by
  obtain ⟨run, h0, hsched, hpos, henExit, hend⟩ :=
    route_regional_handoff S index hindex hτ W exit route start occupied
      hinside hnodup hcut hfront hen hroute
  refine ⟨run, h0, hsched, hpos, henExit, ?_⟩
  intro p hp t
  have hnot : ¬ S.CanAttach (run.state (Fin.last route.length)) p t := by
    intro ha
    exact hexit (((hend p hp t).mp ha).1 ▸ hp)
  simpa only [LocalFrontier.silent, Finset.notMem_empty, iff_false] using hnot

#print axioms route_regional_handoff
#print axioms route_regional_handoff_quiet

end Tile.Checker.FiniteSingletonTrace

