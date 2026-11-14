/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRoute

@[expose] public section


/-! A sentinel is checked but not placed.  This variant retains the exact
endpoint frontier for composition with the next station or reset route. -/
set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem route_forcedPrefix_handoff
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (htemperature : S.temperature = 1)
    (exit : PhysicalMove (d := d) (Label := Label))
    (route : List (PhysicalMove (d := d) (Label := Label))) :
    ∀ (start : S.State) (initial : EnabledFrontier S start)
      (occupied : Finset (Position d)),
      ((route ++ [exit]).map Prod.fst).Nodup →
      RouteCut S start occupied (route ++ [exit]) →
      (∀ first rest, route ++ [exit] = first :: rest → initial.moves = {first}) →
      RouteOK S index occupied (route ++ [exit]) →
      ∃ forced : ForcedPrefix S route.length,
        forced.state 0 = start ∧
        List.ofFn (fun i : Fin route.length =>
          ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
          route.map (Move.toPlacement S) ∧
        ∃ frontier : EnabledFrontier S (forced.state (Fin.last route.length)),
          frontier.moves = {exit} := by
  induction route with
  | nil =>
      intro start initial occupied hnodup hcut hfront hroute
      exact ⟨ForcedPrefix.nil start, rfl, rfl, initial, hfront exit [] rfl⟩
  | cons current rest ih =>
      intro start initial occupied hnodup hcut hfront hroute
      have hsingle := hfront current (rest ++ [exit]) rfl
      have hunique := initial.canAttach_iff_of_singleton hsingle
      let enabled := (hunique current.1 current.2).mpr ⟨rfl, rfl⟩
      have hn : current.1 ∉ (rest ++ [exit]).map Prod.fst ∧
          ((rest ++ [exit]).map Prod.fst).Nodup := List.nodup_cons.mp hnodup
      have hcutNext := hcut.after_attach hn.1 enabled
      obtain ⟨next, remaining, hrest⟩ : ∃ next remaining,
          rest ++ [exit] = next :: remaining := by
        cases rest with
        | nil => exact ⟨exit, [], rfl⟩
        | cons next remaining => exact ⟨next, remaining ++ [exit], rfl⟩
      have hparts : (∃ out, LocalStepOK S index occupied ⟨current, out, next⟩) ∧
          RouteOK S index (insert current.1 occupied) (rest ++ [exit]) := by
        simpa only [List.cons_append, hrest, RouteOK] using hroute
      obtain ⟨out, hlocal⟩ := hparts.1
      have hdelta := localNewMovesSingleton_of_localStep S index hindex
        start occupied ⟨current, out, next⟩ hlocal hcut.1
        (hcut.2 next (by simp only [List.cons_append, hrest]; simp))
      let nextFrontier := initial.advance htemperature enabled
      have hnext : nextFrontier.moves = {next} :=
        EnabledFrontier.advance_moves_localSingleton
          initial htemperature hsingle enabled hdelta
      obtain ⟨tail, htailStart, htailPlaces, finalFrontier, hfinal⟩ :=
        ih _ nextFrontier (insert current.1 occupied) hn.2 hcutNext
          (by intro first suffix heq
              rw [hrest] at heq
              have hfirst := (List.cons.inj heq).1
              simpa [← hfirst] using hnext)
          hparts.2
      let forced := ForcedPrefix.prepend tail start current.1 current.2
        enabled hunique htailStart.symm
      refine ⟨forced, rfl, ?_, finalFrontier, hfinal⟩
      rw [List.ofFn_succ]
      simpa [forced, ForcedPrefix.prepend, Move.toPlacement] using
        congrArg (List.cons (Move.toPlacement S current)) htailPlaces

#print axioms route_forcedPrefix_handoff
end Tile.Checker.FiniteSingletonTrace
