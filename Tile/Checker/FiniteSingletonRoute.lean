/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonTraceOccupancyView

@[expose] public section


/-! A finite route certificate uses only occupied blockers and future vacancies.
It does not require the environment to have finite or exactly enumerated support.
The final placement needs no claim about the frontier it leaves behind. -/

set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Static local geometry and receiver checks for a route.  The occupied set
contains its entry blockers and the already placed route cells. -/
def RouteOK (S : System d Label) (index : PortIndex d Label) :
    Finset (Position d) → List (PhysicalMove (d := d) (Label := Label)) → Prop
  | _, [] => True
  | _, [_] => True
  | occupied, current :: next :: rest =>
      (∃ out, LocalStepOK S index occupied ⟨current, out, next⟩) ∧
        RouteOK S index (insert current.1 occupied) (next :: rest)

/-- The construction-specific cut invariant: known blockers stay occupied,
and the entire remaining path is vacant.  No other cells are constrained. -/
def RouteCut (S : System d Label) (st : S.State)
    (occupied : Finset (Position d))
    (route : List (PhysicalMove (d := d) (Label := Label))) : Prop :=
  (∀ p ∈ occupied, ¬ Configuration.Vacant st.1 p) ∧
    ∀ move ∈ route, Configuration.Vacant st.1 move.1

/-- Attach the first route cell and transport precisely the cut invariant. -/
theorem RouteCut.after_attach
    {S : System d Label} {st : S.State} {occupied : Finset (Position d)}
    {current : PhysicalMove (d := d) (Label := Label)}
        {rest : List (PhysicalMove (d := d) (Label := Label))}
    (hcut : RouteCut S st occupied (current :: rest))
    (hfresh : current.1 ∉ rest.map Prod.fst)
    (enabled : S.CanAttach st current.1 current.2) :
    RouteCut S (S.attachState st current.1 current.2 enabled)
      (insert current.1 occupied) rest := by
  constructor
  · intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simp [Configuration.Vacant, S.attachState_val]
    · by_cases heq : p = current.1
      · subst p; simp [Configuration.Vacant, S.attachState_val]
      · simpa [Configuration.Vacant, S.attachState_val,
          Configuration.place_of_ne _ _ heq] using hcut.1 p hp
  · intro move hmove
    have hne : move.1 ≠ current.1 := by
      intro h
      apply hfresh
      exact List.mem_map.mpr ⟨move, hmove, h⟩
    simpa [Configuration.Vacant, S.attachState_val,
      Configuration.place_of_ne _ _ hne] using
      hcut.2 move (List.mem_cons_of_mem _ hmove)

/-- A checked local route in an arbitrary semantic environment gives a global
forced prefix.  Initial global uniqueness is propagated by the exact frontier
update theorem; no later uniqueness is assumed. -/
theorem route_forcedPrefix
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (htemperature : S.temperature = 1)
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (hnodup : (route.map Prod.fst).Nodup) :
    ∀ (start : S.State) (initial : EnabledFrontier S start)
      (occupied : Finset (Position d)),
      RouteCut S start occupied route →
      (∀ first rest, route = first :: rest → initial.moves = {first}) →
      RouteOK S index occupied route →
      ∃ forced : ForcedPrefix S route.length,
        forced.state 0 = start ∧
        List.ofFn (fun i : Fin route.length =>
          ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
          route.map (Move.toPlacement S) := by
  induction route with
  | nil =>
      intro start initial occupied hcut hfront hroute
      exact ⟨ForcedPrefix.nil start, rfl, rfl⟩
  | cons current rest ih =>
      intro start initial occupied hcut hfront hroute
      have hsingle := hfront current rest rfl
      have hunique := initial.canAttach_iff_of_singleton hsingle
      let enabled := (hunique current.1 current.2).mpr ⟨rfl, rfl⟩
      have hn := List.nodup_cons.mp hnodup
      have hcutNext := hcut.after_attach hn.1 enabled
      let after := S.attachState start current.1 current.2 enabled
      have htail : ∃ forced : ForcedPrefix S rest.length,
          forced.state 0 = after ∧
          List.ofFn (fun i : Fin rest.length =>
            ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
            rest.map (Move.toPlacement S) := by
        cases rest with
        | nil => exact ⟨ForcedPrefix.nil after, rfl, rfl⟩
        | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hremaining⟩ := hroute
          have hdelta := localNewMovesSingleton_of_localStep S index hindex
            start occupied ⟨current, out, next⟩ hlocal hcut.1
            (hcut.2 next (by simp))
          let nextFrontier := initial.advance htemperature enabled
          have hnext : nextFrontier.moves = {next} := by
            exact EnabledFrontier.advance_moves_localSingleton
              initial htemperature hsingle enabled hdelta
          exact ih hn.2 after nextFrontier (insert current.1 occupied)
            hcutNext (by intro first tail heq; cases heq; exact hnext) hremaining
      obtain ⟨tail, htailStart, htailPlaces⟩ := htail
      let forced := ForcedPrefix.prepend tail start current.1 current.2
        enabled hunique htailStart.symm
      refine ⟨forced, rfl, ?_⟩
      rw [List.ofFn_succ]
      simpa [forced, ForcedPrefix.prepend, Move.toPlacement] using
        congrArg (List.cons (Move.toPlacement S current)) htailPlaces

#print axioms RouteCut.after_attach
#print axioms route_forcedPrefix
end Tile.Checker.FiniteSingletonTrace
