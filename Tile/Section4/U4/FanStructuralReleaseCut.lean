/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReleaseTailFork

@[expose] public section


/-! The station pass supplies both physical blockers for the release cut.
Vacancy of later release cells is an explicit source condition: PassCut alone
only states vacancy of the first tail cell. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReleaseCut

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralReleaseTailPrefix
open Tile.Section4.U4.FanStructuralReleaseHandoff
open Tile.Section4.U4.FanStructuralReleasePassHandoff
open Tile.Section4.U4.FanStructuralReleaseTailFork
open Tile.Section4.U4.FanStructuralReleaseForkBranch
open Tile.Section4.U4.FanStructuralReleaseGuideBlocker
open Tile.Section4.Round3.PassDriver

def releasePrefix (p : Parity) : List (Position 3 × PhysicalTile 3 Label) :=
  tailPiece p 31 ++
    [(pos 31 8 5,tailForkTile p),
     (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]

theorem releasePrefix_head (p : Parity) :
    (releasePrefix p).head? = some (tailMove p (tailIndex0 31)) := by
  cases p <;> rfl

theorem releasePrefix_nodup (p : Parity) :
    ((releasePrefix p).map Prod.fst).Nodup := by
  cases p <;> decide

theorem resetParent_mem_station (p : Parity) (s : State) (b : Bool) :
    (pos 31 1 0,forkTile p s b) ∈ stationPiece p s b := by
  simp [stationPiece]

theorem resetParent_mem_passSchedule (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool) :
    ({ position := pos 31 1 0,
       tile := forkTile p
         ((fanDriver p).lastStation s b w).1
         ((fanDriver p).lastStation s b w).2 } : S.Placement) ∈
      (fanDriver p).passSchedule S s (b :: w) := by
  set_option backward.isDefEq.respectTransparency false in
    rw [Driver.mem_passSchedule]
  refine ⟨(((fanDriver p).lastStation s b w).1,
    ((fanDriver p).lastStation s b w).2, ([] : List Bool)),
    Driver.lastStation_mem_stations (fanDriver p) s b w,
    (pos 31 1 0,forkTile p
      ((fanDriver p).lastStation s b w).1
      ((fanDriver p).lastStation s b w).2),
    resetParent_mem_station p _ _,?_⟩
  simpa [Driver.origin_zero,translate_zero,translateMove,Move.toPlacement]

theorem resetParent_occupied_at_pass_end (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (L : Nat) (F : ForcedPrefix S L)
    (hplaces : List.ofFn (fun i : Fin L =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
      (fanDriver p).passSchedule S s (b :: w)) :
    ¬ Configuration.Vacant (F.state (Fin.last L)).1 (pos 31 1 0) := by
  exact F.endpoint_occupied_of_mem _ hplaces _
    (resetParent_mem_passSchedule S p s b w)

/-- A strengthened release cut records the later-cell vacancy missing from
the generic station PassCut and the source schedule separation needed to
transport it through the already forced station pass. -/
structure InitialReleaseVacancy (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (st : S.State) : Prop where
  vacant : ∀ move ∈ releasePrefix p,
    Configuration.Vacant st.1 move.1
  separate : ∀ move ∈ releasePrefix p,
    ∀ placed ∈ (fanDriver p).passSchedule S s (b :: w),
      move.1 ≠ placed.position

theorem station_end_release_cut (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (L : Nat) (F : ForcedPrefix S L)
    (hplaces : List.ofFn (fun i : Fin L =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
      (fanDriver p).passSchedule S s (b :: w))
    (hrelease : InitialReleaseVacancy S p s b w (F.state 0)) :
    RouteCut S (F.state (Fin.last L))
      {pos 31 8 6,pos 31 1 0} (releasePrefix p) := by
  constructor
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact guideBlocker_occupied_at_pass_end S p s b w L F hplaces
    · exact resetParent_occupied_at_pass_end S p s b w L F hplaces
  · intro move hm
    exact F.endpoint_vacant_of_not_mem _ hplaces move.1
      (hrelease.vacant move hm) (fun placed hp =>
        hrelease.separate move hm placed hp)

/-- The actual station endpoint frontier drives the source release prefix
through the lower fork whenever the stronger release vacancy is available. -/
theorem release_forced_from_station (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (hτ : S.temperature = 1)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (L : Nat) (F : ForcedPrefix S L)
    (hplaces : List.ofFn (fun i : Fin L =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
      (fanDriver p).passSchedule S s (b :: w))
    (fr : EnabledFrontier S (F.state (Fin.last L)))
    (hfront : fr.moves = {tailMove p (tailIndex0 31)})
    (hrelease : InitialReleaseVacancy S p s b w (F.state 0)) :
    ∃ forced : ForcedPrefix S (releasePrefix p).length,
      forced.state 0 = F.state (Fin.last L) ∧
      List.ofFn (fun i : Fin (releasePrefix p).length =>
        ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
        (releasePrefix p).map (Move.toPlacement S) := by
  have hcut := station_end_release_cut S p s b w L F hplaces hrelease
  have hroute : RouteOK S (canonicalIndex S.tileSet)
      {pos 31 8 6,pos 31 1 0} (releasePrefix p) := by
    exact tailPiece_fork_lower_route S hstock hpos p
  apply route_forcedPrefix S (canonicalIndex S.tileSet)
    (canonicalIndex_checkB S.tileSet) hτ (releasePrefix p)
    (releasePrefix_nodup p) (F.state (Fin.last L)) fr
    {pos 31 8 6,pos 31 1 0} hcut
  · intro first rest heq
    have h := congrArg List.head? heq
    simp only [releasePrefix_head,List.head?_cons,Option.some.injEq] at h
    subst first
    exact hfront
  · exact hroute

#print axioms resetParent_mem_passSchedule
#print axioms resetParent_occupied_at_pass_end
#print axioms station_end_release_cut
#print axioms release_forced_from_station

end Tile.Section4.U4.FanStructuralReleaseCut
