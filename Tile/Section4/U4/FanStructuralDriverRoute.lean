/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralGuideCompose
public import Tile.Section4.U4.FanStructuralForkExit

@[expose] public section


/-! The native FAN route field at the pass-driver consumer boundary. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralDriverRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReaderJoint
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.U4.FanStructuralStationRoute
open Tile.Section4.U4.FanStructuralGuideCompose
open Tile.Section4.U4.FanStructuralRouteComposition
open Tile.Section4.U4.FanStructuralCanonicalInventory

private def extraGuard (s : State) (b final : Bool) : Finset (Position 3) :=
  if final then {pos 31 1 1}
  else if nextState s b = .done then {pos 31 2 0} else ∅

private theorem blockers_eq (p : Parity) (s : State) (b final : Bool) :
    (fanDriver p).carried s b final ∪ (fanDriver p).parent s b final =
      readerInitial b ∪ extraGuard s b final := by
  ext q
  cases final <;> by_cases hd : nextState s b = .done <;>
    simp [fanDriver,readerInitial,readGuard,extraGuard,hd,
      Finset.mem_insert] <;> tauto

private theorem guard_fresh_station (p : Parity) (s : State) (b final : Bool) :
    ∀ m ∈ stationPiece p s b, m.1 ∉ extraGuard s b final := by
  intro m hm hg
  have hp : m.1 ∈ (stationPiece p s b).map Prod.fst := List.mem_map_of_mem hm
  cases hf : final with
  | true =>
    have hn := FanStructuralPositions.driver_exit_not_mem p s b false
    have he : m.1 = pos 31 1 1 := by simpa [extraGuard,hf] using hg
    exact hn (by simpa [fanDriver,he] using hp)
  | false =>
    by_cases hd : nextState s b = .done
    · have hn := FanStructuralPositions.driver_exit_not_mem p s b true
      have he : m.1 = pos 31 2 0 := by simpa [extraGuard,hf,hd] using hg
      exact hn (by simpa [fanDriver,he] using hp)
    · simp [extraGuard,hf,hd] at hg

private theorem occupiedAfter_union (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) :
    occupiedAfter A xs = A ∪ (xs.map Prod.fst).toFinset := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    rw [show occupiedAfter A (x :: xs) = occupiedAfter (insert x.1 A) xs by rfl]
    rw [ih]
    simp only [List.map_cons,List.toFinset_cons]
    ext q
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

private theorem station_as_forkPrefix (p : Parity) (s : State) (b : Bool) :
    stationPiece p s b = forkPrefix p s b ++ [(pos 31 1 0,forkTile p s b)] := by
  rfl

/-- The concrete route required by the structural FAN driver's `Obligations.route`.
The initial blockers are exactly the driver's carried and parent sets. -/
theorem fan_obligations_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → (fanDriver p).live s b = true) :
    RouteOK S (canonicalIndex S.tileSet)
      ((fanDriver p).carried s b final ∪ (fanDriver p).parent s b final)
      ((fanDriver p).template s b ++ [(fanDriver p).exit s b final]) := by
  let blockers := (fanDriver p).carried s b final ∪ (fanDriver p).parent s b final
  have hstation := stationPiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    (readerInitial b) (extraGuard s b final) (stationPiece p s b)
    hstation (guard_fresh_station p s b final)
  have hroute : RouteOK S (canonicalIndex S.tileSet) blockers
      (stationPiece p s b) := by
    simpa only [blockers,blockers_eq] using hext
  have hpre : RouteOK S (canonicalIndex S.tileSet) blockers
      (forkPrefix p s b ++ [(pos 31 1 0,forkTile p s b)]) := by
    simpa only [station_as_forkPrefix] using hroute
  have hlive' : final = true → nextState s b = .done := by
    intro hf
    have h := hlive hf
    simpa only [fanDriver,decide_eq_true_eq] using h
  have hpost := fork_exit_branch_route S hstock hpos p s b final hlive'
  have hocc : occupiedAfter blockers (forkPrefix p s b) = forkOccupied p s b final := by
    simp only [occupiedAfter_union,blockers,forkOccupied]
  rw [← hocc] at hpost
  have h := route_splice S (canonicalIndex S.tileSet) blockers
    (forkPrefix p s b) (pos 31 1 0,forkTile p s b)
    [(fanDriver p).exit s b final] hpre hpost
  change RouteOK S (canonicalIndex S.tileSet) blockers
    (stationPiece p s b ++ [(fanDriver p).exit s b final])
  rw [station_as_forkPrefix]
  simpa only [List.append_assoc,List.singleton_append] using h

/-- All native FAN station obligations for the structural source driver. -/
theorem fan_obligations (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) : (fanDriver p).Obligations S (canonicalIndex S.tileSet) where
  head_first := FanStructuralDriver.template_head p
  nodup := FanStructuralPositions.driver_nodup p
  route := fan_obligations_route S hstock hpos p
  exit_nonfinal := FanStructuralDriver.exit_nonfinal p
  parent_produced := FanStructuralDriver.parent_produced p
  separated := FanStructuralDriver.separated p
  exit_separated := FanStructuralDriver.exit_separated p

#print axioms fan_obligations_route
#print axioms fan_obligations

end Tile.Section4.U4.FanStructuralDriverRoute
