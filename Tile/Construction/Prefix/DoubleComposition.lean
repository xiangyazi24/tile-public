/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.DoubleSchedule

@[expose] public section


/-!
# Store-to-double source composition

The strict store prefix folds to the occupied set used by the checked store
exit. Joining at the retained native returnPort therefore adds the actual
hasTail detour without replacing or reseeding the station inventory.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute
open Tile.Construction.Prefix.StoreSchedule
open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.StoreExit
open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

/-- Exact store source prefix before its native returnPort endpoint. -/
def storePrefix (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  initialRoles.map (initialCell s b) ++
    (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
    [bridgeCell s b] ++ (terminalRoles.take 5).map (terminalCell s b)

private theorem initial_position (s : State) (b : Bool) (r : StoreInitialRole) :
    (initialCell s b r).1=initialPos b r := by
  rw [initialCell_eq]
  cases r <;> rfl

theorem terminal_position (s : State) (b : Bool) (r : StoreTerminalRole) :
    (terminalCell s b r).1=terminalPos (step s b).1 r := by
  cases r <;> simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    terminalPos,Tile.Construction.Prefix.StationShift.northShift,pos]

/-- The strict source store prefix produces precisely the occupancy required
by store_exit_localStep, with no extra placements or missing store role. -/
theorem storePrefix_occupied (s : State) (b final : Bool) :
    (storePrefix s b).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final)) =
      exitOccupied b final (step s b).1 := by
  have hinit : (initialRoles.map (initialCell s b)).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final))=northBaseOccupied b final := by
    simp only [List.foldl_map,initial_position]
    rfl
  have hfin : (List.finRange (northRunCount b (step s b).1)).map (northCell s b)=
      List.ofFn (northCell s b) := by
    change (List.ofFn (fun i : Fin (northRunCount b (step s b).1) => i)).map _=_
    rw [List.map_ofFn]
    rfl
  have hn := Tile.Construction.Prefix.StoreComposition.fold_ofFn (northRunCount b (step s b).1)
    (northCell s b) (northOccupied b final) (by
      intro j hj
      rw [northCell_position]
      exact northOccupied_succ b final j)
  have hzero : northOccupied b final 0=northBaseOccupied b final := by
    simp [northOccupied]
  rw [hzero] at hn
  have hbridge : (bridgeCell s b).1=pos (storeX true) (sourceStoreY (step s b).1) 2 := rfl
  unfold storePrefix
  simp only [List.foldl_append,hinit,hfin,hn,List.foldl_cons,List.foldl_nil,hbridge,List.foldl_map,
    terminal_position]
  rfl

theorem storePrefix_endpoint (s : State) (b : Bool) :
    storePrefix s b ++ [terminalCell s b .returnPort] =
      initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  simp [storePrefix,terminalRoles,List.append_assoc]

end Tile.Construction.Prefix.DoubleComposition

#print axioms Tile.Construction.Prefix.DoubleComposition.storePrefix_occupied
