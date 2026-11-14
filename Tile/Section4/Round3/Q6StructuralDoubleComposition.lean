/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralDoubleSchedule

@[expose] public section


/-!
# Store-to-double source composition

The strict store prefix folds to the occupied set used by the checked store
exit. Joining at the retained native returnPort therefore adds the actual
hasTail detour without replacing or reseeding the station inventory.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralDoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralResetReceivers Q6StructuralStoreRoute Q6StructuralStoreSchedule
open Q6StructuralStoreComposition Q6StructuralStoreExit Q6StructuralDoubleRoute Q6StructuralDoubleSchedule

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
    terminalPos,Q6StructuralStationShift.northShift,pos]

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
  have hn := Q6StructuralStoreComposition.fold_ofFn (northRunCount b (step s b).1)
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

/-- The concatenated normalized list is exactly the actual shifted/native
store source followed by the actual doublePiece source. -/
theorem store_double_source_schedule (s : State) (b : Bool) :
    ((Q6StructuralStationShift.shiftedStorePiece true s b).map fun (q,t) =>
      (q,Q6StructuralStation.nativeStoreTile true s b q t)) ++
      Q6StructuralTail.doublePiece true s b =
    storePrefix s b ++ terminalCell s b .returnPort :: List.ofFn (doubleCell s b) := by
  have hd : Q6StructuralTail.doublePiece true s b=List.ofFn (doubleCell s b) := by
    change (List.ofFn (fun i : Fin 30 => i)).map (doubleCell s b)=List.ofFn (doubleCell s b)
    rw [List.map_ofFn]
    rfl
  rw [store_source_schedule,hd,←storePrefix_endpoint]
  simp only [List.append_assoc,List.singleton_append]

/-- The original store source schedule continues through the hasTail exit
and every doublePiece role. The final doubleOut-to-return seam remains next. -/
theorem store_double_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hinitial : ∀ k,0<S.glue.strength (initialPort s b (initialTarget k)))
    (hnorth : ∀ j,0<S.glue.strength (northPort s b j))
    (hbridge : ∀ out,0<S.glue.strength (bridgePort s b out))
    (hterminal : ∀ k,0<S.glue.strength (terminalBodyPort s b k))
    (hexit : 0<S.glue.strength (.doubleIn true s b))
    (hdouble : ∀ i : Fin 29,0<S.glue.strength (.doubleEdge true s b i)) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort :: List.ofFn (doubleCell s b)) := by
  apply Q6StructuralStoreComposition.route_join
  · rw [storePrefix_endpoint]
    exact store_routeOK S hstock s b final hinitial hnorth hbridge hterminal
  · rw [storePrefix_occupied]
    have hd := double_routeOK S hstock s b final hs hdouble
    have hlist : List.ofFn (doubleCell s b)=doubleCell s b 0 ::
        List.ofFn (fun i : Fin 29 => doubleCell s b i.succ) := by rw [List.ofFn_succ]
    rw [hlist] at hd ⊢
    refine ⟨⟨zm,?_⟩,?_⟩
    · exact store_exit_localStep S hstock s b final .tail hs hexit
    · rw [terminal_position]
      simpa [doubleOccupied,doubleBase] using hd

end Tile.Section4.Round3.Q6StructuralDoubleComposition

#print axioms Tile.Section4.Round3.Q6StructuralDoubleComposition.storePrefix_occupied
#print axioms Tile.Section4.Round3.Q6StructuralDoubleComposition.store_double_routeOK

#print axioms Tile.Section4.Round3.Q6StructuralDoubleComposition.store_double_source_schedule
