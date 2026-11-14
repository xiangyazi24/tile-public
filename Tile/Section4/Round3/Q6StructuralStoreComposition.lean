/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralStoreSchedule

@[expose] public section


/-! Composition of the source store segments into the original native store
route. Segment fibres and occupancy are supplied by StoreSchedule. -/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralStoreComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralState Tile.Section4.Round3.Q6StructuralTransition
open Tile.Section4.Round3.Q6StructuralStore Tile.Section4.Round3.Q6StructuralStation
open Tile.Section4.Round3.Q6StructuralResetReceivers Tile.Section4.Round3.Q6StructuralStationShift
open Tile.Section4.Round3.Q6StructuralStoreRoute Tile.Section4.Round3.Q6StructuralStoreSchedule

/-- Join two checked routes at their common endpoint, inserting only the
strict prefix of the first route into the second route's occupied set. -/
theorem route_join (S : System 3 Label) (index : PortIndex 3 Label)
    (xs ys : List (Position 3 × PhysicalTile 3 Label))
    (middle : Position 3 × PhysicalTile 3 Label) (occupied : Finset (Position 3))
    (hfirst : RouteOK S index occupied (xs ++ [middle]))
    (hsecond : RouteOK S index
      (xs.foldl (fun o m => insert m.1 o) occupied) (middle :: ys)) :
    RouteOK S index occupied (xs ++ middle :: ys) := by
  induction xs generalizing occupied with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1,hsecond⟩
    | cons b xs => exact ⟨hfirst.1,ih _ hfirst.2 hsecond⟩

/-- Bridge followed by all six source terminal cells; the bridge occupies
exactly the additional position required by the terminal segment certificate. -/
theorem bridge_terminal_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hb : 0<S.glue.strength (bridgePort s b true))
    (ht : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet)
      (northOccupied b final (northRunCount b (step s b).1))
      (bridgeCell s b :: terminalRoles.map (terminalCell s b)) := by
  exact ⟨⟨yp,store_bridge_top_localStep S hstock s b final hb⟩,
    store_terminal_routeOK S hstock s b final ht⟩

/-- The indexed occupancy recurrence is precisely the fold used by RouteOK. -/
theorem fold_ofFn (n : Nat)
    (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (ho : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j)) :
    (List.ofFn move).foldl (fun o m => insert m.1 o) (occupied 0)=occupied n := by
  induction n generalizing occupied with
  | zero => rfl
  | succ n ih =>
    have hz (h : 0<n+1) : (⟨0,h⟩ : Fin (n+1))=0 := by apply Fin.ext; simp
    have hzero := ho 0 (by omega)
    simp only [hz] at hzero
    rw [List.ofFn_succ,List.foldl_cons,←hzero]
    exact ih (fun i => move i.succ) (fun j => occupied (j+1)) (by
      intro j hj
      simpa [Nat.add_assoc] using ho (j+1) (by omega))

/-- Append a checked continuation after the last indexed source move. The
only new edge is the last move to the continuation's first move. -/
theorem route_extend_ofFn (S : System 3 Label) (index : PortIndex 3 Label)
    (n : Nat) (hn : 0<n) (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (next : Position 3 × PhysicalTile 3 Label) (tail : List (Position 3 × PhysicalTile 3 Label))
    (ho : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j))
    (hr : RouteOK S index (occupied 0) (List.ofFn move))
    (hl : ∀ i : Fin n, i.val+1=n → ∃ out,LocalStepOK S index (occupied i.val) ⟨move i,out,next⟩)
    (ht : RouteOK S index (occupied n) (next::tail)) :
    RouteOK S index (occupied 0) (List.ofFn move ++ next::tail) := by
  cases n with
  | zero => omega
  | succ n =>
    have hf := fold_ofFn n (fun i => move i.castSucc) occupied (by
      intro j hj
      exact ho j (by omega))
    have hlast := hl (Fin.last n) rfl
    have hnext := ho n (by omega)
    rw [List.ofFn_succ'] at hr ⊢
    simp only [List.concat_eq_append,List.append_assoc,List.singleton_append] at hr ⊢
    apply route_join S index (List.ofFn (fun i => move i.castSucc)) (next::tail)
      (move (Fin.last n)) (occupied 0) hr
    rw [hf]
    refine ⟨hlast,?_⟩
    have hlastEq (h : n<n+1) : (⟨n,h⟩ : Fin (n+1))=Fin.last n := by
      apply Fin.ext
      rfl
    simpa only [hnext,hlastEq] using ht

/-- The dependent north run now continues through the inserted bridge and
all six terminal source roles, using exactly its occupied-prefix recurrence. -/
theorem north_terminal_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hnorth : ∀ j,0<S.glue.strength (northPort s b j))
    (hbridge : ∀ out,0<S.glue.strength (bridgePort s b out))
    (hterminal : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (northOccupied b final 0)
      (List.ofFn (northCell s b) ++ bridgeCell s b :: terminalRoles.map (terminalCell s b)) := by
  apply route_extend_ofFn S (canonicalIndex S.tileSet) _ (northRun_pos b (step s b).1)
    (northCell s b) (northOccupied b final) (bridgeCell s b) (terminalRoles.map (terminalCell s b))
  · intro j hj
    rw [northCell_position]
    exact northOccupied_succ b final j
  · exact store_north_routeOK S hstock s b final hnorth
  · intro i hi
    exact ⟨yp,store_north_bridge_localStep S hstock s b final i hi (hbridge false)⟩
  · exact bridge_terminal_routeOK S hstock s b final (hbridge true) hterminal

private theorem ofFn_nonempty (n : Nat) (hn : 0<n)
    (f : Fin n → Position 3 × PhysicalTile 3 Label) :
    ∃ rest,List.ofFn f=f ⟨0,hn⟩::rest := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨List.ofFn (fun i => f i.succ),?_⟩
    have hz : (0 : Fin (n+1))=⟨0,hn⟩ := by apply Fin.ext; simp
    simpa only [List.ofFn_succ] using
      congrArg (fun j => f j :: List.ofFn (fun i => f i.succ)) hz

/-- The complete store schedule has RouteOK. `store_source_schedule` identifies
this explicit list with the entire original shifted/native store list, without
any added premise. Exact occupied prefixes and the last native returnPort are
retained; no outgoing continuation from returnPort is asserted. -/
theorem store_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hinitial : ∀ k,0<S.glue.strength (initialPort s b (initialTarget k)))
    (hnorth : ∀ j,0<S.glue.strength (northPort s b j))
    (hbridge : ∀ out,0<S.glue.strength (bridgePort s b out))
    (hterminal : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b)) := by
  have hpos (k : StoreInitialRole) : (initialCell s b k).1=initialPos b k := by
    rw [initialCell_eq]
    cases k <;> rfl
  have hfin : (List.finRange (northRunCount b (step s b).1)).map (northCell s b) =
      List.ofFn (northCell s b) := by
    change (List.ofFn (fun i : Fin (northRunCount b (step s b).1) => i)).map (northCell s b)=_
    rw [List.map_ofFn]
    rfl
  obtain ⟨rest,hr⟩ := ofFn_nonempty _ (northRun_pos b (step s b).1) (northCell s b)
  have hnt := north_terminal_routeOK S hstock s b final hnorth hbridge hterminal
  rw [hfin,hr]
  simp only [initialRoles,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.append_assoc]
  refine ⟨⟨_,store_initial_localStep S hstock s b final .start (hinitial .start)⟩,?_⟩
  rw [hpos]
  refine ⟨⟨_,store_initial_localStep S hstock s b final .second (hinitial .second)⟩,?_⟩
  rw [hpos]
  refine ⟨⟨_,store_initial_localStep S hstock s b final .bridge (hinitial .bridge)⟩,?_⟩
  rw [hpos]
  refine ⟨⟨_,store_corner_localStep S hstock s b final (hnorth 0)⟩,?_⟩
  rw [hpos]
  have ho : insert (initialPos b .northCorner) (cornerOccupied b final)=northOccupied b final 0 := by
    simp [cornerOccupied,initialOccupied,initialOrdinal,initialRoles,northOccupied,northBaseOccupied]
  change RouteOK S (canonicalIndex S.tileSet)
    (insert (initialPos b .northCorner) (cornerOccupied b final))
    (northCell s b ⟨0,northRun_pos b (step s b).1⟩ :: rest ++
      bridgeCell s b :: terminalRoles.map (terminalCell s b))
  rw [ho]
  simpa only [hr,List.cons_append] using hnt

end Tile.Section4.Round3.Q6StructuralStoreComposition

#print axioms Tile.Section4.Round3.Q6StructuralStoreComposition.bridge_terminal_routeOK

#print axioms Tile.Section4.Round3.Q6StructuralStoreComposition.north_terminal_routeOK

#print axioms Tile.Section4.Round3.Q6StructuralStoreComposition.store_routeOK
