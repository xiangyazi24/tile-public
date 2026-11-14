/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralReturnOrder
public import Tile.Section4.Round3.Q6StructuralReturnLoReceiver
public import Tile.Section4.Round3.Q6StructuralReturnSchedule

@[expose] public section


/-!
# Source-edge certificates for the shared odd return

All four edges use receiver fibres proved over the entire typed station
stock. Freshness and blocked non-output faces are supplied by the ordered
source-prefix proof, separately from this semantic edge interface.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralReturnLocalStep
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralReturnPath Q6StructuralReturnFaces Q6StructuralReturnReceiver Q6StructuralReturnLoReceiver
open Q6StructuralReturnPath Q6StructuralReturnFaces Q6StructuralReturnLoReceiver

/-- Complete receiver classification for every semantic native-return edge,
including both sides of the bridge and the successor-state LO seam. -/
theorem station_edge_fibre (s : State) (b : Bool) (e : Edge s b) :
    Q6StructuralOddFamily.stationFamily.fibre (out s b e).opposite
      (some (port s b e))={(next s b e).2} := by
  cases e with
  | ordinary i hn hc => exact station_path_fibre s b i hn hc
  | intoBridge i hc => exact station_bridge_in_fibre s b i hc
  | outOfBridge i hc hn => exact station_bridge_out_fibre s b i hc hn
  | toLo i hl =>
      have ho := last_direction (step s b).1 i hl
      have hop : xp.opposite=xm := by decide
      simpa [out,port,next,ho,hop] using station_lo_fibre s b

/-- Semantic LocalStep interface consumed by the actual source-prefix route.
The only geometric side conditions are target freshness and other-face blocking. -/
theorem edge_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b : Bool) (e : Edge s b) (occupied : Finset (Position 3))
    (hfresh : (next s b e).1 ∉ occupied)
    (hother : ∀ d,d≠out s b e → nbr (current s b e).1 d ∈ occupied ∨ (current s b e).2 d=none)
    (hstrength : 0 < S.glue.strength (port s b e)) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied ⟨current s b e,out s b e,next s b e⟩ := by
  refine ⟨edge_geometry s b e,hfresh,?_,?_⟩
  · change indexedIncoming S _ (current s b e).2 (out s b e)=_
    simp only [indexedIncoming,edge_output,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup ((out s b e).opposite,some (port s b e))=
        Q6StructuralOddFamily.stationFamily.fibre (out s b e).opposite (some (port s b e)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),Family.mem_fibre,hstock]
    rw [hi,station_edge_fibre]
  · intro d hd
    rcases hother d hd with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (current s b e).2 d=∅
      rw [indexedIncoming,hn]

open Q6StructuralReturnOrder

private theorem source_next_fresh (s : State) (b : Bool) (base : Finset (Position 3))
    (hb : ∀ q ∈ base,Before q) (k : Fin (Count (step s b).1-1)) :
    (move s b ⟨k.val+1,by have := k.isLt; omega⟩).1 ∉ occupied base (step s b).1 k.val := by
  let j : Fin (Count (step s b).1) := ⟨k.val+1,by have := k.isLt; omega⟩
  have h := next_fresh base (step s b).1 hb j k.val (by change k.val≤k.val+1; omega)
  change (move s b j).1 ∉ occupied base (step s b).1 k.val
  rw [move_position s b j]
  exact h

private theorem source_other_occupied (s : State) (b : Bool) (base : Finset (Position 3))
    (hp : parent (step s b).1 (hasTail s) ∈ base)
    (j : Fin (Count (step s b).1)) (hj : j.val<Count (step s b).1-1)
    (d : Direction 3) (hd : d≠outgoing (step s b).1 j) :
    nbr (move s b j).1 d ∈ occupied base (step s b).1 j.val ∨ (move s b j).2 d=none := by
  by_cases hi : d=incoming (step s b).1 (hasTail s) j
  · left
    have h := input_occupied base (step s b).1 (hasTail s) hp j
    simpa only [move_position s b j,hi] using h
  · exact Or.inr (move_other s b j hj d hi hd)

/-- Each adjacent pair of the exact source order has its checked LocalStep.
The entrance supplies its occupied parent and the preceding prefix's geometry. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hb : ∀ q ∈ base,Before q) (hp : parent (step s b).1 (hasTail s) ∈ base)
    (k : Fin (Count (step s b).1-1))
    (hstrength : 0 < S.glue.strength (port s b (edgeAt s b k))) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied base (step s b).1 k.val)
      ⟨move s b ⟨k.val,by have := k.isLt; omega⟩,out s b (edgeAt s b k),
        move s b ⟨k.val+1,by have := k.isLt; omega⟩⟩ := by
  have hf : (next s b (edgeAt s b k)).1 ∉ occupied base (step s b).1 k.val := by
    simpa only [edgeAt_next s b k] using source_next_fresh s b base hb k
  have ho : ∀ d,d≠out s b (edgeAt s b k) →
      nbr (current s b (edgeAt s b k)).1 d ∈ occupied base (step s b).1 k.val ∨
        (current s b (edgeAt s b k)).2 d=none := by
    intro d hd
    have h := source_other_occupied s b base hp
      ⟨k.val,by have := k.isLt; omega⟩ k.isLt d (by simpa only [edgeAt_out s b k] using hd)
    simpa only [edgeAt_current s b k] using h
  have h := edge_localStep S hstock s b (edgeAt s b k)
    (occupied base (step s b).1 k.val) hf ho hstrength
  simpa only [edgeAt_current s b k,edgeAt_next s b k] using h

/-- The entire shared native-return and patched LO source order is a route.
The preceding store/double prefix supplies the two explicit geometric facts. -/
theorem native_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hb : ∀ q ∈ base,Before q) (hp : parent (step s b).1 (hasTail s) ∈ base)
    (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet) base (List.ofFn (move s b)) := by
  have hz : occupied base (step s b).1 0=base := by simp [occupied]
  rw [← hz]
  apply Q6StructuralStoreSchedule.route_ofFn S (canonicalIndex S.tileSet)
    (Count (step s b).1) (move s b) (occupied base (step s b).1)
  · intro j hj
    let k : Fin (Count (step s b).1-1) := ⟨j,by omega⟩
    exact ⟨out s b (edgeAt s b k),source_localStep S hstock s b base hb hp k (hstrength _)⟩
  · intro j hj
    simpa only [move_position] using occupied_succ base (step s b).1 j hj

open Q6StructuralStoreRoute Q6StructuralStoreSchedule Q6StructuralStoreComposition
open Q6StructuralStoreExit Q6StructuralDoubleSchedule Q6StructuralDoubleComposition
open Q6StructuralReturnSchedule

private theorem native_head (s : State) (b : Bool) :
    List.ofFn (move s b)=returnStartCell s b ::
      List.ofFn (fun i : Fin (Count (step s b).1-1) => move s b i.succ) := by
  rw [List.ofFn_succ]
  congr 1

private theorem store_base_before (b final w : Bool) :
    ∀ q ∈ doubleBase b final w,Before q := by
  intro q hq
  rcases doubleBase_before b final w q hq with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private theorem tail_base_before (b final w : Bool) :
    ∀ q ∈ doubleOccupied b final w 30,Before q := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact store_base_before b final w q hq
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact Or.inr (Or.inr (double_neg w i))

private theorem store_parent (b final w : Bool) : parent w false ∈ doubleBase b final w := by
  change terminalPos w .returnPort ∈ insert (terminalPos w .returnPort) (exitOccupied b final w)
  exact Finset.mem_insert_self _ _

private theorem tail_parent (b final w : Bool) : parent w true ∈ doubleOccupied b final w 30 := by
  have hp : parent w true=doublePos w 29 := by cases w <;> rfl
  rw [hp]
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨29,by simp,rfl⟩

private theorem direct_continuation (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=false)
    (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort :: List.ofFn (move s b)) := by
  apply route_join
  · rw [storePrefix_endpoint]
    exact store_routeOK S hstock s b final (fun _ => hstrength _) (fun _ => hstrength _)
      (fun _ => hstrength _) (fun _ => hstrength _)
  · rw [storePrefix_occupied,native_head]
    refine ⟨⟨xp,store_exit_localStep S hstock s b final .direct hs (hstrength _)⟩,?_⟩
    have hr := native_routeOK S hstock s b (doubleBase b final (step s b).1)
      (store_base_before b final (step s b).1) (by rw [hs]; exact store_parent b final (step s b).1)
      hstrength
    rw [native_head] at hr
    rw [Q6StructuralDoubleComposition.terminal_position]
    exact hr

private theorem tail_continuation (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort ::
        (List.ofFn (doubleCell s b) ++ List.ofFn (move s b))) := by
  have hd : RouteOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 0)
      (List.ofFn (doubleCell s b) ++ List.ofFn (move s b)) := by
    rw [native_head]
    apply route_extend_ofFn S (canonicalIndex S.tileSet) 30 (by decide)
      (doubleCell s b) (doubleOccupied b final (step s b).1)
    · intro j hj
      exact doubleOccupied_succ b final (step s b).1 j hj
    · exact double_routeOK S hstock s b final hs (fun _ => hstrength _)
    · intro i hi
      have he : i=29 := Fin.ext (by omega)
      subst i
      exact ⟨zp,double_exit_localStep S hstock s b final hs (hstrength _)⟩
    · have hr := native_routeOK S hstock s b (doubleOccupied b final (step s b).1 30)
        (tail_base_before b final (step s b).1) (by rw [hs]; exact tail_parent b final (step s b).1)
        hstrength
      rw [native_head] at hr
      exact hr
  apply route_join
  · rw [storePrefix_endpoint]
    exact store_routeOK S hstock s b final (fun _ => hstrength _) (fun _ => hstrength _)
      (fun _ => hstrength _) (fun _ => hstrength _)
  · rw [storePrefix_occupied]
    rw [List.ofFn_succ] at hd ⊢
    simp only [List.cons_append] at hd ⊢
    refine ⟨⟨zm,store_exit_localStep S hstock s b final .tail hs (hstrength _)⟩,?_⟩
    rw [Q6StructuralDoubleComposition.terminal_position]
    simpa [doubleOccupied,doubleBase] using hd

/-- One hasTail split gives the whole source store-to-return-to-LO continuation.
The tail branch includes all30 double cells and both entrance seams; the direct
branch enters native return immediately. The patched LO remains the endpoint. -/
theorem store_return_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort ::
        ((if hasTail s then List.ofFn (doubleCell s b) else []) ++ List.ofFn (move s b))) := by
  by_cases hs : hasTail s=true
  · simpa only [hs,if_true] using tail_continuation S hstock s b final hs hstrength
  · have hn : hasTail s=false := Bool.eq_false_iff.mpr hs
    simpa only [hn,Bool.false_eq_true,if_false,List.nil_append] using
      direct_continuation S hstock s b final hn hstrength

/-- Exact original source identity for the single conditional continuation.
No generated registry or additional stock is introduced by the route schedule. -/
theorem store_return_source_schedule (s : State) (b : Bool) :
    ((shiftedStorePiece true s b).map (fun (q,t) => (q,nativeStoreTile true s b q t)) ++
      (if hasTail s then Q6StructuralTail.doublePiece true s b else [])) ++ nativeSchedule s b=
    storePrefix s b ++ terminalCell s b .returnPort ::
      ((if hasTail s then List.ofFn (doubleCell s b) else []) ++ List.ofFn (move s b)) := by
  by_cases hs : hasTail s=true
  · simp only [hs,if_true]
    rw [store_double_source_schedule,nativeSchedule_order]
    simp only [List.append_assoc,List.cons_append]
  · simp only [hs,Bool.false_eq_true,if_false,List.append_nil,List.nil_append]
    rw [store_source_schedule,←storePrefix_endpoint,nativeSchedule_order]
    simp only [List.append_assoc,List.singleton_append]

end Tile.Section4.Round3.Q6StructuralReturnLocalStep
#print axioms Tile.Section4.Round3.Q6StructuralReturnLocalStep.station_edge_fibre
#print axioms Tile.Section4.Round3.Q6StructuralReturnLocalStep.edge_localStep

#print axioms Tile.Section4.Round3.Q6StructuralReturnLocalStep.source_localStep
#print axioms Tile.Section4.Round3.Q6StructuralReturnLocalStep.native_routeOK

#print axioms Tile.Section4.Round3.Q6StructuralReturnLocalStep.store_return_routeOK
#print axioms Tile.Section4.Round3.Q6StructuralReturnLocalStep.store_return_source_schedule
