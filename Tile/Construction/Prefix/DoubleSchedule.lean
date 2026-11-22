/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StoreExit
public import Tile.Construction.Prefix.DoubleRoute

@[expose] public section


/-!
# Source schedule of the odd double-store detour

The 30 source roles begin immediately after the tail store exit. Their
positions remain the original doublePiece polyline; occupancy grows by the
strict source prefix. The return bridge after the last role is separate.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.DoubleSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.Tail
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.StoreExit
open Tile.Construction.Prefix.StoreSchedule Tile.Construction.Prefix.StoreRoute

/-- Original doublePiece position, indexed by its source role. -/
def doublePos (w : Bool) (i : Fin 30) : Position 3 :=
  let q := doublePoint (sourceStoreY w+1) i
  pos q.1 q.2.1 q.2.2

/-- The exact move appearing in the source's Fin30 map. -/
def doubleCell (s : State) (b : Bool) (i : Fin 30) : Position 3 × PhysicalTile 3 Label :=
  (doublePos (step s b).1 i,doubleTile true s b i)

private theorem double_turns (w : Bool) : ∀ i : Fin 30,
    toward (doublePoint (sourceStoreY w+1) i) (doublePrev (sourceStoreY w+1) i) ≠
      toward (doublePoint (sourceStoreY w+1) i) (doubleNext (sourceStoreY w+1) i) := by
  cases w <;> decide

private theorem double_reverse (w : Bool) : ∀ i : Fin 29,
    (toward (doublePoint (sourceStoreY w+1) ⟨i.val,by omega⟩)
      (doublePoint (sourceStoreY w+1) ⟨i.val+1,by omega⟩)).opposite =
    toward (doublePoint (sourceStoreY w+1) ⟨i.val+1,by omega⟩)
      (doublePrev (sourceStoreY w+1) ⟨i.val+1,by omega⟩) := by
  cases w <;> decide

/-- Adjacent source roles occupy neighboring lattice points. -/
theorem double_geometry (s : State) (b : Bool) (i : Fin 29) :
    nbr (doubleCell s b ⟨i.val,by omega⟩).1 (edgeOut s b i)=
      (doubleCell s b ⟨i.val+1,by omega⟩).1 := by
  change nbr (doublePos (step s b).1 ⟨i.val,by omega⟩)
    (toward (doublePoint (sourceStoreY (step s b).1+1) ⟨i.val,by omega⟩)
      (doublePoint (sourceStoreY (step s b).1+1) ⟨i.val+1,by omega⟩))=
    doublePos (step s b).1 ⟨i.val+1,by omega⟩
  generalize (step s b).1=w
  revert i
  cases w <;> decide

private theorem double_output (s : State) (b : Bool) (i : Fin 29) :
    (doubleCell s b ⟨i.val,by omega⟩).2 (edgeOut s b i)=
      some (.doubleEdge true s b i) := by
  have hi : i.val+1<30 := by omega
  have hn := double_turns (step s b).1 ⟨i.val,by omega⟩
  simp only [doubleNext,hi,↓reduceDIte] at hn
  simp only [doubleCell,doubleTile,edgeOut,Ne.symm hn,↓reduceIte,doubleNext,hi,
    ↓reduceDIte,doubleOutgoing]

private theorem double_input (s : State) (b : Bool) (i : Fin 29) :
    (doubleCell s b ⟨i.val+1,by omega⟩).2 (edgeOut s b i).opposite=
      some (.doubleEdge true s b i) := by
  change doubleTile true s b ⟨i.val+1,by omega⟩ _=_
  rw [show (edgeOut s b i).opposite=_ from double_reverse (step s b).1 i]
  simp [doubleTile,doubleIncoming]

private theorem double_mem (s : State) (b : Bool) (hs : hasTail s=true) (i : Fin 30) :
    (doubleCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(doubleCell s b i).1,?_⟩
  have hm : doubleCell s b i ∈ doublePiece true s b := by
    exact List.mem_map.mpr ⟨i,by simp,rfl⟩
  simp only [stationPiece,nativePiece,hs,↓reduceIte,List.mem_append]
  tauto

/-- The actual station source has exactly the successor receiver at each
internal double edge. The tail predicate supplies that source component. -/
theorem station_double_fibre (s : State) (b : Bool) (hs : hasTail s=true) (i : Fin 29) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (edgeOut s b i).opposite
      (some (.doubleEdge true s b i)) = {(doubleCell s b ⟨i.val+1,by omega⟩).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_double_receiver_unique s b i t ht hf
  · rintro rfl
    exact ⟨double_mem s b hs _,double_input s b i⟩

/-- The store endpoint has been placed when the first double cell moves. -/
def doubleBase (b final w : Bool) : Finset (Position 3) :=
  insert (terminalPos w .returnPort) (exitOccupied b final w)

/-- Exactly the earlier double source roles augment the store prefix. -/
def doubleOccupied (b final w : Bool) (n : Nat) : Finset (Position 3) :=
  doubleBase b final w ∪
    (Finset.univ.filter (fun i : Fin 30 => i.val<n)).image (doublePos w)

theorem doubleOccupied_succ (b final w : Bool) (n : Nat) (hn : n<30) :
    doubleOccupied b final w (n+1)=
      insert (doublePos w ⟨n,hn⟩) (doubleOccupied b final w n) := by
  have hf : Finset.univ.filter (fun i : Fin 30 => i.val<n+1)=
      insert ⟨n,hn⟩ (Finset.univ.filter (fun i : Fin 30 => i.val<n)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [doubleOccupied,hf,Finset.image_insert,Finset.union_insert]

/-- All double source positions lie strictly below the store/return plane. -/
theorem double_neg (w : Bool) : ∀ i : Fin 30, (doublePos w i) 2<0 := by
  cases w <;> decide

private theorem double_injective (w : Bool) : Function.Injective (doublePos w) := by
  cases w <;> decide

private theorem nonneg_insert (o : Finset (Position 3)) (p : Position 3)
    (ho : ∀ q ∈ o,0≤q 2) (hp : 0≤p 2) : ∀ q ∈ insert p o,0≤q 2 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact ho q hq

private theorem nonneg_fold {α : Type} (xs : List α) (f : α → Position 3)
    (o : Finset (Position 3)) (ho : ∀ q ∈ o,0≤q 2) (hf : ∀ a,0≤(f a) 2) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) o,0≤q 2 := by
  induction xs generalizing o with
  | nil => exact ho
  | cons a xs ih => exact ih _ (nonneg_insert o (f a) ho (hf a))

private theorem reader_nonneg (b final : Bool) :
    ∀ q ∈ insert (readerPos b .branchLow) (entryOccupied b final),0≤q 2 := by
  have hr : ∀ r,0≤(readerPos b r) 2 := by
    intro r
    cases r <;> cases b <;> decide
  have hb : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,0≤q 2 := by
    cases b <;> cases final <;>
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,Finset.forall_mem_insert,pos]
  have hf : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final .back,0≤q 2 := by
    unfold Tile.Construction.Prefix.ReaderSchedule.occupied
    rw [List.foldl_map]
    exact nonneg_fold _ (readerPos b) _ hb hr
  exact nonneg_insert _ _ (nonneg_insert _ _ hf (hr .branchBack)) (hr .branchLow)

private theorem north_nonneg (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n,0≤q 2 := by
  have hi : ∀ r,0≤(initialPos b r) 2 := by
    intro r
    cases r <;> simp [initialPos,pos]
  have hb : ∀ q ∈ northBaseOccupied b final,0≤q 2 :=
    nonneg_fold initialRoles (initialPos b) _ (reader_nonneg b final) hi
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact hb q hq
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    simp [northPos,pos]

theorem doubleBase_nonneg (b final w : Bool) :
    ∀ q ∈ doubleBase b final w, 0≤q 2 := by
  have ht : ∀ r,0≤(terminalPos w r) 2 := by
    intro r
    cases r <;> simp [terminalPos,pos]
  have hb : ∀ q ∈ terminalBaseOccupied b final w,0≤q 2 :=
    nonneg_insert _ _ (north_nonneg b final _) (by simp [pos])
  have hf : ∀ q ∈ terminalOccupied b final w .returnPort,0≤q 2 :=
    nonneg_fold _ (terminalPos w) _ hb ht
  exact nonneg_insert _ _ (nonneg_insert _ _ hf (ht .eastDrop)) (ht .returnPort)

private theorem double_fresh (b final w : Bool) (i : Fin 29) :
    doublePos w ⟨i.val+1,by omega⟩ ∉ doubleOccupied b final w i.val := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hn := doubleBase_nonneg b final w _ h
    have hz := double_neg w ⟨i.val+1,by omega⟩
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have hv := congrArg Fin.val (double_injective w he)
    have hjv := (Finset.mem_filter.mp hj).2
    simp only at hv
    omega

private theorem double_parent_geometry (w : Bool) : ∀ i : Fin 30,
    nbr (doublePos w i)
      (toward (doublePoint (sourceStoreY w+1) i) (doublePrev (sourceStoreY w+1) i)) =
      if h : i.val=0 then terminalPos w .returnPort
      else doublePos w ⟨i.val-1,by omega⟩ := by
  cases w <;> decide

private theorem double_parent_mem (b final w : Bool) (i : Fin 30) :
    nbr (doublePos w i)
      (toward (doublePoint (sourceStoreY w+1) i) (doublePrev (sourceStoreY w+1) i)) ∈
      doubleOccupied b final w i.val := by
  rw [double_parent_geometry]
  by_cases hi : i.val=0
  · simp [hi,doubleOccupied,doubleBase]
  · simp only [hi,↓reduceDIte,doubleOccupied]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

private theorem double_other_faces (s : State) (b final : Bool) (i : Fin 29)
    (d : Direction 3) (hd : d≠edgeOut s b i) :
    nbr (doubleCell s b ⟨i.val,by omega⟩).1 d ∈ doubleOccupied b final (step s b).1 i.val ∨
      (doubleCell s b ⟨i.val,by omega⟩).2 d=none := by
  by_cases hp : d=toward (doublePoint (sourceStoreY (step s b).1+1) ⟨i.val,by omega⟩)
      (doublePrev (sourceStoreY (step s b).1+1) ⟨i.val,by omega⟩)
  · left
    rw [hp]
    exact double_parent_mem b final (step s b).1 ⟨i.val,by omega⟩
  · right
    have hi : i.val+1<30 := by omega
    simp only [doubleCell,doubleTile,hp,↓reduceIte,doubleNext,hi,↓reduceDIte]
    exact if_neg hd

/-- Every internal double step uses the exact prior source positions and the
singleton receiver in the full typed odd station stock. -/
theorem double_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true) (i : Fin 29)
    (hstrength : 0<S.glue.strength (.doubleEdge true s b i)) :
    LocalStepOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 i.val)
      ⟨doubleCell s b ⟨i.val,by omega⟩,edgeOut s b i,doubleCell s b ⟨i.val+1,by omega⟩⟩ := by
  refine ⟨double_geometry s b i,double_fresh b final (step s b).1 i,?_,?_⟩
  · change indexedIncoming S _ (doubleCell s b ⟨i.val,by omega⟩).2 (edgeOut s b i)=_
    simp only [indexedIncoming,double_output,hstrength,↓reduceIte]
    have hindex : (canonicalIndex S.tileSet).lookup
        ((edgeOut s b i).opposite,some (.doubleEdge true s b i)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (edgeOut s b i).opposite
          (some (.doubleEdge true s b i)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_double_fibre s b hs i]
  · intro d hd
    rcases double_other_faces s b final i d hd with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (doubleCell s b ⟨i.val,by omega⟩).2 d=∅
      rw [indexedIncoming,hn]

/-- The entire original doublePiece is checked in source index order. Its
last role is retained; the outgoing doubleOut seam is not included here. -/
theorem double_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : ∀ i : Fin 29,0<S.glue.strength (.doubleEdge true s b i)) :
    RouteOK S (canonicalIndex S.tileSet) (doubleOccupied b final (step s b).1 0)
      (List.ofFn (doubleCell s b)) := by
  apply Tile.Construction.Prefix.StoreSchedule.route_ofFn S (canonicalIndex S.tileSet) 30
    (doubleCell s b) (doubleOccupied b final (step s b).1)
  · intro j hj
    let i : Fin 29 := ⟨j,by omega⟩
    exact ⟨edgeOut s b i,double_localStep S hstock s b final hs i (hstrength i)⟩
  · intro j hj
    exact doubleOccupied_succ b final (step s b).1 j hj


end Tile.Construction.Prefix.DoubleSchedule

#print axioms Tile.Construction.Prefix.DoubleSchedule.double_geometry
#print axioms Tile.Construction.Prefix.DoubleSchedule.station_double_fibre

#print axioms Tile.Construction.Prefix.DoubleSchedule.double_localStep

#print axioms Tile.Construction.Prefix.DoubleSchedule.double_routeOK
