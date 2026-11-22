/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StoreExit

@[expose] public section


/-!
# Internal edges of the actual odd double-store path

The doubleEdge namespace is confined to the 30 semantic roles of doublePiece.
This is the receiver classification needed after the hasTail store exit.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.DoubleRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage
open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- Keep only internal double-store edge labels, without decoding any wrapper. -/
def doubleKey : Label → Option (Bool × State × Bool × Fin 29)
  | .doubleEdge p s b i => some (p,s,b,i)
  | _ => none

/-- Every face avoids the internal double-store namespace. -/
def NoDoubleEdge (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind doubleKey=none

private theorem wrap_noDouble (s : State) (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) :
    NoDoubleEdge (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht,doubleKey]
  · exact h d

private theorem reader_noDouble (s : State) (b : Bool) (r : Role) :
    NoDoubleEdge (readerTile true s b r) := by
  intro d
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,hs,doubleKey] <;> split_ifs <;> simp_all [doubleKey]

private theorem rawStore_noDouble (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoDoubleEdge (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,doubleKey] <;> split_ifs <;> simp_all [doubleKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,
                doubleKey]; split_ifs <;> simp_all [doubleKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,doubleKey] <;> split_ifs <;> simp_all [doubleKey]

private theorem shiftedStore_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) : NoDoubleEdge
        (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) : NoDoubleEdge
        (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noDouble s t h d

private theorem store_source_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoDoubleEdge (nativeStoreTile true s b q t) := by
  apply nativeStore_noDouble
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoDoubleEdge t0 := by simpa only [ha] using rawStore_noDouble s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noDouble s b q0 t0 ht
  · cases hm
    exact shiftedStore_noDouble s b q0 t0 ht

private theorem nativeLo_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) : NoDoubleEdge (nativeLoTile true s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noDouble s t h d

private theorem lo_source_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoDoubleEdge (nativeLoTile true s b q t) := by
  apply nativeLo_noDouble
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro d
  simp only [tile2]
  split_ifs <;> rfl

private theorem marker_noDouble (s : State) (i : Fin 90) : NoDoubleEdge (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noDouble (i : Fin 534) :
    NoDoubleEdge (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noDouble (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoDoubleEdge (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noDouble (s : State) (b : Bool) : NoDoubleEdge (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl


private theorem nativeReturn_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDoubleEdge t) :
    NoDoubleEdge (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noDouble s t h d

private theorem return_source_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoDoubleEdge (nativeReturnTile true s b q t) := by
  apply nativeReturn_noDouble
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : NoDoubleEdge (shiftedReturnTile true s b i) := by
    intro d
    unfold shiftedReturnTile returnTile
    split_ifs <;> rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact hn
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact hn

/-- Native source decomposition keeps the optional double roles and excludes
internal double labels from every other actual patched native component. -/
private theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ NoDoubleEdge t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noDouble s b r
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noDouble s b q0 t0 hm
  · left
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact ⟨i,rfl⟩
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noDouble s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact lo_source_noDouble s b q0 t0 hm

private theorem station_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ NoDoubleEdge t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noDouble (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noDouble i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noDouble s b _ i
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noDouble s b

/-- An internal double-edge occurrence anywhere in the original odd station
stock comes from an actual doublePiece role. No foreign source component can
supply this constructor, even after its final native patch. -/
theorem station_double_source (s : State) (b : Bool) (i : Fin 29)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (.doubleEdge true s b i)) :
    ∃ (s' : State) (b' : Bool) (j : Fin 30),t=doubleTile true s' b' j := by
  obtain ⟨s',b',q,hq⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hq with ⟨j,hj⟩ | hn
  · exact ⟨s',b',j,hj⟩
  · have h := hn d
    rw [hf] at h
    simp [doubleKey] at h

/-- Source direction of an internal double edge, before any runtime indexing. -/
def edgeOut (s : State) (b : Bool) (i : Fin 29) : Direction 3 :=
  let y := sourceStoreY (step s b).1+1
  toward (doublePoint y ⟨i.val,by omega⟩) (doublePoint y ⟨i.val+1,by omega⟩)

private theorem double_edge_occurrence (s s' : State) (b b' : Bool)
    (i : Fin 29) (j : Fin 30) (d : Direction 3)
    (hf : doubleTile true s' b' j d=some (.doubleEdge true s b i)) :
    s'=s ∧ b'=b ∧
      ((j.val=i.val+1 ∧ d=toward
        (doublePoint (sourceStoreY (step s' b').1+1) j)
        (doublePrev (sourceStoreY (step s' b').1+1) j)) ∨
       (j.val=i.val ∧ d=toward
        (doublePoint (sourceStoreY (step s' b').1+1) j)
        (doubleNext (sourceStoreY (step s' b').1+1) j))) := by
  unfold doubleTile at hf
  split_ifs at hf with hin hout
  · unfold doubleIncoming at hf
    split_ifs at hf with hj
    · simp at hf
    · simp only [Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
      obtain ⟨hs,hb,hi⟩ := hf
      have hv := congrArg Fin.val hi
      exact ⟨hs,hb,Or.inl ⟨by simp only at hv; omega,hin⟩⟩
  · unfold doubleOutgoing at hf
    split_ifs at hf with hj
    · simp only [Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
      obtain ⟨hs,hb,hi⟩ := hf
      have hv := congrArg Fin.val hi
      exact ⟨hs,hb,Or.inr ⟨hv,hout⟩⟩
    · simp at hf

/-- Receiving on the opposite face removes the emitting occurrence of the
same internal label. Its unique remaining source role is the successor. -/
theorem station_double_receiver_unique (s : State) (b : Bool) (i : Fin 29)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (edgeOut s b i).opposite=some (.doubleEdge true s b i)) :
    t=doubleTile true s b ⟨i.val+1,by omega⟩ := by
  obtain ⟨s',b',j,rfl⟩ := station_double_source s b i t ht _ hf
  obtain ⟨hs,hb,hj⟩ := double_edge_occurrence s s' b b' i j _ hf
  subst s'
  subst b'
  rcases hj with ⟨hv,hd⟩ | ⟨hv,hd⟩
  · have he : j=(⟨i.val+1,by omega⟩ : Fin 30) := Fin.ext hv
    rw [he]
  · have he : j=(⟨i.val,by omega⟩ : Fin 30) := Fin.ext hv
    rw [he] at hd
    have hi : i.val+1<30 := by omega
    have hout : (edgeOut s b i).opposite=edgeOut s b i := by
      simpa only [doubleNext,hi,↓reduceDIte,edgeOut] using hd
    exact False.elim (Direction.opposite_ne_self _ hout)

end Tile.Construction.Prefix.DoubleRoute

#print axioms Tile.Construction.Prefix.DoubleRoute.station_double_source

#print axioms Tile.Construction.Prefix.DoubleRoute.station_double_receiver_unique
