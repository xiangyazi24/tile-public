/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.DoubleComposition

@[expose] public section


/-!
# Native-return entrance and shared route receivers

The tail entrance is the actual native patch at returnSite: its xm face is
removed and its zm face accepts doubleOut. The ordinary entrance remains the
original returnPath0 xm input already checked by StoreExit.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage
open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit

/-- Isolate the native return patch namespace from all wrapped north labels. -/
def tailKey : Label → Option (Bool × State × Bool)
  | .doubleOut p s b => some (p,s,b)
  | _ => none

/-- A source tile has no unwrapped tail-return port on any face. -/
def NoTailReturn (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind tailKey=none

private theorem wrap_noTailReturn (s : State) (t : PhysicalTile 3 Label) (h : NoTailReturn t) :
    NoTailReturn (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht,tailKey]
  · exact h d

private theorem reader_noTailReturn (s : State) (b : Bool) (r : Role) :
    NoTailReturn (readerTile true s b r) := by
  intro d
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,hs,tailKey] <;> split_ifs <;> simp_all [tailKey]

private theorem rawStore_noTailReturn (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoTailReturn (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,tailKey] <;> split_ifs <;> simp_all [tailKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,tailKey]; split_ifs <;> simp_all [tailKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,tailKey] <;> split_ifs <;> simp_all [tailKey]

private theorem shiftedStore_noTailReturn (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoTailReturn t) : NoTailReturn
        (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noTailReturn (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoTailReturn t) : NoTailReturn
        (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noTailReturn s t h d

private theorem store_source_noTailReturn (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoTailReturn (nativeStoreTile true s b q t) := by
  apply nativeStore_noTailReturn
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoTailReturn t0 := by simpa only [ha] using rawStore_noTailReturn s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noTailReturn s b q0 t0 ht
  · cases hm
    exact shiftedStore_noTailReturn s b q0 t0 ht

private theorem nativeLo_noTailReturn (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoTailReturn t) : NoTailReturn (nativeLoTile true s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noTailReturn s t h d

private theorem lo_source_noTailReturn (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoTailReturn (nativeLoTile true s b q t) := by
  apply nativeLo_noTailReturn
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro d
  simp only [tile2]
  split_ifs <;> rfl

private theorem marker_noTailReturn (s : State) (i : Fin 90) :
    NoTailReturn (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noTailReturn (i : Fin 534) :
    NoTailReturn (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noTailReturn (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoTailReturn (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noTailReturn (s : State) (b : Bool) : NoTailReturn (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl


private theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoTailReturn t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right; right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noTailReturn s b r
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noTailReturn s b q0 t0 hm
  · left
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact ⟨i,rfl⟩
    · simp at h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact lo_source_noTailReturn s b q0 t0 hm

private theorem station_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoTailReturn t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noTailReturn (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noTailReturn i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noTailReturn s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noTailReturn s b


private theorem shiftedReturn_noTailReturn (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoTailReturn t := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : NoTailReturn (shiftedReturnTile true s b i) := by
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

private theorem return_first_index (w : Bool) :
    ∀ i : Fin (returnPoints true w).length,
      northShift (sourceStoreY w)
        (pos (returnPoint true w i).1 (returnPoint true w i).2.1 (returnPoint true w i).2.2)=
          pos 3 (sourceStoreY w+1) 0 → i.val=0 := by
  cases w <;> decide

private theorem return_at_start (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b)
    (hq : q=returnSite s b) :
    nativeReturnTile true s b q t=(returnStartCell s b).2 := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : ∀ (he : (northShift (sourceStoreY (step s b).1)
      (pos (returnPoint true (step s b).1 i).1 (returnPoint true (step s b).1 i).2.1
        (returnPoint true (step s b).1 i).2.2),shiftedReturnTile true s b i)=(q,t)),
      nativeReturnTile true s b q t=(returnStartCell s b).2 := by
    intro he
    cases he
    have hz := return_first_index (step s b).1 i hq
    have hlen : 0<(returnPoints true (step s b).1).length := by omega
    have hei : i=(⟨0,hlen⟩ : Fin (returnPoints true (step s b).1).length) := Fin.ext hz
    subst i
    rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · exact hn hm.symm
    · cases hm
      have hx := congrArg (fun p : Position 3 => p 0) hq
      simp [returnBridge,returnSite,pos] at hx
  · exact hn hm.symm

private theorem return_tail_unique (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s' b')
    (hf : nativeReturnTile true s' b' q t zm=some (.doubleOut true s b)) :
    nativeReturnTile true s' b' q t=(returnStartCell s b).2 := by
  have hn := wrap_noTailReturn s' t (shiftedReturn_noTailReturn s' b' q t h) zm
  by_cases hs : hasTail s'=true
  · by_cases hq : q=returnSite s' b'
    · have he : s'=s ∧ b'=b := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      obtain ⟨hss,hbb⟩ := he
      subst s'
      subst b'
      exact return_at_start s b q t h hq
    · have he : wrapNative s' t zm=some (.doubleOut true s b) := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      rw [he] at hn
      simp [tailKey] at hn
  · have he : wrapNative s' t zm=some (.doubleOut true s b) := by
      simpa [nativeReturnTile,hs,zm,xm] using hf
    rw [he] at hn
    simp [tailKey] at hn

private theorem double_no_tail_return (s s' : State) (b b' : Bool) (i : Fin 30)
    (hf : doubleTile true s' b' i zm=some (.doubleOut true s b)) : False := by
  by_cases hi : i.val+1<30
  · unfold doubleTile doubleIncoming doubleOutgoing at hf
    split_ifs at hf <;> simp_all
  · have hv : i.val=29 := by omega
    have he : i=(29 : Fin 30) := Fin.ext hv
    subst i
    simp [doubleTile,doubleIncoming,doubleOutgoing,doublePoint,doublePoints,doublePrev,doubleNext,
      toward,zm,zp] at hf

/-- Only the first actual native-return role accepts the tail doubleOut
label on zm. In particular the double path's own output faces zp instead. -/
theorem station_tail_return_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t zm=some (.doubleOut true s b)) : t=(returnStartCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hd | hr | hn
  · obtain ⟨i,rfl⟩ := hd
    exact False.elim (double_no_tail_return s s' b b' i hf)
  · obtain ⟨⟨q0,t0⟩,h0,he⟩ := hr
    cases he
    exact return_tail_unique s s' b b' q0 t0 h0 hf
  · have h := hn zm
    rw [hf] at h
    simp [tailKey] at h

/-- The tail native patch gives the first return role its downward input. -/
theorem return_start_tail_input (s : State) (b : Bool) (hs : hasTail s=true) :
    (returnStartCell s b).2 zm=some (.doubleOut true s b) := by
  cases hw : (step s b).1 <;>
    simp [returnStartCell,returnPoint,returnPoints,oddReturnPoints,northShift,
      nativeReturnTile,returnSite,sourceStoreY,hs,hw,pos,zm,xm]

/-- The complete odd station inventory has a singleton tail-return receiver
on zm; the same source first role is used by the ordinary xm entrance. -/
theorem station_tail_return_fibre (s : State) (b : Bool) (hs : hasTail s=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm (some (.doubleOut true s b)) =
      {(returnStartCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_tail_return_unique s b t ht hf
  · rintro rfl
    exact ⟨returnStart_mem s b,return_start_tail_input s b hs⟩

end Tile.Construction.Prefix.ReturnRoute

#print axioms Tile.Construction.Prefix.ReturnRoute.station_tail_return_unique

#print axioms Tile.Construction.Prefix.ReturnRoute.return_start_tail_input
#print axioms Tile.Construction.Prefix.ReturnRoute.station_tail_return_fibre
