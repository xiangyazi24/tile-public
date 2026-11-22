/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.DoubleComposition
public import Tile.Construction.Prefix.ReturnRoute

@[expose] public section


/-!
# Internal receiver namespace of the shared native-return source

Internal returnPath indices start at 1; path0 belongs to the two entrance
seams. The only other internal labels are the return shift bridge (bridge
index 1). Wrapper decoding preserves this namespace without conflating it
with the store bridge (index 0).
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReturnInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage
open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit

/-- A path tag k denotes source returnPath(k+1); bridge tags retain their side. -/
inductive InternalPort where
  | path (k : Nat)
  | bridge (out : Bool)
  deriving DecidableEq

def northKey : NorthPort → Option (Bool × State × Bool × InternalPort)
  | .returnPath tr (k+1) => some (tr.parity,tr.current,tr.readBit,.path k)
  | .bridge tr 1 out => some (tr.parity,tr.current,tr.readBit,.bridge out)
  | _ => none

/-- Decode exactly the optional downDown layer used by native return labels. -/
def internalKey : Label → Option (Bool × State × Bool × InternalPort)
  | .north n => northKey n
  | .downDown (.north n) => northKey n
  | _ => none

/-- Canonical source spelling of an internal native-return port. -/
def internalLabel (s : State) (b : Bool) (k : InternalPort) : Label :=
  let raw := match k with
    | .path n => Label.north (.returnPath (transition true s b) (n+1))
    | .bridge out => Label.north (.bridge (transition true s b) 1 out)
  if hasTail s then .downDown raw else raw

private theorem internalLabel_key (s : State) (b : Bool) (k : InternalPort) :
    internalKey (internalLabel s b k)=some (true,s,b,k) := by
  cases k <;> unfold internalLabel <;> split_ifs <;> rfl

private def NoInternal (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind internalKey=none

private theorem downDown_none (l : Label) (h : internalKey l=none) :
    internalKey (.downDown l)=none := by
  cases l <;> simp_all [internalKey]

private theorem wrap_noInternal (s : State) (t : PhysicalTile 3 Label) (h : NoInternal t) :
    NoInternal (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      have hl := h d
      simp only [ht,Option.bind_some] at hl
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hl
  · exact h d

private theorem rawReader_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem reader_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (readerTile true s b r) := by
  intro d
  have hr := rawReader_noInternal s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind internalKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

private theorem rawStore_noInternal (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoInternal (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,internalKey,
          northKey] <;> split_ifs <;> simp_all [internalKey,northKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,internalKey,
                northKey]; split_ifs <;> simp_all [internalKey,northKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,internalKey,northKey] <;> split_ifs <;> simp_all [internalKey,northKey]

private theorem shiftedStore_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoInternal t) : NoInternal (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoInternal t) : NoInternal (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noInternal s t h d

private theorem store_source_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoInternal (nativeStoreTile true s b q t) := by
  apply nativeStore_noInternal
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoInternal t0 := by simpa only [ha] using rawStore_noInternal s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noInternal s b q0 t0 ht
  · cases hm
    exact shiftedStore_noInternal s b q0 t0 ht

private theorem nativeLo_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoInternal t) : NoInternal (nativeLoTile true s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInternal s t h d

private theorem lo_source_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoInternal (nativeLoTile true s b q t) := by
  apply nativeLo_noInternal
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro d
  simp only [tile2]
  split_ifs <;> rfl

private theorem marker_noInternal (s : State) (i : Fin 90) : NoInternal (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noInternal (i : Fin 534) :
    NoInternal (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noInternal (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInternal (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noInternal (s : State) (b : Bool) : NoInternal (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl



private theorem double_noInternal (s : State) (b : Bool) (i : Fin 30) :
    NoInternal (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    ReturnOccurrence s b q t ∨ NoInternal t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noInternal s b r
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noInternal s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noInternal s b i
    · simp at h
  · exact Or.inl (List.mem_map.mp h)
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact lo_source_noInternal s b q0 t0 hm

private theorem station_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    ReturnOccurrence s b q t ∨ NoInternal t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noInternal (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noInternal i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noInternal s b _ i
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noInternal s b

/-- Any internal return receiver in the complete station stock belongs to
an actual shifted return source role after its final native patch. -/
theorem station_internal_source (s : State) (b : Bool) (k : InternalPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) :
    ∃ (s' : State) (b' : Bool) (q : Position 3),ReturnOccurrence s' b' q t := by
  obtain ⟨s',b',q,hq⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hq with hr | hn
  · exact ⟨s',b',q,hr⟩
  · have h := hn d
    rw [hf] at h
    simp [internalLabel_key] at h


private def FromState (s : State) (b : Bool)
    (key : Option (Bool × State × Bool × InternalPort)) : Prop :=
  key=none ∨ ∃ k,key=some (true,s,b,k)

private theorem downDown_key (l : Label) :
    internalKey (.downDown l)=internalKey l ∨ internalKey (.downDown l)=none := by
  cases l <;> simp [internalKey]

private theorem wrap_range (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((wrapNative s t) d).bind internalKey) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none =>
      simp only [ht,Option.map_none,Option.bind_none]
      exact Or.inl rfl
    | some l =>
      simp only [ht,Option.map_some,Option.bind_some]
      have hr := h d
      simp only [ht,Option.bind_some] at hr
      rcases downDown_key l with he | he
      · simpa only [Option.map_some,Option.bind_some,he] using hr
      · exact Or.inl he
  · exact h d

private theorem nativeReturn_range (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((nativeReturnTile true s b q t) d).bind internalKey) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | exact Or.inl rfl | exact wrap_range s b t h d

private theorem northPath_range (s : State) (b : Bool) (n : Nat) :
    FromState s b (internalKey (.north (.returnPath (transition true s b) n))) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨.path n,rfl⟩

private theorem shiftedReturn_range (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    ∀ d,FromState s b (((shiftedReturnTile true s b i) d).bind internalKey) := by
  intro d
  dsimp only [shiftedReturnTile,returnTile]
  split_ifs <;> first
    | exact northPath_range s b i.val
    | exact northPath_range s b (i.val+1)
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

private theorem returnBridge_range (s : State) (b : Bool) :
    ∀ d,FromState s b (((returnBridge true s b).2 d).bind internalKey) := by
  intro d
  dsimp only [returnBridge,tile2]
  split_ifs <;> first
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

private theorem returnSource_range (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    ∀ d,FromState s b (((nativeReturnTile true s b q t) d).bind internalKey) := by
  apply nativeReturn_range
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact shiftedReturn_range s b i
    · cases hm; exact returnBridge_range s b
  · cases hm; exact shiftedReturn_range s b i

/-- The internal label recovers the original source state and read bit. Thus
subsequent receiver proofs range only over this station's real return roles. -/
theorem station_internal_source_state (s : State) (b : Bool) (k : InternalPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) :
    ∃ q : Position 3,ReturnOccurrence s b q t := by
  obtain ⟨s',b',q,hr⟩ := station_internal_source s b k t ht d hf
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := hr
  cases he
  have hk := returnSource_range s' b' q0 t0 hm d
  rw [hf] at hk
  change FromState s' b' (internalKey (internalLabel s b k)) at hk
  rw [internalLabel_key] at hk
  rcases hk with hk | ⟨k',hk⟩
  · cases hk
  · simp only [Option.some.injEq,Prod.mk.injEq,true_and] at hk
    obtain ⟨hs,hb,hk⟩ := hk
    subst s'
    subst b'
    exact ⟨q0,⟨(q0,t0),hm,rfl⟩⟩

end Tile.Construction.Prefix.ReturnInternal

#print axioms Tile.Construction.Prefix.ReturnInternal.station_internal_source

#print axioms Tile.Construction.Prefix.ReturnInternal.station_internal_source_state
