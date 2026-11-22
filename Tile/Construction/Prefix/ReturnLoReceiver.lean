/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReturnFaces
public import Tile.Construction.Prefix.Transition
public import Tile.Construction.Prefix.ReturnReceiver
public import Tile.Construction.Prefix.ReturnLoTransition

@[expose] public section


/-!
# Actual odd station receivers at the return-to-LO seam

Only final native LO source roles can receive LO0 on xm. Return paths emit
LO0 on xp, while other station components use disjoint constructors or roles.
Successor equality is used only to identify the patched physical LO tile.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReturnLoReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage
open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule
open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces
open Tile.Construction.Prefix.ReturnLoTransition

private def northLoKey : NorthPort → Option State
  | .lo true s 0 => some s
  | _ => none

private def loKey : Label → Option State
  | .north n => northLoKey n
  | .downDown (.north n) => northLoKey n
  | _ => none

private def NoLo (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind loKey=none

private theorem downDown_none (l : Label) (h : loKey l=none) :
    loKey (.downDown l)=none := by
  cases l <;> simp_all [loKey]

private theorem wrap_noLo (s : State) (t : PhysicalTile 3 Label) (h : NoLo t) :
    NoLo (wrapNative s t) := by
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

private theorem rawReader_noLo (s : State) (b : Bool) (r : Role) :
    NoLo (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem reader_noLo (s : State) (b : Bool) (r : Role) :
    NoLo (readerTile true s b r) := by
  intro d
  have hr := rawReader_noLo s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind loKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

private theorem rawStore_noLo (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoLo (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,loKey,northLoKey] <;> split_ifs <;> simp_all [loKey,
          northLoKey]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,loKey,
                northLoKey]; split_ifs <;> simp_all [loKey,northLoKey]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,loKey,northLoKey] <;> split_ifs <;> simp_all [loKey,northLoKey]

private theorem shiftedStore_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoLo t) : NoLo (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoLo t) : NoLo (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLo s t h d

private theorem store_source_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoLo (nativeStoreTile true s b q t) := by
  apply nativeStore_noLo
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoLo t0 := by simpa only [ha] using rawStore_noLo s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noLo s b q0 t0 ht
  · cases hm
    exact shiftedStore_noLo s b q0 t0 ht

private theorem marker_noLo (s : State) (i : Fin 90) : NoLo (markerTile true s i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noLo (i : Fin 534) :
    NoLo (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noLo (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLo (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noLo (s : State) (b : Bool) : NoLo (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl



private theorem double_noLo (s : State) (b : Bool) (i : Fin 30) :
    NoLo (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem wrap_noLo_face (s : State) (t : PhysicalTile 3 Label) (d : Direction 3)
    (h : (t d).bind loKey=none) : ((wrapNative s t) d).bind loKey=none := by
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at h
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l h
  · exact h

private theorem return_last_direction (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val+1=(returnPoints true w).length →
    toward (returnPoint true w i) (successor true w i)=xp := by
  cases w <;> decide

private theorem return_path_noLo_xm (s : State) (b : Bool) (i : PathIndex s b) :
    (shiftedReturnTile true s b i xm).bind loKey=none := by
  dsimp only [shiftedReturnTile,returnTile]
  split_ifs with h0 h1 h2 h3 h4 <;> first
    | rfl
    | (have hi : i.val+1=(returnPoints true (step s b).1).length := by omega
       have ho := return_last_direction (step s b).1 i hi
       have hne : xm ≠ xp := by decide
       exact False.elim (hne (h3.trans ho)))

private theorem nativeReturn_noLo_xm (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (t xm).bind loKey=none) :
    (nativeReturnTile true s b q t xm).bind loKey=none := by
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLo_face s t xm h

private theorem return_source_noLo_xm (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    (nativeReturnTile true s b q t xm).bind loKey=none := by
  apply nativeReturn_noLo_xm
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noLo_xm s b i
    · cases hm
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noLo_xm s b i

private theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    t=(loCell s b).2 ∨ (t xm).bind loKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noLo s b r xm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noLo s b q0 t0 hm xm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLo s b i xm
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noLo_xm s b q0 t0 hm
  · left
    simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
      (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))

private theorem station_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    t=(loCell s b).2 ∨ (t xm).bind loKey=none := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noLo (step s b).2 i xm
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noLo i xm
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noLo s b _ i xm
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noLo s b xm

/-- Every LO0 receiver on xm in the actual odd station stock is a final
native LO source role. No claim of predecessor-state injectivity is made. -/
theorem station_lo_source (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm=some (wrapped s (.north (.lo true (step s b).2 0)))) :
    ∃ s' b',t=(loCell s' b').2 := by
  obtain ⟨s',b',q,hq⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hq with he | hn
  · exact ⟨s',b',he⟩
  · rw [hf] at hn
    by_cases hs : hasTail s=true <;> simp [wrapped,hs,loKey,northLoKey] at hn

private theorem lo_position (w : Bool) :
    northShift (sourceStoreY w) (pos 7 1 0)=pos 7 1 0 := by
  cases w <;> rfl

private theorem lo_eq_of_shape (s s' : State) (b b' : Bool)
    (ht : hasTail s=hasTail s') (hn : (step s b).2=(step s' b').2) :
    (loCell s b).2=(loCell s' b').2 := by
  have htrigger := isTrigger_eq_of_next_eq s s' b b' hn
  simp only [loCell,oddLoRoleTile,lo_position,nativeLoTile,wrapNative,ht,hn,htrigger]

/-- LO input equality recovers wrapper parity and successor, exactly the
information needed by the patched tile. It does not recover the predecessor. -/
theorem lo_tile_unique (s s' : State) (b b' : Bool)
    (hf : (loCell s' b').2 xm=some (wrapped s (.north (.lo true (step s b).2 0)))) :
    (loCell s' b').2=(loCell s b).2 := by
  rw [lo_input] at hf
  by_cases hs : hasTail s=true <;> by_cases hs' : hasTail s'=true
  · have hn : (step s' b').2=(step s b).2 := by simpa [wrapped,hs,hs'] using hf
    exact lo_eq_of_shape s' s b' b (hs'.trans hs.symm) hn
  · simp [wrapped,hs,hs'] at hf
  · simp [wrapped,hs,hs'] at hf
  · have hn : (step s' b').2=(step s b).2 := by simpa [wrapped,hs,hs'] using hf
    have ht : hasTail s'=hasTail s := by simp [Bool.eq_false_iff.mpr hs',Bool.eq_false_iff.mpr hs]
    exact lo_eq_of_shape s' s b' b ht hn

/-- The final LO receiver is unique in the full typed odd station inventory. -/
theorem station_lo_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm=some (wrapped s (.north (.lo true (step s b).2 0)))) :
    t=(loCell s b).2 := by
  obtain ⟨s',b',rfl⟩ := station_lo_source s b t ht hf
  exact lo_tile_unique s s' b b' hf

private theorem lo_mem (s : State) (b : Bool) :
    (loCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(loCell s b).1,?_⟩
  have hm : loCell s b ∈ (shiftedLoTail true s b).map
      (fun (q,t) => (q,nativeLoTile true s b q t)) := by
    change loCell s b ∈ [loCell s b]
    simp
  simp only [stationPiece,nativePiece,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))

/-- The actual return-to-LO source port has its one canonical receiver. -/
theorem station_lo_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
      (some (wrapped s (.north (.lo true (step s b).2 0))))={(loCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_lo_unique s b t ht hf
  · rintro rfl
    exact ⟨lo_mem s b,lo_input s b⟩

end Tile.Construction.Prefix.ReturnLoReceiver
#print axioms Tile.Construction.Prefix.ReturnLoReceiver.station_lo_source

#print axioms Tile.Construction.Prefix.ReturnLoReceiver.lo_tile_unique
#print axioms Tile.Construction.Prefix.ReturnLoReceiver.station_lo_unique
#print axioms Tile.Construction.Prefix.ReturnLoReceiver.station_lo_fibre
