/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReturnLocalStep
public import Tile.Construction.Prefix.PathGeometry

@[expose] public section


/-!
# Actual odd post-LO seams

The ordinary station enters guide role0 directly. Tail stations traverse the
90-role marker before its guide-entrance output; the unique trigger traverses
the 534-role BACKWRITE before its backwriteResume output. The first guide
retains the native source patch, including its removed xm input on detours.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.PostLoRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.ReturnPath

/-- Final patched guide role, with its original source position. -/
def guideCell (s : State) (b : Bool) (i : Fin 63) :
    Position 3 × PhysicalTile 3 Label :=
  (let q := thisPoint i; pos q.1 q.2.1 q.2.2,patchedGuideRoleTile ((s,b),i))

/-- Actual marker role, installed only at tail stations by the source. -/
def markerCell (s : State) (b : Bool) (i : Fin 90) :
    Position 3 × PhysicalTile 3 Label :=
  (let q := markerPoint i; pos q.1 q.2.1 q.2.2,markerTile true (step s b).2 i)

/-- Actual BACKWRITE role; its source labels are independent of station state. -/
def backwriteCell (i : Fin 534) : Position 3 × PhysicalTile 3 Label :=
  (let q := Tile.Construction.Prefix.Backwrite.backwritePoint i; pos q.1 q.2.1 q.2.2,
    Tile.Construction.Prefix.Backwrite.backwriteTile i)

/-- Source membership of every final patched guide role. -/
theorem guide_mem (s : State) (b : Bool) (i : Fin 63) :
    (guideCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(guideCell s b i).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(_,guideTile true (step s b).2 i),?_,rfl⟩
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

/-- Source membership carries the actual tail producer condition. -/
theorem marker_mem (s : State) (b : Bool) (hs : hasTail s=true) (i : Fin 90) :
    (markerCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(markerCell s b i).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simp only [hs,ite_true]
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

/-- Source membership carries the actual trigger producer condition. -/
theorem backwrite_mem (s : State) (b : Bool) (hs : isTrigger s b=true) (i : Fin 534) :
    (backwriteCell i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(backwriteCell i).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simp only [hs,ite_true]
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

/-- The three real target positions of the first post-LO edge. -/
theorem entrance_positions (s : State) (b : Bool) :
    (guideCell s b 0).1=pos 8 1 0 ∧
    (markerCell s b 0).1=pos 7 1 (-1) ∧
    (backwriteCell 0).1=pos 7 1 (-1) := by
  exact ⟨rfl,rfl,rfl⟩

/-- The source patches select ordinary, tail, then trigger output in that order. -/
theorem lo_outputs (s : State) (b : Bool) :
    (loCell s b).2 xp=(if hasTail s || isTrigger s b then none
      else some (.guide true (step s b).2 .entrance)) ∧
    (loCell s b).2 zm=(if hasTail s then some (.markIn true (step s b).2)
      else if isTrigger s b then some .backwriteIn else none) := by
  cases hw : (step s b).1 <;>
    by_cases ht : hasTail s=true <;> by_cases hb : isTrigger s b=true <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,wrapNative,
        Tile.Construction.Prefix.StationShift.northShift,
      Tile.Construction.Prefix.Store.sourceStoreY,Tile.Construction.Prefix.Store.tile2,hw,ht,hb,xp,
          xm,zm,zp,pos]

/-- Guide role0 keeps only the entrance appropriate to its original station. -/
theorem guide_inputs (s : State) (b : Bool) :
    (guideCell s b 0).2 xm=(if hasTail s || isTrigger s b then none
      else some (.guide true (step s b).2 .entrance)) ∧
    (guideCell s b 0).2 zm=(if hasTail s then some (.guide true (step s b).2 .entrance)
      else if isTrigger s b then some .backwriteResume else none) := by
  have hp : thisPoint 0=(8,1,0) := rfl
  have hi : Tile.Construction.Prefix.NativeReturn.toward (8,1,0) (prevPoint 0)=xm := rfl
  have ho : Tile.Construction.Prefix.NativeReturn.toward (8,1,0) (nextPoint 0)=xp := rfl
  by_cases ht : hasTail s=true <;> by_cases hb : isTrigger s b=true <;>
    simp [guideCell,patchedGuideRoleTile,firstGuideTile,guideTile,hp,hi,ho,
      Tile.Construction.Prefix.Guide.incoming,ht,hb,xm,zm,xp,pos]

/-- Both downward detours receive the LO output from their upper face. -/
theorem detour_inputs (s : State) (b : Bool) :
    (markerCell s b 0).2 zp=some (.markIn true (step s b).2) ∧
    (backwriteCell 0).2 zp=some .backwriteIn := by
  exact ⟨rfl,rfl⟩

private theorem backwrite_last : Tile.Construction.Prefix.Backwrite.backwritePoint
    533=(8,1,-1) := by
  simp only [Tile.Construction.Prefix.Backwrite.backwritePoint,
    Tile.Construction.Prefix.Backwrite.backwritePoints,List.getElem_append,List.length_append,
    Tile.Construction.Prefix.Backwrite.part0_length,Tile.Construction.Prefix.Backwrite.part1_length,
    Tile.Construction.Prefix.Backwrite.part2_length,Tile.Construction.Prefix.Backwrite.part3_length,
    Tile.Construction.Prefix.Backwrite.part4_length,Tile.Construction.Prefix.Backwrite.part5_length,
    Tile.Construction.Prefix.Backwrite.part6_length,Tile.Construction.Prefix.Backwrite.part7_length]
  decide

private theorem backwrite_penultimate : Tile.Construction.Prefix.Backwrite.backwritePoint
    532=(8,1,-2) := by
  simp only [Tile.Construction.Prefix.Backwrite.backwritePoint,
    Tile.Construction.Prefix.Backwrite.backwritePoints,List.getElem_append,List.length_append,
    Tile.Construction.Prefix.Backwrite.part0_length,Tile.Construction.Prefix.Backwrite.part1_length,
    Tile.Construction.Prefix.Backwrite.part2_length,Tile.Construction.Prefix.Backwrite.part3_length,
    Tile.Construction.Prefix.Backwrite.part4_length,Tile.Construction.Prefix.Backwrite.part5_length,
    Tile.Construction.Prefix.Backwrite.part6_length,Tile.Construction.Prefix.Backwrite.part7_length]
  decide

/-- The marker resumes with guide entrance; BACKWRITE resumes with its own
private label. Both outputs point upward into the repaired guide role0. -/
theorem detour_outputs (s : State) (b : Bool) :
    (markerCell s b 89).2 zp=some (.guide true (step s b).2 .entrance) ∧
    (backwriteCell 533).2 zp=some .backwriteResume := by
  constructor
  · rfl
  · dsimp only [backwriteCell]
    simp only [Tile.Construction.Prefix.Backwrite.backwriteTile,
        Tile.Construction.Prefix.Backwrite.predecessor,
      Tile.Construction.Prefix.Backwrite.successor,Tile.Construction.Prefix.Backwrite.outgoing]
    simp [backwrite_last,backwrite_penultimate,Tile.Construction.Prefix.NativeReturn.toward,zp,zm,
        pos]



open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule
open Tile.Construction.Prefix.OddCoverage

/-- Only the two downward LO entrance namespaces; wrappers never create one. -/
def detourKey : Label → Option Bool
  | .markIn true _ => some false
  | .markEdge true _ _ => some false
  | .backwriteIn => some true
  | .backwriteEdge _ => some true
  | _ => none

def NoDetour (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind detourKey=none

private theorem downDown_none (l : Label) (_h : detourKey l=none) :
    detourKey (.downDown l)=none := rfl

private theorem wrap_noDetour (s : State) (t : PhysicalTile 3 Label) (h : NoDetour t) :
    NoDetour (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp only [ht,Option.map_none,Option.map_some,Option.bind_none,
                          Option.bind_some] <;> rfl
  · exact h d

private theorem rawReader_noDetour (s : State) (b : Bool) (r : Role) :
    NoDetour (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem reader_noDetour (s : State) (b : Bool) (r : Role) :
    NoDetour (readerTile true s b r) := by
  intro d
  have hr := rawReader_noDetour s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind detourKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

private theorem rawStore_noDetour (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoDetour (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp only [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,Bool.true_eq,↓reduceIte,tile2] <;> split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i => dsimp only [rawStoreRoleCell,northRunTile,tile2]; split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
          oddTerminal,List.getElem_cons_zero,List.getElem_cons_succ,tile2] <;>
        dsimp <;> simp only [tile2] <;> split_ifs <;> rfl

private theorem shiftedStore_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDetour t) : NoDetour (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDetour t) : NoDetour (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noDetour s t h d

theorem store_source_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoDetour (nativeStoreTile true s b q t) := by
  apply nativeStore_noDetour
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoDetour t0 := by simpa only [ha] using rawStore_noDetour s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noDetour s b q0 t0 ht
  · cases hm
    exact shiftedStore_noDetour s b q0 t0 ht

theorem double_noDetour (s : State) (b : Bool) (i : Fin 30) :
    NoDetour (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem guide_noDetour (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoDetour (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noDetour (s : State) (b : Bool) : NoDetour (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

private theorem return_path_noDetour (s : State) (b : Bool) (i : PathIndex s b) :
    NoDetour (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturn_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDetour t) :
    NoDetour (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noDetour s t h d

theorem return_source_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoDetour (nativeReturnTile true s b q t) := by
  apply nativeReturn_noDetour
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noDetour s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noDetour s b i

private theorem lo_noDetour_zp (s : State) (b : Bool) :
    ((loCell s b).2 zp).bind detourKey=none := by
  cases hw : (step s b).1 <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,northShift,sourceStoreY,hw,pos,zp]

private theorem native_noDetour_zp (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (t zp).bind detourKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noDetour s b r zp
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noDetour s b q0 t0 hm zp
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noDetour s b i zp
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noDetour s b q0 t0 hm zp
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noDetour_zp s b

private theorem marker_detour_receiver (s : State) (i : Fin 90) (l : Label)
    (hl : ∃ next,l=.markIn true next) (h : markerTile true s i zp=some l) :
    i=0 ∧ l=.markIn true s := by
  obtain ⟨next,rfl⟩ := hl
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h with hi
    · exact ⟨Fin.ext hi,by cases h; rfl⟩
    · cases h
  · unfold markerOutgoing at h
    split_ifs at h <;> cases h

private theorem marker_not_backwrite (s : State) (i : Fin 90) :
    markerTile true s i zp≠some .backwriteIn := by
  intro h
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h <;> cases h
  · unfold markerOutgoing at h
    split_ifs at h <;> cases h

private theorem backwrite_detour_receiver (i : Fin 534) (l : Label)
    (hl : l=.backwriteIn) (h : Tile.Construction.Prefix.Backwrite.backwriteTile i zp=some l) :
    i=0 ∧ l=.backwriteIn := by
  subst l
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h with hi
    · exact ⟨Fin.ext hi,rfl⟩
    · cases h
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h <;> cases h

private theorem backwrite_not_marker (next : State) (i : Fin 534) :
    Tile.Construction.Prefix.Backwrite.backwriteTile i zp≠some (.markIn true next) := by
  intro h
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h <;> cases h

theorem station_detour_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock) (l : Label)
    (hk : detourKey l≠none) (h : t zp=some l) :
    (∃ s b i,t=markerTile true (step s b).2 i) ∨
      ∃ i,t=Tile.Construction.Prefix.Backwrite.backwriteTile i := by
  have hn : (t zp).bind detourKey≠none := by simpa only [h,Option.bind_some] using hk
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noDetour_zp s b q t ht))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inl ⟨s,b,i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inr ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact False.elim (hn (guide_noDetour s b _ i zp))
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (fork_noDetour s b zp))

/-- The downward tail entrance has exactly its actual marker role0 as receiver
in the full typed odd station stock, with the real tail producer premise. -/
theorem marker_entry_fibre (s : State) (b : Bool) (hs : hasTail s=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp (some (.markIn true (step s b).2))=
      {(markerCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    have hk : detourKey (.markIn true (step s b).2)≠none := by intro h; cases h
    rcases station_detour_source t ht _ hk h with ⟨s',b',i,he⟩ | ⟨i,he⟩
    · rw [he] at h
      obtain ⟨hi,hl⟩ := marker_detour_receiver _ i _ ⟨_,rfl⟩ h
      have hn : (step s b).2=(step s' b').2 := by injection hl
      simpa only [hi,markerCell,hn] using he
    · rw [he] at h
      exact False.elim (backwrite_not_marker _ i h)
  · intro he
    subst t
    exact ⟨marker_mem s b hs 0,(detour_inputs s b).1⟩

/-- The trigger entrance receives exactly BACKWRITE role0 in the full typed
odd station stock. Its presence is proved from the supplied source trigger. -/
theorem backwrite_entry_fibre (s : State) (b : Bool) (hs : isTrigger s b=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp (some .backwriteIn)=
      {(backwriteCell 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    have hk : detourKey .backwriteIn≠none := by intro h; cases h
    rcases station_detour_source t ht _ hk h with ⟨s',b',i,he⟩ | ⟨i,he⟩
    · rw [he] at h
      exact False.elim (marker_not_backwrite _ i h)
    · rw [he] at h
      obtain ⟨hi,hl⟩ := backwrite_detour_receiver i _ (by rfl) h
      simpa only [hi,backwriteCell] using he
  · intro he
    subst t
    exact ⟨backwrite_mem s b hs 0,(detour_inputs s b).2⟩

open Tile.Construction.Prefix.DoubleSchedule Tile.Construction.Prefix.ReturnOrder

/-- Occupancy immediately before the patched LO endpoint moves: the exact
store prefix, optional double prefix, and all preceding native-return cells. -/
def postLoOccupied (b final w tail : Bool) : Finset (Position 3) :=
  occupied (if tail then doubleOccupied b final w 30 else doubleBase b final w)
    w (Count w-1)

/-! The shared source-segment geometry supplies freshness for every detour
role, relative to the actual pre-LO inventory and its own strict source prefix. -/

open Tile.Construction.Prefix.PathGeometry

private theorem source_point_of_pos_eq {q r : Tile.Construction.Prefix.NativeReturn.Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

private theorem marker_position_injective (s : State) (b : Bool) :
    Function.Injective (fun i : Fin 90 => (markerCell s b i).1) := by
  intro i j he
  have hp : markerPoint i = markerPoint j := source_point_of_pos_eq he
  exact Fin.ext (markerPoints_nodup.getElem_inj_iff.mp hp)

private theorem backwrite_position_injective :
    Function.Injective (fun i : Fin 534 => (backwriteCell i).1) := by
  intro i j he
  have hp : Tile.Construction.Prefix.Backwrite.backwritePoint i =
      Tile.Construction.Prefix.Backwrite.backwritePoint j := source_point_of_pos_eq he
  exact Fin.ext (backwritePoints_nodup.getElem_inj_iff.mp hp)

/-- Every marker source role avoids the actual incoming tail-station inventory,
including its double path. The source interval proof separates that rectangle. -/
theorem marker_fresh_from_postLo (s : State) (b final : Bool) (i : Fin 90) :
    (markerCell s b i).1 ∉ postLoOccupied b final (step s b).1 true := by
  have hm : markerPoint i ∈ markerPoints := List.getElem_mem _
  have hz := marker_z_neg _ hm
  have hr := marker_avoids_double_rectangle _ hm
  intro hin
  rcases Finset.mem_union.mp hin with hin | hin
  · change (markerCell s b i).1 ∈ doubleOccupied b final (step s b).1 30 at hin
    rcases Finset.mem_union.mp hin with hin | hin
    · have hn := doubleBase_nonneg b final (step s b).1 _ hin
      change 0 ≤ (markerPoint i).2.2 at hn
      omega
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hin
      have hp : doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j =
          markerPoint i := source_point_of_pos_eq he
      have hd := doublePoints_rectangle
        (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1)
        (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j)
            (List.getElem_mem _)
      change 2 ≤ (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).1 ∧
        (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).1 ≤ 4 ∧
        -14 ≤ (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).2.2 ∧
        (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).2.2 ≤
            -1 at hd
      rw [hp] at hd
      rcases hr with hr | hr | hr | hr <;> omega
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hin
    have hn := (point_bounds (step s b).1 j).2.2
    rw [he] at hn
    change 0 ≤ (markerPoint i).2.2 at hn
    omega

/-- Every BACKWRITE source role avoids the actual no-tail incoming inventory.
The trigger producer supplies this branch before the detour is installed. -/
theorem backwrite_fresh_from_postLo (b final w : Bool) (i : Fin 534) :
    (backwriteCell i).1 ∉ postLoOccupied b final w false := by
  have hm : Tile.Construction.Prefix.Backwrite.backwritePoint i ∈
      Tile.Construction.Prefix.Backwrite.backwritePoints :=
    List.getElem_mem _
  have hz := backwrite_z_neg _ hm
  intro hin
  rcases Finset.mem_union.mp hin with hin | hin
  · change (backwriteCell i).1 ∈ doubleBase b final w at hin
    have hn := doubleBase_nonneg b final w _ hin
    change 0 ≤ (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2 at hn
    omega
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hin
    have hn := (point_bounds w j).2.2
    rw [he] at hn
    change 0 ≤ (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2 at hn
    omega

/-- A marker role is fresh after LO and every earlier marker role have been
inserted into the actual tail-station occupied prefix. -/
theorem marker_occupied_prefix_fresh (s : State) (b final : Bool) (i : Fin 90) :
    (markerCell s b i).1 ∉
      insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true) ∪
        ((Finset.univ.filter (fun j : Fin 90 => j.val < i.val)).image
          (fun j => (markerCell s b j).1)) := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_insert.mp hm with he | hm
    · have hz := marker_z_neg (markerPoint i) (List.getElem_mem _)
      have he := congr_fun he 2
      change (markerPoint i).2.2 = 0 at he
      omega
    · exact marker_fresh_from_postLo s b final i hm
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hij := marker_position_injective s b he
    have hj := (Finset.mem_filter.mp hj).2
    subst j
    omega

/-- A BACKWRITE role is fresh after LO and every earlier BACKWRITE role have
been inserted into the actual no-tail occupied prefix. -/
theorem backwrite_occupied_prefix_fresh (b final w : Bool) (i : Fin 534) :
    (backwriteCell i).1 ∉
      insert (pos 7 1 0) (postLoOccupied b final w false) ∪
        ((Finset.univ.filter (fun j : Fin 534 => j.val < i.val)).image
          (fun j => (backwriteCell j).1)) := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_insert.mp hm with he | hm
    · have hz := backwrite_z_neg (Tile.Construction.Prefix.Backwrite.backwritePoint i)
        (List.getElem_mem _)
      have he := congr_fun he 2
      change (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2 = 0 at he
      omega
    · exact backwrite_fresh_from_postLo b final w i hm
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hij := backwrite_position_injective he
    have hj := (Finset.mem_filter.mp hj).2
    subst j
    omega

private theorem double_x_le_four (w : Bool) : ∀ i : Fin 30,
    Tile.Construction.Prefix.DoubleSchedule.doublePos w i 0≤4 := by
  cases w <;> decide

private theorem postLoBase_x (b final w tail : Bool) (q : Position 3)
    (h : q ∈ if tail then doubleOccupied b final w 30 else doubleBase b final w) :
    q 0≤4 ∨ q 0=31 := by
  split_ifs at h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Tile.Construction.Prefix.ReturnSchedule.doubleBase_before b final w q h with h | h
      · left; omega
      · exact Or.inr h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Or.inl (double_x_le_four w i)
  · rcases Tile.Construction.Prefix.ReturnSchedule.doubleBase_before b final w q h with h | h
    · left; omega
    · exact Or.inr h

private theorem guide_fresh (b final w tail : Bool) :
    pos 8 1 0 ∉ postLoOccupied b final w tail := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hb := postLoBase_x b final w tail _ h
    change (8 : Int)≤4 ∨ 8=31 at hb
    omega
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hx := (point_bounds w i).2.1
    rw [he] at hx
    change (8 : Int)≤7 at hx
    omega

private theorem lo_parent_occupied (b final w tail : Bool) :
    pos 6 1 0 ∈ postLoOccupied b final w tail := by
  have hc : 2≤Count w := by cases w <;> decide
  let i : Fin (Count w) := ⟨Count w-2,by omega⟩
  have hp : point w i=pos 6 1 0 := by cases w <;> rfl
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨i,?_,hp⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change Count w-2<Count w-1
  omega

private theorem lo_cell_position (s : State) (b : Bool) :
    (loCell s b).1=pos 7 1 0 := by
  cases hw : (step s b).1 <;> simp [loCell,northShift,sourceStoreY,hw,pos]

private theorem lo_detour_other (s : State) (b : Bool)
    (hs : hasTail s=true ∨ isTrigger s b=true) (d : Direction 3) (hx : d≠xm) (hz : d≠zm) :
    (loCell s b).2 d=none := by
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp_all [loCell,oddLoRoleTile,nativeLoTile,northShift,sourceStoreY,wrapNative,tile2,
      xp,xm,ym,yp,zm,zp,pos]

/-- Actual tail LO-to-marker LocalStep, with freshness and blocked input
proved from the concrete store/double/return source prefix. -/
theorem marker_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : 0<S.glue.strength (.markIn true (step s b).2)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s))
      ⟨loCell s b,zm,markerCell s b 0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [lo_cell_position,(entrance_positions s b).2.1]
    change nbr (pos 7 1 0) zm=pos 7 1 (-1)
    decide
  · simpa only [hs] using marker_fresh_from_postLo s b final 0
  · change indexedIncoming S _ (loCell s b).2 zm=_
    have ho : (loCell s b).2 zm=some (.markIn true (step s b).2) := by
      simpa only [hs,ite_true] using (lo_outputs s b).2
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (zm.opposite,some (.markIn true (step s b).2))=
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp
            (some (.markIn true (step s b).2)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
      rfl
    rw [hi,marker_entry_fibre s b hs]
  · intro d hd
    by_cases hx : d=xm
    · left
      rw [hx,lo_cell_position]
      have hn : nbr (pos 7 1 0) xm=pos 6 1 0 := by decide
      rw [hn]
      exact lo_parent_occupied b final _ _
    · right
      change indexedIncoming S _ (loCell s b).2 d=∅
      rw [indexedIncoming,lo_detour_other s b (Or.inl hs) d hx hd]

private theorem trigger_not_tail (s : State) (b : Bool) (hs : isTrigger s b=true) :
    hasTail s=false := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hs
  simp only [hasTail,hp]
  rfl

/-- Actual trigger LO-to-BACKWRITE LocalStep, with its occupied return parent
and fresh source target proved from the exact preceding source prefix. -/
theorem backwrite_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b=true)
    (hstrength : 0<S.glue.strength .backwriteIn) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s))
      ⟨loCell s b,zm,backwriteCell 0⟩ := by
  have ht := trigger_not_tail s b hs
  refine ⟨?_,?_,?_,?_⟩
  · rw [lo_cell_position,(entrance_positions s b).2.2]
    change nbr (pos 7 1 0) zm=pos 7 1 (-1)
    decide
  · simpa only [ht] using backwrite_fresh_from_postLo b final (step s b).1 0
  · change indexedIncoming S _ (loCell s b).2 zm=_
    have ho : (loCell s b).2 zm=some .backwriteIn := by
      simpa only [ht,hs,Bool.false_eq_true,ite_false,ite_true] using (lo_outputs s b).2
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (zm.opposite,some .backwriteIn)=
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp (some .backwriteIn) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
      rfl
    rw [hi,backwrite_entry_fibre s b hs]
  · intro d hd
    by_cases hx : d=xm
    · left
      rw [hx,lo_cell_position]
      have hn : nbr (pos 7 1 0) xm=pos 6 1 0 := by decide
      rw [hn]
      exact lo_parent_occupied b final _ _
    · right
      change indexedIncoming S _ (loCell s b).2 d=∅
      rw [indexedIncoming,lo_detour_other s b (Or.inr hs) d hx hd]

/-- The two labels accepted by the repaired first guide, excluding internal edges. -/
private def guideEntryKey : Label → Option Bool
  | .guide true _ .entrance => some false
  | .backwriteResume => some true
  | _ => none

private def NoGuideEntry (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind guideEntryKey=none

private theorem guide_downDown_none (l : Label) (_h : guideEntryKey l=none) :
    guideEntryKey (.downDown l)=none := rfl

private theorem wrap_noGuideEntry (s : State) (t : PhysicalTile 3 Label) (h : NoGuideEntry t) :
    NoGuideEntry (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp only [ht,Option.map_none,Option.map_some,Option.bind_none,
                          Option.bind_some] <;> rfl
  · exact h d

private theorem rawReader_noGuideEntry (s : State) (b : Bool) (r : Role) :
    NoGuideEntry (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem reader_noGuideEntry (s : State) (b : Bool) (r : Role) :
    NoGuideEntry (readerTile true s b r) := by
  intro d
  have hr := rawReader_noGuideEntry s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind guideEntryKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using guide_downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

private theorem rawStore_noGuideEntry (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoGuideEntry (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp only [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,Bool.true_eq,↓reduceIte,tile2] <;> split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i => dsimp only [rawStoreRoleCell,northRunTile,tile2]; split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
          oddTerminal,List.getElem_cons_zero,List.getElem_cons_succ,tile2] <;>
        dsimp <;> simp only [tile2] <;> split_ifs <;> rfl

private theorem shiftedStore_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoGuideEntry t) : NoGuideEntry
        (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoGuideEntry t) : NoGuideEntry
        (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noGuideEntry s t h d

private theorem store_source_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoGuideEntry (nativeStoreTile true s b q t) := by
  apply nativeStore_noGuideEntry
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoGuideEntry t0 := by simpa only [ha] using rawStore_noGuideEntry s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noGuideEntry s b q0 t0 ht
  · cases hm
    exact shiftedStore_noGuideEntry s b q0 t0 ht

private theorem double_noGuideEntry (s : State) (b : Bool) (i : Fin 30) :
    NoGuideEntry (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem fork_noGuideEntry (s : State) (b : Bool) : NoGuideEntry (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

private theorem return_path_noGuideEntry (s : State) (b : Bool) (i : PathIndex s b) :
    NoGuideEntry (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturn_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoGuideEntry t) :
    NoGuideEntry (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noGuideEntry s t h d

private theorem return_source_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoGuideEntry (nativeReturnTile true s b q t) := by
  apply nativeReturn_noGuideEntry
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noGuideEntry s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noGuideEntry s b i

private theorem marker_noGuideEntry_face (s : State) (i : Fin 90) (d : Direction 3)
    (hd : d=xm ∨ d=zm) : (markerTile true s i d).bind guideEntryKey=none := by
  unfold markerTile
  split_ifs with hin hout
  · unfold markerIncoming
    split_ifs <;> rfl
  · unfold markerOutgoing
    split_ifs with hi
    · rfl
    · have he : i=89 := Fin.ext (by have := i.isLt; omega)
      subst i
      have ho : toward (markerPoint 89) (markerNext 89)=zp := rfl
      rw [ho] at hout
      rcases hd with rfl | rfl <;> simp [xm,zm,zp] at hout
  · rfl

private theorem backwrite_noGuideEntry_face (i : Fin 534) (d : Direction 3)
    (hd : d=xm ∨ d=zm) : (Tile.Construction.Prefix.Backwrite.backwriteTile i d).bind
        guideEntryKey=none := by
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
  split_ifs with hin hout
  · unfold Tile.Construction.Prefix.Backwrite.incoming
    split_ifs <;> rfl
  · unfold Tile.Construction.Prefix.Backwrite.outgoing
    split_ifs with hi
    · rfl
    · have he : i=533 := Fin.ext (by have := i.isLt; omega)
      subst i
      have ho : toward (Tile.Construction.Prefix.Backwrite.backwritePoint 533)
          (Tile.Construction.Prefix.Backwrite.successor 533)=zp := by
        simp [Tile.Construction.Prefix.Backwrite.successor,backwrite_last,toward,zp]
      rw [ho] at hout
      rcases hd with rfl | rfl <;> simp [xm,zm,zp] at hout
  · rfl

private theorem lo_noGuideEntry_face (s : State) (b : Bool) (d : Direction 3)
    (hd : d=xm ∨ d=zm) : ((loCell s b).2 d).bind guideEntryKey=none := by
  rcases hd with rfl | rfl
  · rw [Tile.Construction.Prefix.ReturnFaces.lo_input]
    unfold Tile.Construction.Prefix.ReturnFaces.wrapped
    split_ifs <;> rfl
  · rw [(lo_outputs s b).2]
    split_ifs <;> rfl

private theorem native_noGuideEntry_face (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) (d : Direction 3)
        (hd : d=xm ∨ d=zm) :
    (t d).bind guideEntryKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noGuideEntry s b r d
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noGuideEntry s b q0 t0 hm d
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noGuideEntry s b i d
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noGuideEntry s b q0 t0 hm d
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noGuideEntry_face s b d hd


private theorem guide_first_position : ∀ i : Fin 63,
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2=pos 8 1 0 → i=0 := by
  decide

private theorem guide_nonzero_noEntry (s : State) (b : Bool) (i : Fin 63) (hi : i≠0) :
    NoGuideEntry (guideCell s b i).2 := by
  intro d
  have hq : pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2≠pos 8 1 0 := by
    intro h
    exact hi (guide_first_position i h)
  have hn : i.val≠0 := by intro h; exact hi (Fin.ext h)
  simp only [guideCell,patchedGuideRoleTile,firstGuideTile,hq,false_and,↓reduceIte]
  unfold guideTile Tile.Construction.Prefix.Guide.incoming Tile.Construction.Prefix.Guide.outgoing
  split_ifs <;> first | rfl | contradiction

/-- Only the actual repaired first-guide source role can receive an entrance
or BACKWRITE resume on xm/zm in the complete typed station inventory. -/
theorem station_guide_entry_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock) (l : Label)
    (hk : l=.backwriteResume ∨ ∃ next,l=.guide true next .entrance)
    (d : Direction 3) (hd : d=xm ∨ d=zm) (h : t d=some l) :
    ∃ s b,t=(guideCell s b 0).2 := by
  have hkey : guideEntryKey l≠none := by
    rcases hk with rfl | ⟨next,rfl⟩ <;> intro hf <;> cases hf
  have hn : (t d).bind guideEntryKey≠none := by simpa only [h,Option.bind_some] using hkey
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noGuideEntry_face s b q t ht d hd))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (marker_noGuideEntry_face _ i d hd))
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (backwrite_noGuideEntry_face i d hd))
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    have hz : i=0 := by
      by_contra hz
      exact hn (guide_nonzero_noEntry s b i hz d)
    subst i
    exact ⟨s,b,rfl⟩
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (fork_noGuideEntry s b d))

private theorem guide_eq_of_shape (s s' : State) (b b' : Bool)
    (ht : hasTail s=hasTail s') (hn : (step s b).2=(step s' b').2) :
    (guideCell s b 0).2=(guideCell s' b' 0).2 := by
  have htrigger := Tile.Construction.Prefix.ReturnLoTransition.isTrigger_eq_of_next_eq s s' b b' hn
  simp only [guideCell,patchedGuideRoleTile,firstGuideTile,guideTile,ht,hn,htrigger]

/-- Ordinary stations receive guide entrance on xm; detour-patched first
roles have that face removed and cannot be additional receivers. -/
theorem ordinary_guide_entry_fibre (s : State) (b : Bool)
    (hs : hasTail s=false) (hb : isTrigger s b=false) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
        (some (.guide true (step s b).2 .entrance))=
      {(guideCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨s',b',he⟩ := station_guide_entry_source t ht _ (Or.inr ⟨_,rfl⟩) xm (Or.inl rfl) h
    rw [he,(guide_inputs s' b').1] at h
    by_cases hm : (hasTail s' || isTrigger s' b')=true
    · rw [if_pos hm] at h
      cases h
    · rw [if_neg hm] at h
      have hf : hasTail s'=false := Bool.eq_false_iff.mpr (by
        intro hh
        exact hm (by simp only [hh,Bool.true_or]))
      have hn : (step s' b').2=(step s b).2 := by
        have hl := Option.some.inj h
        injection hl
      exact he.trans (guide_eq_of_shape s' s b' b (hf.trans hs.symm) hn)
  · intro he
    subst t
    refine ⟨guide_mem s b 0,?_⟩
    simpa only [hs,hb,Bool.false_or,Bool.false_eq_true,ite_false] using (guide_inputs s b).1

/-- Tail stations alone receive guide entrance on zm after marker role89.
The source last-marker output on zp is excluded directionally. -/
theorem tail_guide_entry_fibre (s : State) (b : Bool) (hs : hasTail s=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm
        (some (.guide true (step s b).2 .entrance))=
      {(guideCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨s',b',he⟩ := station_guide_entry_source t ht _ (Or.inr ⟨_,rfl⟩) zm (Or.inr rfl) h
    rw [he,(guide_inputs s' b').2] at h
    by_cases hh : hasTail s'=true
    · rw [if_pos hh] at h
      have hn : (step s' b').2=(step s b).2 := by
        have hl := Option.some.inj h
        injection hl
      exact he.trans (guide_eq_of_shape s' s b' b (hh.trans hs.symm) hn)
    · rw [if_neg hh] at h
      split_ifs at h <;> cases h
  · intro he
    subst t
    refine ⟨guide_mem s b 0,?_⟩
    simpa only [hs,ite_true] using (guide_inputs s b).2

/-- The state-free BACKWRITE resume still has one physical receiver: every
source trigger has the same successor, and the tail patch is excluded by its face. -/
theorem trigger_guide_entry_fibre (s : State) (b : Bool) (hs : isTrigger s b=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm (some .backwriteResume)=
      {(guideCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨s',b',he⟩ := station_guide_entry_source t ht _ (Or.inl rfl) zm (Or.inr rfl) h
    rw [he,(guide_inputs s' b').2] at h
    by_cases hh : hasTail s'=true
    · rw [if_pos hh] at h
      cases h
    · rw [if_neg hh] at h
      by_cases hb' : isTrigger s' b'=true
      · have hn : (step s' b').2=(step s b).2 :=
          (Tile.Construction.Prefix.ReturnLoTransition.trigger_next_entry s' b' hb').trans
            (Tile.Construction.Prefix.ReturnLoTransition.trigger_next_entry s b hs).symm
        exact he.trans (guide_eq_of_shape s' s b' b
          ((Bool.eq_false_iff.mpr hh).trans (trigger_not_tail s b hs).symm) hn)
      · rw [if_neg hb'] at h
        cases h
  · intro he
    subst t
    refine ⟨guide_mem s b 0,?_⟩
    simpa only [trigger_not_tail s b hs,hs,Bool.false_eq_true,ite_false,ite_true] using
      (guide_inputs s b).2

private theorem lo_ordinary_other (s : State) (b : Bool)
    (hs : hasTail s=false) (hb : isTrigger s b=false)
    (d : Direction 3) (hx : d≠xm) (hp : d≠xp) : (loCell s b).2 d=none := by
  cases hw : (step s b).1 <;> rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp_all [loCell,oddLoRoleTile,nativeLoTile,northShift,sourceStoreY,wrapNative,tile2,
      xp,xm,ym,yp,zm,zp,pos]

/-- The ordinary LO-to-guide LocalStep uses the exact completed return prefix. -/
theorem ordinary_guide_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=false) (hb : isTrigger s b=false)
    (hstrength : 0<S.glue.strength (.guide true (step s b).2 .entrance)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s))
      ⟨loCell s b,xp,guideCell s b 0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [lo_cell_position,(entrance_positions s b).1]
    change nbr (pos 7 1 0) xp=pos 8 1 0
    decide
  · rw [(entrance_positions s b).1]
    exact guide_fresh b final _ _
  · change indexedIncoming S _ (loCell s b).2 xp=_
    have ho : (loCell s b).2 xp=some (.guide true (step s b).2 .entrance) := by
      simpa only [hs,hb,Bool.false_or,Bool.false_eq_true,ite_false] using (lo_outputs s b).1
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (xp.opposite,
        some (.guide true (step s b).2 .entrance))=
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
            (some (.guide true (step s b).2 .entrance)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
      rfl
    rw [hi,ordinary_guide_entry_fibre s b hs hb]
  · intro d hd
    by_cases hx : d=xm
    · left
      rw [hx,lo_cell_position]
      have hn : nbr (pos 7 1 0) xm=pos 6 1 0 := by decide
      rw [hn]
      exact lo_parent_occupied b final _ _
    · right
      change indexedIncoming S _ (loCell s b).2 d=∅
      rw [indexedIncoming,lo_ordinary_other s b hs hb d hx hd]


open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.DoubleComposition
open Tile.Construction.Prefix.ReturnLocalStep

/-- The next actual source cell after patched LO, in source patch priority. -/
def postLoNext (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  if hasTail s then markerCell s b 0 else if isTrigger s b then backwriteCell 0 else guideCell s b 0

private theorem selected_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0<S.glue.strength l) :
    ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,postLoNext s b⟩ := by
  by_cases hs : hasTail s=true
  · simpa only [postLoNext,hs,ite_true] using
      (show ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
        (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,markerCell s b 0⟩ from
        ⟨zm,marker_entry_localStep S hstock s b final hs (hstrength _)⟩)
  · by_cases hb : isTrigger s b=true
    · simpa only [postLoNext,hs,hb,Bool.false_eq_true,ite_false,ite_true] using
        (show ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
          (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,backwriteCell 0⟩ from
          ⟨zm,backwrite_entry_localStep S hstock s b final hb (hstrength _)⟩)
    · simpa only [postLoNext,hs,hb,Bool.false_eq_true,ite_false] using
        (show ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
          (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,guideCell s b 0⟩ from
          ⟨xp,ordinary_guide_entry_localStep S hstock s b final
            (Bool.eq_false_iff.mpr hs) (Bool.eq_false_iff.mpr hb) (hstrength _)⟩)

private theorem native_last (s : State) (b : Bool) :
    move s b (Fin.last ((returnPoints true (step s b).1).length+1))=loCell s b := by
  have hc : crossing (step s b).1<(returnPoints true (step s b).1).length := by
    cases hw : (step s b).1 <;> decide
  dsimp only [move,ordered,Fin.last]
  split_ifs <;> first | rfl | omega


private theorem native_split_last (s : State) (b : Bool) :
    List.ofFn (move s b)=
      List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) => move s b i.castSucc) ++
        [loCell s b] := by
  rw [List.ofFn_succ']
  simp only [native_last,List.concat_eq_append]

private theorem native_prefix_fold (s : State) (b : Bool) (base : Finset (Position 3)) :
    (List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) =>
        move s b i.castSucc)).foldl
      (fun o m => insert m.1 o) base=occupied base (step s b).1 (Count (step s b).1-1) := by
  have hf := fold_ofFn ((returnPoints true (step s b).1).length+1)
    (fun i => move s b i.castSucc) (occupied base (step s b).1) (by
      intro j hj
      have hj' : j<Count (step s b).1 := by dsimp only [Count]; omega
      have hi : (⟨j,hj⟩ : Fin ((returnPoints true (step s b).1).length+1)).castSucc=
          (⟨j,hj'⟩ : Fin (Count (step s b).1)) := Fin.ext rfl
      simpa only [move_position,hi] using occupied_succ base (step s b).1 j hj')
  simpa [occupied,Count] using hf

private theorem double_fold (s : State) (b final : Bool) :
    (List.ofFn (doubleCell s b)).foldl (fun o m => insert m.1 o)
      (doubleBase b final (step s b).1)=doubleOccupied b final (step s b).1 30 := by
  have hf := fold_ofFn 30 (doubleCell s b) (doubleOccupied b final (step s b).1) (by
    intro j hj
    exact doubleOccupied_succ b final (step s b).1 j hj)
  simpa [doubleOccupied] using hf

/-- The actual store/optional-double/return route now crosses its patched LO
endpoint into the selected ordinary guide, tail marker, or trigger BACKWRITE.
No detour-interior route is claimed by this one-edge extension. -/
theorem store_return_postLo_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0<S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      ((storePrefix s b ++ terminalCell s b .returnPort ::
        ((if hasTail s then List.ofFn (doubleCell s b) else []) ++ List.ofFn (move s b))) ++
          [postLoNext s b]) := by
  let pre := storePrefix s b ++ terminalCell s b .returnPort ::
    ((if hasTail s then List.ofFn (doubleCell s b) else []) ++
      List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) => move s b i.castSucc))
  have hr := store_return_routeOK S hstock s b final hstrength
  rw [native_split_last] at hr ⊢
  have hshape : storePrefix s b ++ terminalCell s b .returnPort ::
      ((if hasTail s then List.ofFn (doubleCell s b) else []) ++
        (List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) =>
            move s b i.castSucc) ++
          [loCell s b]))=pre ++ [loCell s b] := by
    simp only [pre,List.append_assoc,List.cons_append]
  rw [hshape] at hr ⊢
  rw [List.append_assoc]
  apply route_join S (canonicalIndex S.tileSet) pre [postLoNext s b] (loCell s b) _ hr
  have hf : pre.foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final))=
        postLoOccupied b final (step s b).1 (hasTail s) := by
    simp only [pre,List.foldl_append,List.foldl_cons,storePrefix_occupied,terminal_position]
    change (List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) =>
        move s b i.castSucc)).foldl
      (fun o m => insert m.1 o)
      ((if hasTail s then List.ofFn (doubleCell s b) else []).foldl
        (fun o m => insert m.1 o) (doubleBase b final (step s b).1))=_
    by_cases hs : hasTail s=true
    · simp only [hs,ite_true,double_fold,native_prefix_fold,postLoOccupied]
    · simp only [hs,Bool.false_eq_true,ite_false,List.foldl_nil,native_prefix_fold,postLoOccupied]
  rw [hf]
  exact ⟨selected_entry_localStep S hstock s b final hstrength,True.intro⟩

end Tile.Construction.Prefix.PostLoRoute
#print axioms Tile.Construction.Prefix.PostLoRoute.guide_mem
#print axioms Tile.Construction.Prefix.PostLoRoute.marker_mem
#print axioms Tile.Construction.Prefix.PostLoRoute.backwrite_mem
#print axioms Tile.Construction.Prefix.PostLoRoute.lo_outputs

#print axioms Tile.Construction.Prefix.PostLoRoute.guide_inputs
#print axioms Tile.Construction.Prefix.PostLoRoute.detour_inputs
#print axioms Tile.Construction.Prefix.PostLoRoute.detour_outputs

#print axioms Tile.Construction.Prefix.PostLoRoute.marker_entry_fibre
#print axioms Tile.Construction.Prefix.PostLoRoute.backwrite_entry_fibre

#print axioms Tile.Construction.Prefix.PostLoRoute.marker_entry_localStep

#print axioms Tile.Construction.Prefix.PostLoRoute.backwrite_entry_localStep

#print axioms Tile.Construction.Prefix.PostLoRoute.station_guide_entry_source

#print axioms Tile.Construction.Prefix.PostLoRoute.ordinary_guide_entry_fibre
#print axioms Tile.Construction.Prefix.PostLoRoute.tail_guide_entry_fibre
#print axioms Tile.Construction.Prefix.PostLoRoute.trigger_guide_entry_fibre

#print axioms Tile.Construction.Prefix.PostLoRoute.ordinary_guide_entry_localStep

#print axioms Tile.Construction.Prefix.PostLoRoute.store_return_postLo_routeOK

#print axioms Tile.Construction.Prefix.PostLoRoute.marker_fresh_from_postLo

#print axioms Tile.Construction.Prefix.PostLoRoute.backwrite_fresh_from_postLo

#print axioms Tile.Construction.Prefix.PostLoRoute.marker_occupied_prefix_fresh

#print axioms Tile.Construction.Prefix.PostLoRoute.backwrite_occupied_prefix_fresh

#print axioms Tile.Construction.Prefix.DoubleSchedule.doubleBase_nonneg
