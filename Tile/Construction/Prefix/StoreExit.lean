/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StoreComposition

@[expose] public section


/-! The two actual continuations from the native odd store endpoint. Tail
stations go down into doublePiece; ordinary stations go east into returnPiece.
The branch predicate is the source's hasTail, not a caller-selected route. -/

set_option autoImplicit false
namespace Tile.Construction.Prefix.StoreExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage
open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

inductive ExitKind where
  | tail | direct
  deriving DecidableEq

def exitHasTail : ExitKind → Bool
  | .tail => true | .direct => false

def exitOut : ExitKind → Direction 3
  | .tail => zm | .direct => xp

def exitFace : ExitKind → Direction 3
  | .tail => zp | .direct => xm

def exitPort (s : State) (b : Bool) : ExitKind → Label
  | .tail => .doubleIn true s b
  | .direct => .north (.returnPath (transition true s b) 0)

theorem return_nonempty (w : Bool) : 0<(returnPoints true w).length := by
  cases w <;> decide

/-- The first actual double source role, retaining its native y coordinate. -/
def doubleStartCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let q := doublePoint (sourceStoreY (step s b).1+1) 0
  (pos q.1 q.2.1 q.2.2,doubleTile true s b 0)

/-- The first actual return source role, after the north shift and native
patch. Its old xm input is present exactly on the no-tail branch. -/
def returnStartCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let i : Fin (returnPoints true (step s b).1).length := ⟨0,return_nonempty (step s b).1⟩
  let pt := returnPoint true (step s b).1 i
  let q := northShift (sourceStoreY (step s b).1) (pos pt.1 pt.2.1 pt.2.2)
  (q,nativeReturnTile true s b q (shiftedReturnTile true s b i))

def exitCell (s : State) (b : Bool) : ExitKind → Position 3 × PhysicalTile 3 Label
  | .tail => doubleStartCell s b | .direct => returnStartCell s b

/-- The final native store patch selects doubleIn downward on tail stations;
otherwise the original returnPath0 output points east. -/
theorem store_exit_output (s : State) (b : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) :
    (terminalCell s b .returnPort).2 (exitOut k)=some (exitPort s b k) := by
  cases k <;> simp only [exitHasTail] at hk
  all_goals simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    northShift,nativeStoreTile,wrapNative,shiftedStoreTile,storeSite,exitOut,exitPort,
    storeX,tile2,hk,xp,xm,ym,yp,zm,zp,pos]

/-- Both branch targets are adjacent to the same retained source endpoint. -/
theorem store_exit_geometry (s : State) (b : Bool) (k : ExitKind) :
    nbr (terminalCell s b .returnPort).1 (exitOut k)=(exitCell s b k).1 := by
  cases k <;>
    simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,
      exitOut,exitCell,doubleStartCell,doublePoint,doublePoints,returnStartCell,
      returnPoint,returnPoints,oddReturnPoints,nbr,Direction.step,AxisSign.coefficient,
      xp,zm,pos]
  all_goals
    ext i
    fin_cases i <;> simp [Position.translate]

/-- The actual next source role accepts the selected port on its opposing
face; the no-tail premise preserves the return role's original xm input. -/
theorem store_exit_input (s : State) (b : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) :
    (exitCell s b k).2 (exitFace k)=some (exitPort s b k) := by
  cases k with
  | tail =>
    change doubleTile true s b 0 zp=some (.doubleIn true s b)
    exact Tile.Construction.Prefix.Tail.double_first_input true s b
  | direct =>
    simp only [exitHasTail] at hk
    simp [exitCell,returnStartCell,nativeReturnTile,wrapNative,shiftedReturnTile,
      returnTile,returnPoint,returnPoints,oddReturnPoints,predecessor,toward,
      exitFace,exitPort,hk,xp,xm,ym,yp,zm,zp]

/-! Bare input namespaces distinguish the two continuations. Native wrapped
north labels are intentionally not decoded: returnPath0 is an input only on
the ordinary branch, while the tail return role accepts doubleOut instead. -/

def exitKey : Label → Option (Parity × State × Bool × ExitKind)
  | .doubleIn p s b => some (p,s,b,.tail)
  | .north (.returnPath tr i) =>
      if i=0 then some (tr.parity,tr.current,tr.readBit,.direct) else none
  | _ => none

def NoExitInput (t : PhysicalTile 3 Label) : Prop :=
  ∀ k,(t (exitFace k)).bind exitKey=none

private theorem exitPort_key (s : State) (b : Bool) (k : ExitKind) :
    exitKey (exitPort s b k)=some (true,s,b,k) := by
  cases k <;> rfl

private theorem wrap_noExit (s : State) (t : PhysicalTile 3 Label) (h : NoExitInput t) :
    NoExitInput (wrapNative s t) := by
  intro k
  unfold wrapNative
  split_ifs
  · cases ht : t (exitFace k) <;> simp [ht,exitKey]
  · exact h k

private theorem reader_noExit (s : State) (b : Bool) (r : Role) :
    NoExitInput (readerTile true s b r) := by
  intro k
  cases k <;> cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,exitFace,exitKey,hs,xm,xp,ym,yp,zm,zp]

private theorem rawStore_noExit (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoExitInput (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro k
  cases a with
  | inl a =>
    cases k <;> cases a <;>
      simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,exitFace,exitKey,xp,xm,ym,yp,zm,zp]
  | inr a =>
    cases a with
    | inl i => cases k <;> simp [rawStoreRoleCell,northRunTile,tile2,exitFace,exitKey,xp,xm,ym,yp,
        zp]
    | inr a =>
      cases k <;> cases a <;>
        simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
          tile2,exitFace,exitKey,xp,xm,ym,yp,zm,zp]

private theorem shiftedStore_noExit (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoExitInput t) : NoExitInput
        (shiftedStoreTile true s b q t) := by
  intro k
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h k

private theorem nativeStore_noExit (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoExitInput t) : NoExitInput
        (nativeStoreTile true s b q t) := by
  intro k
  have hw := wrap_noExit s t h k
  cases k <;> simpa [nativeStoreTile,exitFace,xm,xp,zm,zp] using hw

private theorem store_source_noExit (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoExitInput (nativeStoreTile true s b q t) := by
  apply nativeStore_noExit
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoExitInput t0 := by simpa only [ha] using rawStore_noExit s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro k
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noExit s b q0 t0 ht
  · cases hm
    exact shiftedStore_noExit s b q0 t0 ht

private theorem nativeLo_noExit (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoExitInput t) : NoExitInput (nativeLoTile true s b q t) := by
  intro k
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noExit s t h k

private theorem lo_source_noExit (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail true s b) :
    NoExitInput (nativeLoTile true s b q t) := by
  apply nativeLo_noExit
  simp only [shiftedLoTail,↓reduceIte,oddLoTail,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro k
  simp only [tile2]
  split_ifs <;> rfl

private theorem marker_noExit (s : State) (i : Fin 90) : NoExitInput (markerTile true s i) := by
  intro k
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noExit (i : Fin 534) :
    NoExitInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro k
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noExit (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoExitInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro k
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noExit (s : State) (b : Bool) : NoExitInput (forkTile true s b) := by
  intro k
  unfold forkTile
  split_ifs <;> rfl

def ReturnOccurrence (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) : Prop :=
  ∃ a ∈ shiftedReturnPiece true s b,(a.1,nativeReturnTile true s b a.1 a.2)=(q,t)

private theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoExitInput t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · right; right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noExit s b r
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noExit s b q0 t0 hm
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
    exact lo_source_noExit s b q0 t0 hm

private theorem station_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (∃ i : Fin 30,t=doubleTile true s b i) ∨ ReturnOccurrence s b q t ∨ NoExitInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noExit (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noExit i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noExit s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noExit s b

private theorem double_tail_unique (s s' : State) (b b' : Bool) (i : Fin 30)
    (hf : doubleTile true s' b' i zp=some (.doubleIn true s b)) :
    doubleTile true s' b' i=(doubleStartCell s b).2 := by
  by_cases hz : i.val=0
  · have hi : i=0 := Fin.ext hz
    subst i
    rw [Tile.Construction.Prefix.Tail.double_first_input] at hf
    simp only [Option.some.injEq,Label.doubleIn.injEq,true_and] at hf
    rcases hf with ⟨rfl,rfl⟩
    rfl
  · unfold doubleTile doubleIncoming doubleOutgoing at hf
    split_ifs at hf <;> simp_all

private theorem double_no_direct (s s' : State) (b b' : Bool) (i : Fin 30) :
    doubleTile true s' b' i xm ≠ some (exitPort s b .direct) := by
  intro hf
  unfold doubleTile doubleIncoming doubleOutgoing exitPort at hf
  split_ifs at hf <;> simp at hf

private theorem normalReturn_no_tail (s s' : State) (b b' : Bool) (q : Position 3)
    (i : Fin (returnPoints true (step s' b').1).length) :
    nativeReturnTile true s' b' q (shiftedReturnTile true s' b' i) zp ≠
      some (.doubleIn true s b) := by
  intro hf
  unfold nativeReturnTile wrapNative shiftedReturnTile returnTile at hf
  split_ifs at hf <;> simp at hf
  all_goals split_ifs at hf <;> simp at hf

private theorem bridgeReturn_no_tail (s s' : State) (b b' : Bool) (q : Position 3) :
    nativeReturnTile true s' b' q (returnBridge true s' b').2 zp ≠
      some (.doubleIn true s b) := by
  intro hf
  unfold nativeReturnTile wrapNative returnBridge tile2 at hf
  split_ifs at hf <;> simp at hf
  all_goals split_ifs at hf <;> simp at hf

private theorem return_no_tail (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hr : ReturnOccurrence s' b' q t) :
    t zp ≠ some (.doubleIn true s b) := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact normalReturn_no_tail s s' b b' _ i
    · cases hm
      exact bridgeReturn_no_tail s s' b b' _
  · cases hm
    exact normalReturn_no_tail s s' b b' _ i

/-- Only the first actual double source role accepts the tail branch input
on zp; native store/return patches and all foreign station roles are excluded. -/
theorem station_tail_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t zp=some (.doubleIn true s b)) : t=(doubleStartCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hd | hr | hn
  · obtain ⟨i,rfl⟩ := hd
    exact double_tail_unique s s' b b' i hf
  · exact False.elim (return_no_tail s s' b b' q t hr hf)
  · have h := hn .tail
    change (t zp).bind exitKey=none at h
    rw [hf] at h
    simp [exitKey] at h

private theorem nativeReturn_direct_source (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hf : nativeReturnTile true s' b' q t xm=some (exitPort s b .direct)) :
    t xm=some (exitPort s b .direct) := by
  unfold nativeReturnTile at hf
  split_ifs at hf <;> try simp [exitPort] at hf
  unfold wrapNative at hf
  split_ifs at hf
  · cases ht : t xm <;> simp [ht,exitPort] at hf
  · exact hf

private theorem return_zero_key (s s' : State) (b b' : Bool)
    (i : Fin (returnPoints true (step s' b').1).length)
    (hk : (returnTile true s' b' i xm).bind exitKey=some (true,s,b,ExitKind.direct)) :
    s'=s ∧ b'=b ∧ i.val=0 := by
  unfold returnTile at hk
  split_ifs at hk
  · by_cases hz : i.val=0
    · simp [exitKey,transition,hz] at hk
      exact ⟨hk.1,hk.2,hz⟩
    · simp [exitKey,hz] at hk
  · simp [exitKey] at hk
  · simp [exitKey] at hk
  · simp at hk

private theorem normalReturn_direct_unique (s s' : State) (b b' : Bool)
    (i : Fin (returnPoints true (step s' b').1).length)
    (hf : nativeReturnTile true s' b'
      (northShift (sourceStoreY (step s' b').1)
        (let q := returnPoint true (step s' b').1 i; pos q.1 q.2.1 q.2.2))
      (shiftedReturnTile true s' b' i) xm=some (exitPort s b .direct)) :
    nativeReturnTile true s' b'
      (northShift (sourceStoreY (step s' b').1)
        (let q := returnPoint true (step s' b').1 i; pos q.1 q.2.1 q.2.2))
      (shiftedReturnTile true s' b' i)=(returnStartCell s b).2 := by
  have hraw := nativeReturn_direct_source s s' b b' _ _ hf
  have hshift : shiftedReturnTile true s' b' i xm=returnTile true s' b' i xm := by
    simp [shiftedReturnTile,xm,ym,yp]
  rw [hshift] at hraw
  have hk := congrArg (fun v : Option Label => v.bind exitKey) hraw
  simp only [Option.bind_some,exitPort_key] at hk
  obtain ⟨hs,hb,hzero⟩ := return_zero_key s s' b b' i hk
  subst s'; subst b'
  have hi : i=⟨0,return_nonempty (step s b).1⟩ := Fin.ext hzero
  subst i
  rfl

private theorem bridgeReturn_no_direct (s s' : State) (b b' : Bool) :
    nativeReturnTile true s' b' (returnBridge true s' b').1 (returnBridge true s' b').2 xm ≠
      some (exitPort s b .direct) := by
  intro hf
  have hraw := nativeReturn_direct_source s s' b b' _ _ hf
  simp [returnBridge,tile2,xm,ym,yp] at hraw

private theorem return_direct_unique (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hr : ReturnOccurrence s' b' q t)
    (hf : t xm=some (exitPort s b .direct)) : t=(returnStartCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact normalReturn_direct_unique s s' b b' i hf
    · cases hm
      exact False.elim (bridgeReturn_no_direct s s' b b' hf)
  · cases hm
    exact normalReturn_direct_unique s s' b b' i hf

/-- The bare returnPath0 input has only the first native return source role
as its xm receiver in the full odd station stock. -/
theorem station_direct_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm=some (exitPort s b .direct)) : t=(returnStartCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hd | hr | hn
  · obtain ⟨i,rfl⟩ := hd
    exact False.elim (double_no_direct s s' b b' i hf)
  · exact return_direct_unique s s' b b' q t hr hf
  · have h := hn .direct
    change (t xm).bind exitKey=none at h
    rw [hf] at h
    simp [exitPort_key] at h

private theorem doubleStart_mem (s : State) (b : Bool) (hs : hasTail s=true) :
    (doubleStartCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(doubleStartCell s b).1,?_⟩
  have hm : doubleStartCell s b ∈ doublePiece true s b := by
    exact List.mem_map.mpr ⟨0,by simp,rfl⟩
  simp only [stationPiece,nativePiece,hs,↓reduceIte,List.mem_append]
  tauto

/-- The actual first translated return source role is present independently
of the native entrance patch; both entrance fibres use this witness. -/
theorem returnStart_mem (s : State) (b : Bool) :
    (returnStartCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  let role : ShiftedReturnRole := .inl ⟨(s,b),⟨0,return_nonempty (step s b).1⟩⟩
  have hrole := shiftedReturnRole_mem role
  have hmap : ((returnStartCell s b).1,(returnStartCell s b).2) ∈
      (shiftedReturnPiece true s b).map
        (fun qt => (qt.1,nativeReturnTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨shiftedReturnRoleCell role,hrole,?_⟩
    rfl
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(returnStartCell s b).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold nativePiece
  apply List.mem_append_left
  apply List.mem_append_right
  exact hmap

/-- The source branch predicate supplies a real next tile. Both input fibres
are singletons in the original complete odd station family. -/
theorem station_exit_fibre (s : State) (b : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (exitFace k) (some (exitPort s b k)) =
      {(exitCell s b k).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    cases k with
    | tail => exact station_tail_receiver_unique s b t ht hf
    | direct => exact station_direct_receiver_unique s b t ht hf
  · rintro rfl
    refine ⟨?_,store_exit_input s b k hk⟩
    cases k with
    | tail => exact doubleStart_mem s b hk
    | direct => exact returnStart_mem s b

/-- All earlier source store cells are present before the native returnPort
moves. The final preceding terminal role is eastDrop. -/
def exitOccupied (b final w : Bool) : Finset (Position 3) :=
  insert (terminalPos w .eastDrop) (terminalOccupied b final w .returnPort)

private theorem storeEnd_position (s : State) (b : Bool) :
    (terminalCell s b .returnPort).1=pos 2 (sourceStoreY (step s b).1+1) 0 := by
  simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,pos]

private theorem exit_fresh (s : State) (b final : Bool) (k : ExitKind) :
    (exitCell s b k).1 ∉ exitOccupied b final (step s b).1 := by
  rw [←store_exit_geometry,storeEnd_position]
  generalize (step s b).1=w
  cases k <;> cases b <;> cases final <;> cases w <;> decide

private theorem exit_other_faces (s : State) (b final : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k) (e : Direction 3) (he : e ≠ exitOut k) :
    nbr (terminalCell s b .returnPort).1 e ∈ exitOccupied b final (step s b).1 ∨
      (terminalCell s b .returnPort).2 e=none := by
  by_cases hz : e=zp
  · subst e
    left
    rw [storeEnd_position]
    generalize (step s b).1=w
    cases b <;> cases final <;> cases w <;> decide
  · right
    cases k <;> simp only [exitHasTail,exitOut] at hk he
    all_goals by_cases hx : e=xp <;> try exact False.elim (he hx)
    all_goals
      simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,
        nativeStoreTile,wrapNative,shiftedStoreTile,storeSite,storeX,tile2,hk,hz,hx,he,pos]

/-- The actual hasTail split gives both store-exit LocalSteps, with complete
odd-station receiver fibres and the original store-end occupied prefix. -/
theorem store_exit_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : ExitKind)
    (hk : hasTail s=exitHasTail k)
    (hstrength : 0<S.glue.strength (exitPort s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (exitOccupied b final (step s b).1)
      ⟨terminalCell s b .returnPort,exitOut k,exitCell s b k⟩ := by
  refine ⟨store_exit_geometry s b k,exit_fresh s b final k,?_,?_⟩
  · change indexedIncoming S _ (terminalCell s b .returnPort).2 (exitOut k)=_
    simp only [indexedIncoming,store_exit_output s b k hk,hstrength,↓reduceIte]
    have hop : (exitOut k).opposite=exitFace k := by cases k <;> decide
    rw [hop]
    have hindex : (canonicalIndex S.tileSet).lookup (exitFace k,some (exitPort s b k)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (exitFace k)
            (some (exitPort s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hindex,station_exit_fibre s b k hk]
  · intro e he
    rcases exit_other_faces s b final k hk e he with ho | hn
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (terminalCell s b .returnPort).2 e=∅
      rw [indexedIncoming,hn]

end Tile.Construction.Prefix.StoreExit

#print axioms Tile.Construction.Prefix.StoreExit.store_exit_output
#print axioms Tile.Construction.Prefix.StoreExit.store_exit_geometry
#print axioms Tile.Construction.Prefix.StoreExit.store_exit_input

#print axioms Tile.Construction.Prefix.StoreExit.station_tail_receiver_unique

#print axioms Tile.Construction.Prefix.StoreExit.station_direct_receiver_unique
#print axioms Tile.Construction.Prefix.StoreExit.station_exit_fibre

#print axioms Tile.Construction.Prefix.StoreExit.store_exit_localStep
