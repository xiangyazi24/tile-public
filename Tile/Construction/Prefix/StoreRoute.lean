/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderSchedule

@[expose] public section


/-! The branchLow→store source seam. The SA input is classified against the
actual odd station schedule before composing the store route. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.StoreRoute
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage


/-- Store input tags recover the current semantic transition and the local role. -/
inductive StoreTag where
  | start | second | bridgeStart | northCorner
  | north (i : Nat) | repair (i : Nat) | shiftBridge (outgoing : Bool)
  deriving DecidableEq

def storeKey : Label → Option (Parity × State × Bool × StoreTag)
  | .north (.sa p s b) => some (p,s,b,.start)
  | .north (.store tr .saSa2) => some (tr.parity,tr.current,tr.readBit,.second)
  | .north (.store tr .saSb) => some (tr.parity,tr.current,tr.readBit,.bridgeStart)
  | .north (.store tr .sbSc) => some (tr.parity,tr.current,tr.readBit,.northCorner)
  | .north (.northPath tr i) => some (tr.parity,tr.current,tr.readBit,.north i)
  | .north (.oddRepair tr i) => some (tr.parity,tr.current,tr.readBit,.repair i)
  | .north (.bridge tr i outgoing) =>
      if i.val=0 then some (tr.parity,tr.current,tr.readBit,.shiftBridge outgoing) else none
  | .downDown l => storeKey l
  | _ => none

def NoStoreInput (t : PhysicalTile 3 Label) : Prop := ∀ e,(t e).bind storeKey=none

private theorem wrap_noStoreInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoStoreInput t) : NoStoreInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, storeKey] using h e
  · exact h e

private theorem returnTile_noStoreInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoStoreInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturnTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

private theorem shiftedReturn_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noStoreInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noStoreInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noStoreInput s b i

private theorem nativeLoTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

private theorem shiftedLo_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoStoreInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noStoreInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

private theorem double_noStoreInput (s : State) (b : Bool) (i : Fin 30) :
    NoStoreInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem marker_noStoreInput (s : State) (i : Fin 90) :
    NoStoreInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noStoreInput (i : Fin 534) :
    NoStoreInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noStoreInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoStoreInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noStoreInput (s : State) (b : Bool) :
    NoStoreInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

/-- A source store occurrence includes its final native patch. -/
def StoreOccurrence (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) : Prop :=
  ∃ a ∈ shiftedStorePiece true s b,
    (a.1,nativeStoreTile true s b a.1 a.2) = (q,t)

private theorem native_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noStoreInput s b i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noStoreInput s b q0 t0 hm
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noStoreInput s b q0 t0 hm

private theorem station_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noStoreInput (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noStoreInput i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noStoreInput s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noStoreInput s b

def startPort (s : State) (b : Bool) : Label :=
  if hasTail s then .downDown (.north (.sa true s b)) else .north (.sa true s b)

def startCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let q := pos 0 (sourceStartY b) 0
  let shifted := northShift (sourceStoreY (step s b).1) q
  (shifted,nativeStoreTile true s b shifted (shiftedStoreTile true s b q (startTile true s b)))

private theorem startPort_key (s : State) (b : Bool) :
    storeKey (startPort s b)=some (true,s,b,.start) := by
  unfold startPort
  split_ifs <;> rfl

private theorem reader_xp_noStoreInput (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xp).bind storeKey=none := by
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,storeKey,hs,xm,xp,ym,yp,zm,zp]

private theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind storeKey=(t e).bind storeKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,storeKey]
  · rfl

private theorem native_xp_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (v : Parity × State × Bool × StoreTag)
    (h : (nativeStoreTile true s b q t xp).bind storeKey=some v) :
    (t xp).bind storeKey=some v := by
  unfold nativeStoreTile at h
  split_ifs at h
  · simp at h
  · simp [storeKey] at h
  · simpa only [wrap_key] using h

private theorem shifted_xp (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : shiftedStoreTile true s b q t xp=t xp := by
  simp [shiftedStoreTile,xp,yp,ym]

private theorem raw_sa_role (s s' : State) (b b' : Bool) (a : StoreAtom (s',b'))
    (h : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start)) :
    s'=s ∧ b'=b ∧ a=Sum.inl StoreInitialRole.start := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h
    exact ⟨h.1,h.2,rfl⟩
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,storeKey,xp,ym,yp] at h
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h

private theorem normal_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t xp).bind storeKey=some (true,s,b,.start)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (startCell s b).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start) := by
    rw [ha]
    exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_sa_role s s' b b' a hh
  subst s'; subst b'; subst a
  change (pos 0 (sourceStartY b) 0,startTile true s b)=(q,t) at ha
  cases ha
  rfl

private theorem store_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,startPort_key] at hk
  have hk1 := native_xp_key s' b' q1 t1 (true,s,b,.start) hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,xp,ym,yp] at hk1
    · cases hmap
      rw [shifted_xp] at hk1
      exact normal_start_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    rw [shifted_xp] at hk1
    exact normal_start_unique s s' b b' q0 t0 hraw hk1

/-- The full odd station stock has only the actual patched store-start tile
receiving SA on xp. Reader SA outputs are on xm and cannot be receivers. -/
theorem station_start_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have h := reader_xp_noStoreInput s' b' r
    rw [hf] at h
    simp [startPort_key] at h
  · exact store_start_unique s s' b b' q t hs hf
  · have h := hn xp
    rw [hf] at h
    simp [startPort_key] at h

private theorem startCell_faces (s : State) (b : Bool) :
    (startCell s b).2=wrapNative s (startTile true s b) := by
  have hs : ∀ z : Int,pos 0 (sourceStartY b) 0 ≠ pos (storeX true) z 2 := by
    intro z he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [pos,storeX] at hx
  have hn : northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0) ≠
      storeSite s b := by
    intro he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [northShift,storeSite,pos] at hx
  ext e
  simp [startCell,nativeStoreTile,shiftedStoreTile,hs,hn]

private theorem startCell_input (s : State) (b : Bool) :
    (startCell s b).2 xp=some (startPort s b) := by
  rw [startCell_faces]
  unfold wrapNative startPort
  split_ifs <;> simp [startTile,tile2,xp,xm]

private theorem startCell_mem (s : State) (b : Bool) :
    (startCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(startCell s b).1,?_⟩
  have hrole := shiftedStoreRole_mem (Sum.inl (⟨(s,b),Sum.inl StoreInitialRole.start⟩ :
      StorePathRole))
  have hmap : ((startCell s b).1,(startCell s b).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Exact source fibre at the reader/store seam, including every station
summand and the final shifted/native store patches. -/
theorem station_start_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xp (some (startPort s b)) =
      {(startCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_start_receiver_unique s b t ht hf
  · rintro rfl
    exact ⟨startCell_mem s b,startCell_input s b⟩

def initialTag : StoreInitialRole → StoreTag
  | .start => .start | .second => .second
  | .bridgeStart => .bridgeStart | .northCorner => .northCorner

def initialFace : StoreInitialRole → Direction 3
  | .start | .second => xp | .bridgeStart | .northCorner => zm

def initialRawPort (s : State) (b : Bool) : StoreInitialRole → Label
  | .start => .north (.sa true s b)
  | .second => .north (.store (transition true s b) .saSa2)
  | .bridgeStart => .north (.store (transition true s b) .saSb)
  | .northCorner => .north (.store (transition true s b) .sbSc)

def initialPort (s : State) (b : Bool) (k : StoreInitialRole) : Label :=
  if hasTail s then .downDown (initialRawPort s b k) else initialRawPort s b k

def initialCell (s : State) (b : Bool) (k : StoreInitialRole) : Position 3 × PhysicalTile 3 Label :=
  let raw := storeInitialCell (s,b) k
  let q := northShift (sourceStoreY (step s b).1) raw.1
  (q,nativeStoreTile true s b q (shiftedStoreTile true s b raw.1 raw.2))

private theorem initialPort_key (s : State) (b : Bool) (k : StoreInitialRole) :
    storeKey (initialPort s b k)=some (true,s,b,initialTag k) := by
  cases k <;> unfold initialPort <;> split_ifs <;> rfl

private theorem native_input_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (e : Direction 3) (v : Parity × State × Bool × StoreTag)
    (h : (nativeStoreTile true s b q t e).bind storeKey=some v) :
    (t e).bind storeKey=some v := by
  unfold nativeStoreTile at h
  split_ifs at h
  · simp at h
  · simp [storeKey] at h
  · simpa only [wrap_key] using h

private theorem shifted_initial_key (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (k : StoreInitialRole)
    (h : (shiftedStoreTile true s' b' q t (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k)) :
    (t (initialFace k)).bind storeKey=some (true,s,b,initialTag k) := by
  unfold shiftedStoreTile at h
  split_ifs at h
  · cases k <;> simp [storeKey,initialTag] at h
  · cases k <;> simp [storeKey,initialTag] at h
  · exact h

private theorem raw_initial_role (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (a : StoreAtom (s',b'))
    (h : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k)) :
    s'=s ∧ b'=b ∧ a=Sum.inl k := by
  cases a with
  | inl a =>
    cases k <;> cases a <;>
      simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,storeKey,transition,initialFace,initialTag,xp,xm,ym,yp,zm,zp] at h
    all_goals exact ⟨h.1,h.2,rfl⟩
  | inr a =>
    cases a with
    | inl i =>
      cases k <;> simp [rawStoreRoleCell,northRunTile,tile2,storeKey,initialFace,
        initialTag,xp,xm,ym,yp,zm,zp] at h
    | inr a =>
      cases k <;> cases a <;>
        simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
          tile2,storeKey,transition,initialFace,initialTag,xp,xm,ym,yp,zm,zp] at h

private theorem normal_initial_unique (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t (initialFace k)).bind storeKey=some (true,s,b,initialTag k)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (initialCell s b k).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) (initialFace k)).bind storeKey =
      some (true,s,b,initialTag k) := by rw [ha]; exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_initial_role s s' b b' k a hh
  subst s'; subst b'; subst a
  have hq := congrArg Prod.fst ha
  have ht := congrArg Prod.snd ha
  change (storeInitialCell (s,b) k).1=q at hq
  change (storeInitialCell (s,b) k).2=t at ht
  subst q; subst t
  rfl

private theorem store_initial_unique (s s' : State) (b b' : Bool) (k : StoreInitialRole)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t (initialFace k)=some (initialPort s b k)) : t=(initialCell s b k).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,initialPort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 (initialFace k) _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      cases k <;> simp [storeBridge,tile2,initialFace,xp,ym,yp,zm] at hk1
    · cases hmap
      exact normal_initial_unique s s' b b' k q0 t0 hraw
        (shifted_initial_key s s' b b' q0 t0 k hk1)
  · cases hmap
    exact normal_initial_unique s s' b b' k q0 t0 hraw
      (shifted_initial_key s s' b b' q0 t0 k hk1)

private theorem reader_initial_noStoreInput (s : State) (b : Bool) (r : Role)
    (k : StoreInitialRole) : (readerTile true s b r (initialFace k)).bind storeKey=none := by
  cases k with
  | start | second => exact reader_xp_noStoreInput s b r
  | bridgeStart | northCorner =>
    cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
      simp [readerTile,rawTile,storeKey,initialFace,hs,xm,xp,ym,yp,zm,zp]

/-- Four source initial store receivers, with the actual shift and native
patch retained. All other station pieces are structurally excluded. -/
theorem station_initial_receiver_unique (s : State) (b : Bool) (k : StoreInitialRole)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (initialFace k)=some (initialPort s b k)) : t=(initialCell s b k).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have h := reader_initial_noStoreInput s' b' r k
    rw [hf] at h
    simp [initialPort_key] at h
  · exact store_initial_unique s s' b b' k q t hs hf
  · have h := hn (initialFace k)
    rw [hf] at h
    simp [initialPort_key] at h

private theorem sourceStartY_lt (b w : Bool) : sourceStartY b+1 < sourceStoreY w := by
  cases b <;> cases w <;> decide

/-- None of the four initial roles lies at the north-shift or native terminal
patch. This normalization is consumed by their source route geometry. -/
theorem initialCell_eq (s : State) (b : Bool) (k : StoreInitialRole) :
    initialCell s b k =
      ((storeInitialCell (s,b) k).1,wrapNative s (storeInitialCell (s,b) k).2) := by
  let q := (storeInitialCell (s,b) k).1
  let y := sourceStoreY (step s b).1
  have hqy : q 1=sourceStartY b := by cases k <;> rfl
  have hlt : q 1+1<y := by rw [hqy]; exact sourceStartY_lt b (step s b).1
  have hshift : northShift y q=q := by
    have hc : ¬ y ≤ q 1 := by omega
    ext i
    fin_cases i <;> simp [northShift,hc,pos]
  have hp0 : q ≠ pos (storeX true) y 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change q 1=y at hy
    omega
  have hp1 : q ≠ pos (storeX true) (y-1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change q 1=y-1 at hy
    omega
  have hn : q ≠ storeSite s b := by
    intro he
    have hx := congrArg (fun p : Position 3 => p 0) he
    cases k <;> simp [q,storeInitialCell,storeSite,storeX,pos] at hx
  change (northShift y q,nativeStoreTile true s b (northShift y q)
    (shiftedStoreTile true s b q (storeInitialCell (s,b) k).2)) = _
  rw [hshift]
  have hshiftTile : shiftedStoreTile true s b q (storeInitialCell (s,b) k).2 =
      (storeInitialCell (s,b) k).2 := by
    funext e
    change (if q=pos (storeX true) (y-1) 2 ∧ e=yp then _ else
      if q=pos (storeX true) y 2 ∧ e=ym then _ else _) = _
    simp [hp0,hp1]
  rw [hshiftTile]
  apply Prod.ext
  · rfl
  · funext e
    simp [nativeStoreTile,hn]

private theorem initialCell_input (s : State) (b : Bool) (k : StoreInitialRole) :
    (initialCell s b k).2 (initialFace k)=some (initialPort s b k) := by
  rw [initialCell_eq]
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [wrapNative,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
      northCornerTile,tile2,initialFace,initialPort,initialRawPort,hs,xp,xm,yp,ym,zp,zm]

private theorem initialCell_mem (s : State) (b : Bool) (k : StoreInitialRole) :
    (initialCell s b k).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(initialCell s b k).1,?_⟩
  have hrole := shiftedStoreRole_mem (Sum.inl (⟨(s,b),Sum.inl k⟩ : StorePathRole))
  have hmap : ((initialCell s b k).1,(initialCell s b k).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Canonical full-station receiving fibres for all four store initial roles. -/
theorem station_initial_fibre (s : State) (b : Bool) (k : StoreInitialRole) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (initialFace k)
        (some (initialPort s b k)) =
      {(initialCell s b k).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_initial_receiver_unique s b k t ht hf
  · rintro rfl
    exact ⟨initialCell_mem s b k,initialCell_input s b k⟩

/-! North-run receivers retain their dependent source index. The final
north-run output is patched to the inserted store bridge; its input is still
its original northPath label. -/

/-- The actual shifted and native-patched source north-run cell. -/
def northCell (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    Position 3 × PhysicalTile 3 Label :=
  let qt := rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩
  let q := northShift (sourceStoreY (step s b).1) qt.1
  (q,nativeStoreTile true s b q (shiftedStoreTile true s b qt.1 qt.2))

def northPort (s : State) (b : Bool) (i : Nat) : Label :=
  let l := Label.north (.northPath (transition true s b) i)
  if hasTail s then .downDown l else l

private theorem northPort_key (s : State) (b : Bool) (i : Nat) :
    storeKey (northPort s b i)=some (true,s,b,.north i) := by
  by_cases hs : hasTail s=true <;> simp [northPort,hs,storeKey,transition]

private theorem raw_north_role (s s' : State) (b b' : Bool)
    (i : Fin (northRunCount b (step s b).1)) (a : StoreAtom (s',b'))
    (h : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 ym).bind storeKey =
      some (true,s,b,.north i.val)) :
    s'=s ∧ b'=b ∧ rawStoreRoleCell ⟨(s',b'),a⟩ =
      rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩ := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h
  | inr a =>
    cases a with
    | inl j =>
      simp [rawStoreRoleCell,northRunTile,tile2,storeKey,transition,ym,yp] at h
      obtain ⟨hs,hb,hij⟩ := h
      subst s'; subst b'
      have hj : j=i := Fin.ext hij
      subst j
      exact ⟨rfl,rfl,rfl⟩
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,transition,xp,xm,ym,yp,zm,zp] at h
      obtain ⟨hs,hb,hcount⟩ := h
      subst s'; subst b'
      have hi := i.isLt
      omega

private theorem shifted_north_key (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (i : Nat)
    (h : (shiftedStoreTile true s' b' q t ym).bind storeKey=
      some (true,s,b,.north i)) :
    (t ym).bind storeKey=some (true,s,b,.north i) := by
  unfold shiftedStoreTile at h
  split_ifs at h
  · simp [storeKey] at h
  · simp [storeKey] at h
  · exact h

private theorem normal_north_unique (s s' : State) (b b' : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t ym).bind storeKey=some (true,s,b,.north i.val)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (northCell s b i).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 ym).bind storeKey =
      some (true,s,b,.north i.val) := by rw [ha]; exact hk
  obtain ⟨hs,hb,he⟩ := raw_north_role s s' b b' i a hh
  subst s'; subst b'
  rw [ha] at he
  cases he
  rfl

private theorem store_north_unique (s s' : State) (b b' : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t ym=some (northPort s b i.val)) : t=(northCell s b i).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,northPort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 ym _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,storeKey,ym,yp] at hk1
    · cases hmap
      exact normal_north_unique s s' b b' i q0 t0 hraw
        (shifted_north_key s s' b b' q0 t0 i.val hk1)
  · cases hmap
    exact normal_north_unique s s' b b' i q0 t0 hraw
      (shifted_north_key s s' b b' q0 t0 i.val hk1)

/-- Every northPath input in the original odd station stock is the matching
source north-run role, including its source shift and native wrapper. -/
theorem station_north_receiver_unique (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1))
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t ym=some (northPort s b i.val)) : t=(northCell s b i).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,northPort_key] at hk
    cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,htail,xm,xp,ym,yp,zm,zp] at hk
  · exact store_north_unique s s' b b' i q t hs hf
  · have h := hn ym
    rw [hf] at h
    simp [northPort_key] at h

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

private theorem north_raw_below (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    sourceStartY b+1+(i.val : Int)<sourceStoreY (step s b).1 := by
  have hh := northRun_height b (step s b).1
  have hi := i.isLt
  omega

/-- North-run positions are below the shifted crossing, so their coordinates
are unchanged. Only the final output face is patched to the bridge. -/
theorem northCell_position (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).1=pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2 := by
  have hi := north_raw_below s b i
  change northShift (sourceStoreY (step s b).1)
    (pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2)=_
  ext a
  fin_cases a <;> simp [northShift,pos,not_le.mpr hi]

private theorem northCell_input (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).2 ym=some (northPort s b i.val) := by
  let q := pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2
  have hq : q ≠ pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
    have hi := north_raw_below s b i
    omega
  have hface : ym ≠ xp ∧ ym ≠ zm ∧ ym ≠ yp := by decide
  change nativeStoreTile true s b (northShift (sourceStoreY (step s b).1) q)
    (shiftedStoreTile true s b q (northRunTile true s b i)) ym = _
  by_cases hs : hasTail s=true <;>
    simp [nativeStoreTile,wrapNative,shiftedStoreTile,hq,hface.1,hface.2.1,
      hface.2.2,northRunTile,tile2,northPort,hs]

private theorem northCell_mem (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(northCell s b i).1,?_⟩
  have hrole := shiftedStoreRole_mem
    (Sum.inl (⟨(s,b),Sum.inr (Sum.inl i)⟩ : StorePathRole))
  have hmap : ((northCell s b i).1,(northCell s b i).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Canonical full-station north-run input fibres retain the exact source
index and exclude the patched top terminal by the strict run bound. -/
theorem station_north_fibre (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (northPort s b i.val)) =
      {(northCell s b i).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_north_receiver_unique s b i t ht hf
  · rintro rfl
    exact ⟨northCell_mem s b i,northCell_input s b i⟩

/-- All run faces are their source faces except the final north output,
which feeds the inserted bridge. Native terminal patches cannot reach this column. -/
theorem northCell_faces (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).2 = wrapNative s (fun e =>
      if e=ym then some (.north (.northPath (transition true s b) i.val))
      else if e=yp then
        some (.north (if i.val+1=northRunCount b (step s b).1
          then .bridge (transition true s b) 0 false
          else .northPath (transition true s b) (i.val+1)))
      else none) := by
  let q := pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2
  let y := sourceStoreY (step s b).1
  have hi := north_raw_below s b i
  have hh := northRun_height b (step s b).1
  have hshift : northShift y q=q := by
    ext a
    fin_cases a <;> simp [northShift,q,y,pos,not_le.mpr hi]
  have hq0 : q ≠ pos (storeX true) y 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change sourceStartY b+1+(i.val : Int)=y at hy
    dsimp [y] at hy
    omega
  have hq1 : q=pos (storeX true) (y-1) 2 ↔
      i.val+1=northRunCount b (step s b).1 := by
    constructor
    · intro he
      have hy := congrArg (fun p : Position 3 => p 1) he
      change sourceStartY b+1+(i.val : Int)=y-1 at hy
      dsimp [y] at hy
      omega
    · intro he
      have hy : sourceStartY b+1+(i.val : Int)=y-1 := by dsimp [y]; omega
      simp [q,hy]
  have hn : q ≠ storeSite s b := by
    intro he
    have hx := congrArg (fun p : Position 3 => p 0) he
    simp [q,storeSite,storeX,pos] at hx
  change nativeStoreTile true s b (northShift y q)
    (shiftedStoreTile true s b q (northRunTile true s b i)) = _
  rw [hshift]
  dsimp only [y] at hq0 hq1
  have hdirs : ym ≠ yp := by decide
  funext e
  by_cases hlast : i.val+1=northRunCount b (step s b).1 <;>
    by_cases he0 : e=ym <;> by_cases he1 : e=yp <;>
    by_cases hs : hasTail s=true <;>
    simp [nativeStoreTile,hn,wrapNative,shiftedStoreTile,hq0,hq1,hlast,hs,
      northRunTile,tile2,he0,he1,hdirs,Ne.symm hdirs]

/-! The inserted crossing bridge is a source-enabled role, not an extra
runtime tile. Its incoming false port is produced only by the last run cell. -/

def bridgePort (s : State) (b outgoing : Bool) : Label :=
  let l := Label.north (.bridge (transition true s b) 0 outgoing)
  if hasTail s then .downDown l else l

def bridgeCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let qt := storeBridge true s b
  (qt.1,nativeStoreTile true s b qt.1 qt.2)

private theorem bridgePort_key (s : State) (b outgoing : Bool) :
    storeKey (bridgePort s b outgoing)=some (true,s,b,.shiftBridge outgoing) := by
  by_cases hs : hasTail s=true <;> simp [bridgePort,hs,storeKey,transition]

private theorem raw_no_bridge (s s' : State) (b b' outgoing : Bool)
    (a : StoreAtom (s',b')) :
    ((rawStoreRoleCell ⟨(s',b'),a⟩).2 ym).bind storeKey ≠
      some (true,s,b,.shiftBridge outgoing) := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp]
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,storeKey,ym,yp]
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,xp,xm,ym,yp,zm,zp]

private theorem normal_no_bridgeInput (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b') :
    (shiftedStoreTile true s' b' q t ym).bind storeKey ≠
      some (true,s,b,.shiftBridge false) := by
  intro hk
  have hdirs : ym ≠ yp := by decide
  unfold shiftedStoreTile at hk
  simp only [hdirs,and_false,if_false,and_true] at hk
  split_ifs at hk
  · simp [storeKey] at hk
  · obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
    have hn := raw_no_bridge s s' b b' false a
    rw [ha] at hn
    exact hn hk

private theorem store_bridge_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t ym=some (bridgePort s b false)) : t=(bridgeCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,bridgePort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 ym _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,storeKey,transition,ym,yp] at hk1
      obtain ⟨hs,hb⟩ := hk1
      subst s'; subst b'
      rfl
    · cases hmap
      exact False.elim (normal_no_bridgeInput s s' b b' q0 t0 hraw hk1)
  · cases hmap
    exact False.elim (normal_no_bridgeInput s s' b b' q0 t0 hraw hk1)

/-- The false crossing port has exactly the source's inserted bridge receiver
in the complete original odd station stock. -/
theorem station_bridge_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t ym=some (bridgePort s b false)) : t=(bridgeCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,bridgePort_key] at hk
    cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,htail,xm,xp,ym,yp,zm,zp] at hk
  · exact store_bridge_unique s s' b b' q t hs hf
  · have h := hn ym
    rw [hf] at h
    simp [bridgePort_key] at h

/-- The bridge lies in the west store column, away from the native terminal
patch; its two crossing ports retain the native wrapper. -/
theorem bridgeCell_faces (s : State) (b : Bool) :
    (bridgeCell s b).2=tile2 ym (bridgePort s b false) yp (bridgePort s b true) := by
  have hn : (storeBridge true s b).1 ≠ storeSite s b := by
    intro he
    have hx := congrArg (fun p : Position 3 => p 0) he
    simp [storeBridge,storeSite,storeX,pos] at hx
  change pos (storeX true) (sourceStoreY (step s b).1) 2 ≠ storeSite s b at hn
  have hdirs : ym ≠ yp := by decide
  funext e
  change nativeStoreTile true s b (storeBridge true s b).1 (storeBridge true s b).2 e=_
  by_cases hs : hasTail s=true <;> by_cases hy : e=ym <;> by_cases hp : e=yp <;>
    simp [nativeStoreTile,hn,wrapNative,bridgePort,storeBridge,tile2,hs,hy,hp,hdirs,Ne.symm hdirs]

private theorem bridgeCell_mem (s : State) (b : Bool) :
    (bridgeCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  let role : StoreBridgeRole := ⟨⟨(s,b),Sum.inr (Sum.inr .topDrop)⟩,by
    simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,storeX]⟩
  have hrole := shiftedStoreRole_mem (Sum.inr role)
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(bridgeCell s b).1,?_⟩
  have hmap : ((bridgeCell s b).1,(bridgeCell s b).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- The bridge receiver exists because topDrop is an actual source crossing
role, and is unique over the original odd station family. -/
theorem station_bridge_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (bridgePort s b false)) =
      {(bridgeCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_bridge_receiver_unique s b t ht hf
  · rintro rfl
    refine ⟨bridgeCell_mem s b,?_⟩
    rw [bridgeCell_faces]
    simp [tile2]

/-- A native-patched source terminal role after the north shift. -/
def terminalCell (s : State) (b : Bool) (k : StoreTerminalRole) :
    Position 3 × PhysicalTile 3 Label :=
  let qt := storeTerminalCell (s,b) k
  let q := northShift (sourceStoreY (step s b).1) qt.1
  (q,nativeStoreTile true s b q (shiftedStoreTile true s b qt.1 qt.2))

private theorem raw_crossing_role (s : State) (b : Bool) (a : StoreAtom (s,b))
    (h : (rawStoreRoleCell ⟨(s,b),a⟩).1=
      pos (storeX true) (sourceStoreY (step s b).1) 2) :
    rawStoreRoleCell ⟨(s,b),a⟩=storeTerminalCell (s,b) .topDrop := by
  cases a with
  | inl a =>
    have hy := congrArg (fun p : Position 3 => p 1) h
    have hqy : (rawStoreRoleCell ⟨(s,b),Sum.inl a⟩).1 1=sourceStartY b := by
      cases a <;> rfl
    change (rawStoreRoleCell ⟨(s,b),Sum.inl a⟩).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    have hlt := sourceStartY_lt b (step s b).1
    omega
  | inr a =>
    cases a with
    | inl i =>
      have hy := congrArg (fun p : Position 3 => p 1) h
      change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
      have hlt := north_raw_below s b i
      omega
    | inr a =>
      have hz := congrArg (fun p : Position 3 => p 2) h
      cases a <;> first
        | rfl
        | simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,pos] at hz

private theorem normal_top_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (shiftedStoreTile true s' b' q t ym).bind storeKey=
      some (true,s,b,.shiftBridge true)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (terminalCell s b .topDrop).2 := by
  have hdirs : ym ≠ yp := by decide
  unfold shiftedStoreTile at hk
  simp only [hdirs,and_false,if_false,and_true] at hk
  split_ifs at hk with hcross
  · simp [storeKey,transition] at hk
    obtain ⟨hs,hb⟩ := hk
    subst s'; subst b'
    obtain ⟨a,ha⟩ := rawStore_source_role s b q t hr
    have hh : (rawStoreRoleCell ⟨(s,b),a⟩).1=
        pos (storeX true) (sourceStoreY (step s b).1) 2 := by rw [ha]; exact hcross
    have he := raw_crossing_role s b a hh
    rw [ha] at he
    cases he
    rfl
  · obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
    have hn := raw_no_bridge s s' b b' true a
    rw [ha] at hn
    exact False.elim (hn hk)

private theorem store_top_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t ym=some (bridgePort s b true)) : t=(terminalCell s b .topDrop).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,bridgePort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 ym _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,storeKey,ym,yp] at hk1
    · cases hmap
      exact normal_top_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    exact normal_top_unique s s' b b' q0 t0 hraw hk1

/-- The true crossing port receives the translated source topDrop, while
the inserted bridge receives the false crossing port. -/
theorem station_top_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t ym=some (bridgePort s b true)) : t=(terminalCell s b .topDrop).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,bridgePort_key] at hk
    cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,htail,xm,xp,ym,yp,zm,zp] at hk
  · exact store_top_unique s s' b b' q t hs hf
  · have h := hn ym
    rw [hf] at h
    simp [bridgePort_key] at h

/-- The five odd terminal receivers after topDrop, in their semantic source
order. Their incoming repair namespace is distinct from the crossing ports. -/
inductive TerminalBodyRole where
  | lowerTurn | eastZero | eastOne | eastDrop | returnPort
  deriving DecidableEq

def terminalBodyRole : TerminalBodyRole → StoreTerminalRole
  | .lowerTurn => .lowerTurn | .eastZero => .eastZero | .eastOne => .eastOne
  | .eastDrop => .eastDrop | .returnPort => .returnPort

def terminalBodyIndex : TerminalBodyRole → Nat
  | .lowerTurn => 0 | .eastZero => 1 | .eastOne => 2 | .eastDrop => 3 | .returnPort => 4

def terminalBodyFace : TerminalBodyRole → Direction 3
  | .lowerTurn | .returnPort => zp
  | .eastZero | .eastOne | .eastDrop => xm

def terminalBodyPort (s : State) (b : Bool) (k : TerminalBodyRole) : Label :=
  let l := Label.north (.oddRepair (transition true s b) (terminalBodyIndex k))
  if hasTail s then .downDown l else l

private theorem terminalBodyPort_key (s : State) (b : Bool) (k : TerminalBodyRole) :
    storeKey (terminalBodyPort s b k)=some (true,s,b,.repair (terminalBodyIndex k)) := by
  by_cases hs : hasTail s=true <;> simp [terminalBodyPort,hs,storeKey,transition]

private theorem shifted_terminal_key (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (k : TerminalBodyRole)
    (h : (shiftedStoreTile true s' b' q t (terminalBodyFace k)).bind storeKey =
      some (true,s,b,.repair (terminalBodyIndex k))) :
    (t (terminalBodyFace k)).bind storeKey=some (true,s,b,.repair (terminalBodyIndex k)) := by
  unfold shiftedStoreTile at h
  split_ifs at h
  · simp [storeKey] at h
  · simp [storeKey] at h
  · exact h

private theorem raw_terminal_role (s s' : State) (b b' : Bool) (k : TerminalBodyRole)
    (a : StoreAtom (s',b'))
    (h : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 (terminalBodyFace k)).bind storeKey =
      some (true,s,b,.repair (terminalBodyIndex k))) :
    s'=s ∧ b'=b ∧ a=Sum.inr (Sum.inr (terminalBodyRole k)) := by
  cases a with
  | inl a =>
    cases k <;> cases a <;>
      simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,storeKey,terminalBodyFace,terminalBodyIndex,xp,xm,ym,yp,zm,zp] at h
  | inr a =>
    cases a with
    | inl i =>
      cases k <;> simp [rawStoreRoleCell,northRunTile,tile2,storeKey,terminalBodyFace,
        terminalBodyIndex,xp,xm,ym,yp,zm,zp] at h
    | inr a =>
      cases k <;> cases a <;>
        simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
          tile2,storeKey,transition,terminalBodyFace,terminalBodyIndex,xp,xm,ym,yp,zm,zp] at h
      all_goals exact ⟨h.1,h.2,rfl⟩

private theorem normal_terminal_unique (s s' : State) (b b' : Bool) (k : TerminalBodyRole)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t (terminalBodyFace k)).bind storeKey=some (true,s,b,.repair (terminalBodyIndex k))) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (terminalCell s b (terminalBodyRole k)).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : ((rawStoreRoleCell ⟨(s',b'),a⟩).2 (terminalBodyFace k)).bind storeKey =
      some (true,s,b,.repair (terminalBodyIndex k)) := by rw [ha]; exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_terminal_role s s' b b' k a hh
  subst s'; subst b'; subst a
  have hq := congrArg Prod.fst ha
  have ht := congrArg Prod.snd ha
  change (storeTerminalCell (s,b) (terminalBodyRole k)).1=q at hq
  change (storeTerminalCell (s,b) (terminalBodyRole k)).2=t at ht
  subst q; subst t
  rfl

private theorem store_terminal_unique (s s' : State) (b b' : Bool) (k : TerminalBodyRole)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t (terminalBodyFace k)=some (terminalBodyPort s b k)) :
    t=(terminalCell s b (terminalBodyRole k)).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,terminalBodyPort_key] at hk
  have hk1 := native_input_key s' b' q1 t1 (terminalBodyFace k) _ hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      cases k <;> simp [storeBridge,tile2,storeKey,terminalBodyFace,xm,ym,yp,zp] at hk1
    · cases hmap
      exact normal_terminal_unique s s' b b' k q0 t0 hraw
        (shifted_terminal_key s s' b b' q0 t0 k hk1)
  · cases hmap
    exact normal_terminal_unique s s' b b' k q0 t0 hraw
      (shifted_terminal_key s s' b b' q0 t0 k hk1)

/-- Each odd repair input has its matching native source terminal receiver
throughout the original odd station inventory. -/
theorem station_terminal_receiver_unique (s : State) (b : Bool) (k : TerminalBodyRole)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (terminalBodyFace k)=some (terminalBodyPort s b k)) :
    t=(terminalCell s b (terminalBodyRole k)).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
    simp only [Option.bind_some,terminalBodyPort_key] at hk
    cases k <;> cases r <;> cases b' <;> by_cases htail : hasTail s'=true <;>
      simp [readerTile,rawTile,storeKey,terminalBodyFace,terminalBodyIndex,htail,xm,xp,ym,yp,zm,zp]
          at hk
  · exact store_terminal_unique s s' b b' k q t hs hf
  · have h := hn (terminalBodyFace k)
    rw [hf] at h
    simp [terminalBodyPort_key] at h

private theorem terminalCell_mem (s : State) (b : Bool) (k : StoreTerminalRole) :
    (terminalCell s b k).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(terminalCell s b k).1,?_⟩
  have hrole := shiftedStoreRole_mem
    (Sum.inl (⟨(s,b),Sum.inr (Sum.inr k)⟩ : StorePathRole))
  have hmap : ((terminalCell s b k).1,(terminalCell s b k).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

private theorem topCell_input (s : State) (b : Bool) :
    (terminalCell s b .topDrop).2 ym=some (bridgePort s b true) := by
  by_cases hs : hasTail s=true <;>
    simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,
      nativeStoreTile,wrapNative,shiftedStoreTile,bridgePort,storeX,hs,ym,yp,xp,zm,pos]

private theorem terminalCell_input (s : State) (b : Bool) (k : TerminalBodyRole) :
    (terminalCell s b (terminalBodyRole k)).2 (terminalBodyFace k)=
      some (terminalBodyPort s b k) := by
  cases k <;> by_cases hs : hasTail s=true <;>
    simp [terminalCell,terminalBodyRole,terminalBodyFace,terminalBodyIndex,
      storeTerminalCell,storeTerminalIndex,oddTerminal,northShift,nativeStoreTile,
      wrapNative,shiftedStoreTile,terminalBodyPort,storeX,tile2,hs,xp,xm,ym,yp,zm,zp,pos]

/-- The bridge's true output has the actual shifted topDrop singleton fibre. -/
theorem station_top_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre ym (some (bridgePort s b true)) =
      {(terminalCell s b .topDrop).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_top_receiver_unique s b t ht hf
  · rintro rfl
    exact ⟨terminalCell_mem s b .topDrop,topCell_input s b⟩

/-- All five odd terminal body fibres retain the source native patches. -/
theorem station_terminal_fibre (s : State) (b : Bool) (k : TerminalBodyRole) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (terminalBodyFace k)
      (some (terminalBodyPort s b k)) = {(terminalCell s b (terminalBodyRole k)).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_terminal_receiver_unique s b k t ht hf
  · rintro rfl
    exact ⟨terminalCell_mem s b (terminalBodyRole k),terminalCell_input s b k⟩

end Tile.Construction.Prefix.StoreRoute

#print axioms Tile.Construction.Prefix.StoreRoute.station_start_receiver_unique

#print axioms Tile.Construction.Prefix.StoreRoute.station_start_fibre

#print axioms Tile.Construction.Prefix.StoreRoute.station_initial_receiver_unique

#print axioms Tile.Construction.Prefix.StoreRoute.station_initial_fibre

#print axioms Tile.Construction.Prefix.StoreRoute.station_north_receiver_unique

#print axioms Tile.Construction.Prefix.StoreRoute.station_north_fibre

#print axioms Tile.Construction.Prefix.StoreRoute.station_bridge_receiver_unique

#print axioms Tile.Construction.Prefix.StoreRoute.station_bridge_fibre

#print axioms Tile.Construction.Prefix.StoreRoute.station_top_receiver_unique

#print axioms Tile.Construction.Prefix.StoreRoute.station_terminal_receiver_unique

#print axioms Tile.Construction.Prefix.StoreRoute.station_top_fibre
#print axioms Tile.Construction.Prefix.StoreRoute.station_terminal_fibre
