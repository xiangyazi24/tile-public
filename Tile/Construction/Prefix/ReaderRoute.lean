/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StationRouteReceivers

@[expose] public section


/-! Receiver classification for the remaining odd reader schedule. These
ports feed PB→BL→EN and the selected three-cell read branch. The classification
uses actual station source summands, including all tail and BACKWRITE patches.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReaderRoute
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

inductive Input where
  | bl | en | branch (b : Bool) | back (b : Bool) | low (b : Bool)
  deriving DecidableEq, Fintype

/-- Semantic reader-input tags, retained through the tail wrapper. -/
def inputKey : Label → Option (Parity × State × Input)
  | .north (.bi p s) => some (p,s,.bl)
  | .north (.cp p s) => some (p,s,.en)
  | .north (.branch p s b) => some (p,s,.branch b)
  | .north (.q p s b) => some (p,s,.back b)
  | .north (.d p s b) => some (p,s,.low b)
  | .downDown l => inputKey l
  | _ => none

def NoInput (t : PhysicalTile 3 Label) : Prop := ∀e,(t e).bind inputKey=none

private theorem wrap_noInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoInput t) : NoInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, inputKey] using h e
  · exact h e

private theorem rawStore_noInput (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoInput (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro e
  cases a with
  | inl a =>
    cases a <;>
      simp only [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, Bool.true_eq, ↓reduceIte, tile2] <;>
      split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;>
        simp only [tile2] <;>
        split_ifs <;> rfl

private theorem shiftedStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

private theorem nativeStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

private theorem shiftedStore_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoInput (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noInput
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoInput t₀ := by
    have hh := rawStore_noInput s b a
    rw [ha] at hh
    exact hh
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noInput s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noInput s b q₀ t₀ ht

private theorem returnTile_noInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturnTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

private theorem shiftedReturn_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noInput s b i

private theorem nativeLoTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

private theorem shiftedLo_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

private theorem double_noInput (s : State) (b : Bool) (i : Fin 30) :
    NoInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem marker_noInput (s : State) (i : Fin 90) :
    NoInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noInput (i : Fin 534) :
    NoInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noInput (s : State) (b : Bool) :
    NoInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

private theorem native_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noInput s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noInput s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noInput s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noInput s b q0 t0 hm

/-- Every actual station source tile is a reader role or avoids the BI/CP/BRANCH/Q/D
namespaces on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noInput s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noInput (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noInput i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noInput s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noInput s b


def rawInput (s : State) : Input → Label
  | .bl => .north (.bi true s)
  | .en => .north (.cp true s)
  | .branch b => .north (.branch true s b)
  | .back b => .north (.q true s b)
  | .low b => .north (.d true s b)

def inputLabel (s : State) (k : Input) : Label :=
  if hasTail s then .downDown (rawInput s k) else rawInput s k

def inputFace : Input → Direction 3
  | .bl => zp | .en => xm | .back _ => xp
  | .branch b => if b then ym else yp
  | .low b => if b then ym else yp

def inputRole : Input → Role
  | .bl => .bl | .en => .en | .branch _ => .branch
  | .back _ => .branchBack | .low _ => .branchLow

def inputBit : Input → Bool
  | .bl | .en => false
  | .branch b | .back b | .low b => b

def receiver (s : State) (k : Input) : PhysicalTile 3 Label :=
  readerTile true s (inputBit k) (inputRole k)

private theorem inputLabel_key (s : State) (k : Input) :
    inputKey (inputLabel s k) = some (true,s,k) := by
  cases k <;> unfold inputLabel <;> split_ifs <;> rfl


/-- Tail wrapping preserves this namespace projection. -/
private theorem reader_key_raw (s : State) (b : Bool) (r : Role) (e : Direction 3) :
    (readerTile true s b r e).bind inputKey = (rawTile true s b r e).bind inputKey := by
  simp only [readerTile,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split_ifs
  · cases h : rawTile true s b r e <;> simp [h,inputKey]
  · rfl

private theorem reader_bl_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r zp = some (inputLabel s .bl)) :
    readerTile true s' b' r = receiver s .bl := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> simp [rawTile,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

private theorem reader_en_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r (xm) = some (inputLabel s (.en))) :
    readerTile true s' b' r = receiver s (.en) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b'  <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

private theorem reader_branch_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.branch b)) = some (inputLabel s (.branch b))) :
    readerTile true s' b' r = receiver s (.branch b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

private theorem reader_back_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (xp) = some (inputLabel s (.back b))) :
    readerTile true s' b' r = receiver s (.back b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

private theorem reader_low_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.low b)) = some (inputLabel s (.low b))) :
    readerTile true s' b' r = receiver s (.low b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

private theorem reader_receiver_unique (s s' : State) (b' : Bool) (k : Input) (r : Role)
    (hf : readerTile true s' b' r (inputFace k) = some (inputLabel s k)) :
    readerTile true s' b' r = receiver s k := by
  cases k with
  | bl => exact reader_bl_unique s s' b' r hf
  | en => exact reader_en_unique s s' b' r hf
  | branch b => exact reader_branch_unique s s' b' b r hf
  | back b => exact reader_back_unique s s' b' b r hf
  | low b => exact reader_low_unique s s' b' b r hf

/-- Every semantic reader input receives only its source reader role, over the
entire original odd station stock. Each namespace is classified separately. -/
theorem station_reader_receiver_unique (s : State) (k : Input)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (inputFace k) = some (inputLabel s k)) : t=receiver s k := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noInput s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_receiver_unique s s' b' k r hf
  · have hh := hn (inputFace k)
    rw [hf] at hh
    simp [inputLabel_key] at hh

private theorem receiver_input (s : State) (k : Input) :
    receiver s k (inputFace k) = some (inputLabel s k) := by
  cases k with
  | bl | en =>
    by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]
  | branch b | back b | low b =>
    cases b <;> by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]

/-- Complete typed odd-source fibres for the remaining five reader inputs. -/
theorem station_reader_fibre (s : State) (k : Input) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (inputFace k) (some (inputLabel s k)) =
      {receiver s k} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_reader_receiver_unique s k t ht hf
  · rintro rfl
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,inputBit k,readerPos (inputBit k) (inputRole k),?_⟩
      cases k <;> simp [receiver,stationPiece,nativePiece,readerPiece,inputRole]
    · exact receiver_input s k

end Tile.Construction.Prefix.ReaderRoute
#print axioms Tile.Construction.Prefix.ReaderRoute.station_reader_receiver_unique
#print axioms Tile.Construction.Prefix.ReaderRoute.station_reader_fibre
