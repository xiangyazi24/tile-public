/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ResetReceivers
public import Tile.Construction.Prefix.OddCoverage

@[expose] public section


/-! Source receiver classification for the odd station schedule. The first
route edge is LU to LN. Its receiver must be classified over the entire
original station family, including all patched non-reader pieces. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.StationRouteReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

/-- Retain reader LN identities through the private tail wrapper. This
projection is used only to exclude non-reader source labels. -/
def lnKey : Label → Option (Parity × State × Fin 2)
  | .north (.ln p s i) => some (p,s,i)
  | .downDown l => lnKey l
  | _ => none

/-- Every face avoids the LN namespace, even through tail wrapping. -/
def NoLN (t : PhysicalTile 3 Label) : Prop :=
  ∀ e, (t e).bind lnKey = none

private theorem wrap_noLN (s : State) (t : PhysicalTile 3 Label)
    (h : NoLN t) : NoLN (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, lnKey] using h e
  · exact h e

private theorem rawStore_noLN (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoLN (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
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

private theorem shiftedStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

private theorem nativeStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

private theorem shiftedStore_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoLN (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noLN
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoLN t₀ := by
    have hh := rawStore_noLN s b a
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
      exact shiftedStoreTile_noLN s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLN s b q₀ t₀ ht

private theorem returnTile_noLN (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoLN (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturnTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

private theorem shiftedReturn_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoLN (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noLN
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noLN s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noLN s b i

private theorem nativeLoTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

private theorem shiftedLo_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoLN (nativeLoTile true s b q t) := by
  apply nativeLoTile_noLN
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

private theorem double_noLN (s : State) (b : Bool) (i : Fin 30) :
    NoLN (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem marker_noLN (s : State) (i : Fin 90) :
    NoLN (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noLN (i : Fin 534) :
    NoLN (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem guide_noLN (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLN (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noLN (s : State) (b : Bool) :
    NoLN (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

private theorem native_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noLN s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLN s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noLN s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noLN s b q0 t0 hm

/-- Every actual station source tile is a reader role or avoids the LN
namespace on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noLN s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noLN (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noLN i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noLN s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noLN s b

/-- The actual LU output/LN input label, including the tail wrapper. -/
def lnPort (s : State) : Label :=
  if hasTail s then .downDown (.north (.ln true s 0)) else .north (.ln true s 0)

private theorem lnPort_key (s : State) : lnKey (lnPort s) = some (true,s,0) := by
  unfold lnPort
  split_ifs <;> rfl

/-- The source reader xm face carries only the LN0 or LN1 reader keys. -/
theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xm).bind lnKey =
      match r with
      | .ln => some (true,s,0)
      | .pb => some (true,s,1)
      | _ => none := by
  cases r <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerTile, rawTile, ht, lnKey, xm, xp, ym, yp, zm, zp]

private theorem reader_ln_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (lnPort s)) :
    readerTile true s' b' r = readerTile true s b .ln := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, lnPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- Every source station tile receiving the LU port on xm is the LN tile.
Non-reader source components are eliminated by a namespace projection;
reader roles are classified structurally, preserving physical aliases. -/
theorem station_ln_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (lnPort s)) : t = readerTile true s b .ln := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_ln_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [lnPort_key] at hh

/-- Exact first-edge receiving fibre in the entire canonical typed odd
station family. There is no cross-family containment premise. -/
theorem station_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (lnPort s)) =
      {readerTile true s b .ln} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_ln_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .ln,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile lnPort
      split_ifs <;> simp_all [xm, xp, zm]

/-- The second reader edge, from LN to PB, uses the other LN namespace port. -/
def pbPort (s : State) : Label :=
  if hasTail s then .downDown (.north (.ln true s 1)) else .north (.ln true s 1)

private theorem pbPort_key (s : State) : lnKey (pbPort s) = some (true,s,1) := by
  unfold pbPort
  split_ifs <;> rfl

private theorem reader_pb_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (pbPort s)) :
    readerTile true s' b' r = readerTile true s b .pb := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, pbPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- The LN-to-PB receiver is unique throughout the original typed station
family, using the same source-component exclusion as the first reader edge. -/
theorem station_pb_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (pbPort s)) : t = readerTile true s b .pb := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_pb_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [pbPort_key] at hh

/-- Exact second-edge receiving fibre, scoped to the canonical typed odd
station stock rather than any extended runtime inventory. -/
theorem station_pb_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (pbPort s)) =
      {readerTile true s b .pb} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_pb_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .pb,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile pbPort
      split_ifs <;> simp_all [xm, xp, zm]

end Tile.Construction.Prefix.StationRouteReceivers
#print axioms Tile.Construction.Prefix.StationRouteReceivers.station_ln_receiver_unique
#print axioms Tile.Construction.Prefix.StationRouteReceivers.station_ln_fibre


#print axioms Tile.Construction.Prefix.StationRouteReceivers.station_pb_receiver_unique
#print axioms Tile.Construction.Prefix.StationRouteReceivers.station_pb_fibre
