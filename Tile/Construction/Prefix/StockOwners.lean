/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StockStation

@[expose] public section


/-!
# Owners of a Q6SER station label, from the label's parameters

`cand l` lists the rows that can carry the label `l`, read off the label constructor: a path label
names its path and edge index, a reader label its state, a transition label its transition, a guide
label its successor. The bucket of a label is `cand l` filtered by the face itself, and `tile_cand`
is the owner law: every row carrying `l` on some face is in `cand l`. It is proved per row
constructor by unfolding the source renderer at variable parameters; no row table is evaluated.

The many-owner case is the merge into a shared successor piece: `lo t 0` is emitted by the last
return tile of every transition into `t`, listed by `preds t` (a filter of the 894 driver
transitions).
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.StockStates

def storeLen (s : State) (b : Bool) : Nat := (rawStorePiece true s b).length
def retLen (s : State) (b : Bool) : Nat :=
  (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length

/-- The transitions into `t`. -/
def preds (t : State) : List (State × Bool) :=
  transitions.filter fun sb => (step sb.1 sb.2).2 == t

def storeRows (s : State) (b : Bool) : List Row :=
  .storeBridge s b :: (List.range (storeLen s b)).map (.store s b)

def retRows (s : State) (b : Bool) : List Row :=
  .retBridge s b :: (List.range (retLen s b)).map (.ret s b)

/-- The rows carrying the store bridge labels: the bridge tile and the store tiles at the two cells
around the cut (`shiftedStoreTile`). -/
def storeBridgeRows (s : State) (b : Bool) : List Row :=
  .storeBridge s b :: (List.range (storeLen s b)).filterMap fun i =>
    match (rawStorePiece true s b)[i]? with
    | some (q, _) =>
      if q = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 ∨
          q = pos (storeX true) (sourceStoreY (step s b).1) 2 then some (.store s b i) else none
    | none => none

/-- The rows carrying the return bridge labels: the bridge tile and the return tiles that cross the
cut (`shiftedReturnTile`). -/
def retBridgeRows (s : State) (b : Bool) : List Row :=
  .retBridge s b :: (List.range (retLen s b)).filterMap fun i =>
    if h : i < (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length then
      if crossesDown true (step s b).1 ⟨i, h⟩ || crossesIn true (step s b).1 ⟨i, h⟩ then
          some (.ret s b i)
      else none
    else none

theorem mem_storeBridgeRows {s : State} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece true s b)[i]? = some (q, t))
    (hq : q = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 ∨
      q = pos (storeX true) (sourceStoreY (step s b).1) 2) :
    Row.store s b i ∈ storeBridgeRows s b := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hlt, ?_⟩)
  simp only [hi]
  rw [if_pos hq]

theorem mem_retBridgeRows {s : State} {b : Bool} {i : Nat}
    (hi : i < (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length)
    (hc : crossesDown true (step s b).1 ⟨i, hi⟩ = true ∨ crossesIn true (step s b).1 ⟨i, hi⟩ =
        true) :
    Row.ret s b i ∈ retBridgeRows s b := by
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
  rw [dif_pos hi, if_pos (by rcases hc with hc | hc <;> simp [hc])]

def candNorth : NorthPort → List Row
  | .lo _ t _ => (List.finRange 5).map (.pre t) ++ [.fork t, .lo t false, .lo t true, .loTrig] ++
      (preds t).map fun sb => .ret sb.1 sb.2 (retLen sb.1 sb.2 - 1)
  | .ln _ s _ => (List.finRange 5).map (.pre s)
  | .bi _ s => (List.finRange 5).map (.pre s)
  | .cp _ s => (List.finRange 5).map (.pre s)
  | .branch _ s b => (List.finRange 5).map (.pre s) ++ (List.finRange 3).map (.branch s b)
  | .q _ s b => (List.finRange 3).map (.branch s b)
  | .d _ s b => (List.finRange 3).map (.branch s b)
  | .sa _ s b => (List.finRange 3).map (.branch s b) ++ [.store s b 0]
  | .store tr _ => (List.range 4).map (.store tr.current tr.readBit)
  | .northPath tr n => [.store tr.current tr.readBit (3 + n), .store tr.current tr.readBit (4 + n)]
  | .evenJog _ _ => []
  | .evenDrop _ _ => []
  | .oddRepair tr n =>
      let k := northRunCount tr.readBit (step tr.current tr.readBit).1
      [.store tr.current tr.readBit (4 + k + n), .store tr.current tr.readBit (5 + k + n)]
  | .returnPath tr n =>
      [.store tr.current tr.readBit (storeLen tr.current tr.readBit - 1),
       .ret tr.current tr.readBit n, .ret tr.current tr.readBit (n - 1)]
  | .bridge tr k _ =>
      if k.val = 0 then storeBridgeRows tr.current tr.readBit else
                          retBridgeRows tr.current tr.readBit

def candGuide (t : State) : GuidePort → List Row
  | .entrance => [.lo t false, .guide0 t false, .guide0 t true, .guide0Trig, .marker t 89]
  | .edge i =>
      (if i.val = 0 then [.guide0 t false, .guide0 t true, .guide0Trig]
       else [.guide t ⟨i.val - 1, by omega⟩]) ++ [.guide t ⟨i.val, by omega⟩]
  | .fork => [.guide t 61, .fork t]

def keyState : ResetKey → State
  | .complete => .done
  | .dormant s => s

/-- **Candidate owners of a label.** -/
def cand : Label → List Row
  | .north port => candNorth port
  | .downDown l => cand l
  | .entryRoute => []
  | .guide _ t port => candGuide t port
  | .resetStart _ key => [.fork (keyState key)]
  | .doubleIn _ s b => .double s b 0 :: storeRows s b
  | .doubleOut _ s b => .double s b 29 :: retRows s b
  | .doubleEdge _ s b i => [.double s b ⟨i.val, by omega⟩, .double s b ⟨i.val + 1, by omega⟩]
  | .markIn _ t => [.lo t true, .marker t 0]
  | .markEdge _ t i =>
      if h : i + 1 < 90 then [.marker t ⟨i, by omega⟩, .marker t ⟨i + 1, h⟩] else []
  | .backwriteIn => [.backwrite 0, .loTrig]
  | .backwriteEdge i => [.backwrite ⟨i.val, by omega⟩, .backwrite ⟨i.val + 1, by omega⟩]
  | .backwriteResume => [.backwrite 533, .guide0Trig]

/-! ## The owner law -/

theorem mem_transitions (s : State) (b : Bool) : (s, b) ∈ transitions := by
  unfold transitions
  refine List.mem_flatMap.mpr ⟨s, mem_allStates s, ?_⟩
  cases b <;> simp

theorem mem_preds (s : State) (b : Bool) : (s, b) ∈ preds (step s b).2 := by
  unfold preds
  exact List.mem_filter.mpr ⟨mem_transitions s b, by simp⟩

theorem cand_downDown (l : Label) : cand (.downDown l) = cand l := rfl

/-- Membership in a candidate list, by evaluating the list at variable parameters. -/
macro "cand_mem" : tactic =>
  `(tactic| first
    | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
    | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
       (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega))

theorem rawTile_cand_pre (s : State) (b : Bool) (r : Fin 5) {e : Direction 3} {l : Label}
    (h : rawTile true s b (preRole r) e = some l) : Row.pre s r ∈ cand l := by
  unfold preRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> cand_mem

theorem rawTile_cand_branch (s : State) (b : Bool) (r : Fin 3) {e : Direction 3} {l : Label}
    (h : rawTile true s b (branchRole r) e = some l) : Row.branch s b r ∈ cand l := by
  unfold branchRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> cand_mem

/-- A reader face is a raw face, possibly wrapped by `downDown` (same candidates). -/
theorem readerTile_raw {s : State} {b : Bool} {role : Role} {e : Direction 3} {l : Label}
    (h : readerTile true s b role e = some l) :
    ∃ l', rawTile true s b role e = some l' ∧ cand l = cand l' := by
  unfold readerTile at h
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false] at h
  split_ifs at h
  · cases hr : rawTile true s b role e with
    | none => simp [hr] at h
    | some l' =>
      rw [hr] at h
      cases h
      exact ⟨l', rfl, rfl⟩
  · exact ⟨l, h, rfl⟩

theorem pre_cand (s : State) (r : Fin 5) (e : Direction 3) (l : Label)
    (h : tile (.pre s r) e = some l) : Row.pre s r ∈ cand l := by
  obtain ⟨l', h', hc⟩ := readerTile_raw h
  rw [hc]; exact rawTile_cand_pre s false r h'

theorem branch_cand (s : State) (b : Bool) (r : Fin 3) (e : Direction 3) (l : Label)
    (h : tile (.branch s b r) e = some l) : Row.branch s b r ∈ cand l := by
  obtain ⟨l', h', hc⟩ := readerTile_raw h
  rw [hc]; exact rawTile_cand_branch s b r h'

/-- `wrapNative` keeps candidates. -/
theorem wrapNative_raw {s : State} {t : PhysicalTile 3 Label} {e : Direction 3} {l : Label}
    (h : wrapNative s t e = some l) : ∃ l', t e = some l' ∧ cand l = cand l' := by
  unfold wrapNative at h
  split_ifs at h
  · beta_reduce at h
    cases ht : t e with
    | none => simp [ht] at h
    | some l' => rw [ht] at h; cases h; exact ⟨l', rfl, rfl⟩
  · exact ⟨l, h, rfl⟩

theorem double_cand (s : State) (b : Bool) (i : Fin 30) (e : Direction 3) (l : Label)
    (h : tile (.double s b i) e = some l) : Row.double s b i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, doubleTile] at h
  split_ifs at h <;> cases h
  · unfold doubleIncoming; split_ifs <;> cand_mem
  · unfold doubleOutgoing; split_ifs <;> cand_mem

theorem marker_cand (t : State) (i : Fin 90) (e : Direction 3) (l : Label)
    (h : tile (.marker t i) e = some l) : Row.marker t i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, markerTile] at h
  split_ifs at h <;> cases h
  · unfold markerIncoming; split_ifs with h0
    · cand_mem
    · simp only [cand]; rw [dif_pos (by omega)]; cand_mem
  · unfold markerOutgoing; split_ifs with h0
    · simp only [cand]; rw [dif_pos h0]; cand_mem
    · cand_mem

theorem backwrite_cand (i : Fin 534) (e : Direction 3) (l : Label)
    (h : tile (.backwrite i) e = some l) : Row.backwrite i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, Tile.Construction.Prefix.Backwrite.backwriteTile] at h
  split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Backwrite.incoming; split_ifs <;> cand_mem
  · unfold Tile.Construction.Prefix.Backwrite.outgoing; split_ifs <;> cand_mem

theorem guide_cand (t : State) (i : Fin 62) (e : Direction 3) (l : Label)
    (h : tile (.guide t i) e = some l) : Row.guide t i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, Tile.Construction.Prefix.Guide.guideTile] at h
  split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Guide.incoming; split_ifs <;> cand_mem
  · unfold Tile.Construction.Prefix.Guide.outgoing; split_ifs <;> cand_mem

theorem guide0_cand_of (t : State) (c : Fin 3) (row : Row) {e : Direction 3} {l : Label}
    (h : guide0Tile t c e = some l)
    (hent : row ∈ cand (.guide true t .entrance))
    (hedge : row ∈ cand (.guide true t (.edge 0)))
    (hres : c.val = 2 → row ∈ cand .backwriteResume) : row ∈ cand l := by
  simp only [guide0Tile, Tile.Construction.Prefix.Guide.guideTile,
      Tile.Construction.Prefix.Guide.incoming,
    Tile.Construction.Prefix.Guide.outgoing] at h
  split_ifs at h <;> cases h <;>
    first | exact hent | exact hedge | exact hres (by omega) | (exfalso; omega)

theorem guide0_cand (t : State) (tail : Bool) (e : Direction 3) (l : Label)
    (h : tile (.guide0 t tail) e = some l) : Row.guide0 t tail ∈ cand l := by
  simp only [tile] at h
  refine guide0_cand_of t _ _ h ?_ ?_ ?_
  · cases tail <;> simp [cand, candGuide]
  · cases tail <;> simp [cand, candGuide]
  · cases tail <;> simp

theorem guide0Trig_cand (e : Direction 3) (l : Label)
    (h : tile .guide0Trig e = some l) : Row.guide0Trig ∈ cand l := by
  simp only [tile] at h
  exact guide0_cand_of _ _ _ h (by simp [cand, candGuide]) (by simp [cand, candGuide])
    (fun _ => by simp [cand])

theorem loOriginal_cand (t : State) (c : Fin 3) (row : Row) {e : Direction 3} {l : Label}
    (h : loOriginal t c e = some l)
    (hlo : ∀ n, row ∈ cand (.north (.lo true t n))) : row ∈ cand l := by
  unfold loOriginal at h
  split_ifs at h
  · beta_reduce at h
    cases hr : loRaw t e with
    | none => simp [hr] at h
    | some l' =>
      rw [hr] at h
      cases h
      simp only [loRaw, tile2] at hr
      split_ifs at hr <;> cases hr <;> exact hlo _
  · simp only [loRaw, tile2] at h
    split_ifs at h <;> cases h <;> exact hlo _

theorem loTile_cand_of (t : State) (c : Fin 3) (row : Row) {e : Direction 3} {l : Label}
    (h : loTile t c e = some l)
    (hlo : ∀ n, row ∈ cand (.north (.lo true t n)))
    (hent : c.val = 0 → row ∈ cand (.guide true t .entrance))
    (hmark : c.val = 1 → row ∈ cand (.markIn true t))
    (hbw : c.val = 2 → row ∈ cand .backwriteIn) : row ∈ cand l := by
  simp only [loTile] at h
  split_ifs at h <;>
    first
    | (cases h; first | exact hent (by omega) | exact hmark (by omega) | exact hbw (by omega))
    | cases h
    | exact loOriginal_cand t c row h hlo

theorem lo_cand (t : State) (tail : Bool) (e : Direction 3) (l : Label)
    (h : tile (.lo t tail) e = some l) : Row.lo t tail ∈ cand l := by
  simp only [tile] at h
  refine loTile_cand_of t _ _ h (fun n => ?_) (fun _ => ?_) (fun _ => ?_) (fun hc => ?_)
  · cases tail <;> simp [cand, candNorth]
  · cases tail <;> simp_all [cand, candGuide]
  · cases tail <;> simp_all [cand]
  · cases tail <;> simp at hc

theorem loTrig_cand (e : Direction 3) (l : Label)
    (h : tile .loTrig e = some l) : Row.loTrig ∈ cand l := by
  simp only [tile] at h
  refine loTile_cand_of _ _ _ h (fun n => ?_) (fun hc => ?_) (fun hc => ?_) (fun _ => ?_)
  · simp [cand, candNorth]
  · simp at hc
  · simp at hc
  · simp [cand]

theorem fork_cand (t : State) (e : Direction 3) (l : Label)
    (h : tile (.fork t) e = some l) : Row.fork t ∈ cand l := by
  simp only [tile, forkTileOf] at h
  split_ifs at h <;> cases h
  · simp [cand, candGuide]
  · simp [cand, candNorth]
  · simp only [cand, resetKey]; split_ifs with hd
    · subst hd; simp [keyState]
    · simp [keyState]

/-! ### Store and return rows -/

theorem storeLen_eq (s : State) (b : Bool) :
    storeLen s b = northRunCount b (step s b).1 + 10 := by
  simp [storeLen, rawStorePiece, oddTerminal]

/-- The tiles of the raw store piece, by index. -/
theorem rawStore_cand (s : State) (b : Bool) (i : Nat) (q : Position 3) (t : PhysicalTile 3 Label)
    (hi : (rawStorePiece true s b)[i]? = some (q, t)) {e : Direction 3} {l : Label}
    (h : t e = some l) : Row.store s b i ∈ cand l := by
  have hk := storeLen_eq s b
  simp only [rawStorePiece, if_true, List.cons_append, List.nil_append] at hi
  match i, hi with
  | 0, hi =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startTile, if_true, tile2] at h
    split_ifs at h <;> cases h <;> cand_mem
  | 1, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startSecondTile, tile2] at h
    split_ifs at h <;> cases h <;> cand_mem
  | 2, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [bridgeStartTile, tile2] at h
    split_ifs at h <;> cases h <;> cand_mem
  | 3, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [northCornerTile, tile2] at h
    split_ifs at h <;> cases h <;> cand_mem
  | j + 4, hi =>
    simp only [List.getElem?_cons_succ] at hi
    by_cases hj : j < northRunCount b (step s b).1
    · rw [List.getElem?_append_left (by simpa using hj)] at hi
      simp at hi
      obtain ⟨a, ha, -, rfl⟩ := hi
      obtain ⟨_, ha⟩ := List.getElem?_eq_some_iff.mp ha
      simp only [List.getElem_finRange] at ha
      subst ha
      simp only [northRunTile, tile2] at h
      split_ifs at h <;> cases h <;> cand_mem
    · obtain ⟨m, rfl⟩ : ∃ m, j = northRunCount b (step s b).1 + m :=
        ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [List.getElem?_append_right (by simp)] at hi
      simp [oddTerminal] at hi
      match m, hi with
      | 0, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> cand_mem
      | 1, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> cand_mem
      | 2, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> cand_mem
      | 3, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> cand_mem
      | 4, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> cand_mem
      | 5, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> cand_mem
      | _ + 6, hi => simp at hi

theorem store_mem_storeRows {s : State} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece true s b)[i]? = some (q, t)) :
    Row.store s b i ∈ storeRows s b := by
  have := (List.getElem?_eq_some_iff.mp hi).1
  simp [storeRows, storeLen]
  omega

theorem store_cand (s : State) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.store s b i) e = some l) : Row.store s b i ∈ cand l := by
  simp only [tile, storeTile] at h
  rcases hr : (rawStorePiece true s b)[i]? with _ | ⟨q, t⟩ <;> simp only [hr] at h
  · simp [blank] at h
  · have hmem := store_mem_storeRows hr
    simp only [nativeStoreTile] at h
    split_ifs at h
    · cases h; simp only [cand]; exact List.mem_cons_of_mem _ hmem
    · obtain ⟨l', h', hc⟩ := wrapNative_raw h
      rw [hc]
      simp only [shiftedStoreTile] at h'
      split_ifs at h' with hb1 hb2
      · cases h'; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inl hb1.1)
      · cases h'; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inr hb2.1)
      · exact rawStore_cand s b i q t hr h'

theorem storeBridge_cand (s : State) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.storeBridge s b) e = some l) : Row.storeBridge s b ∈ cand l := by
  simp only [tile, nativeStoreTile] at h
  split_ifs at h
  · cases h; simp [cand, storeRows]
  · obtain ⟨l', h', hc⟩ := wrapNative_raw h
    rw [hc]
    simp only [storeBridge, tile2] at h'
    split_ifs at h' <;> cases h' <;> simp [cand, candNorth, storeBridgeRows, transition]

theorem ret_cand (s : State) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret s b i) e = some l) : Row.ret s b i ∈ cand l := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · have hmem : Row.ret s b i ∈ retRows s b := by simp [retRows, retLen]; omega
    simp only [nativeReturnTile] at h
    split_ifs at h
    · cases h; simp only [cand]; exact List.mem_cons_of_mem _ hmem
    · obtain ⟨l', h', hc⟩ := wrapNative_raw h
      rw [hc]
      simp only [shiftedReturnTile] at h'
      split_ifs at h' with hc1 hc2
      · cases h'; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inl hc1.1)
      · cases h'; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inr hc2.1)
      · simp only [Tile.Construction.Prefix.NativeReturn.returnTile] at h'
        split_ifs at h' with h5 h6 h7 <;> cases h'
        · cand_mem
        · cand_mem
        · simp only [cand, candNorth, List.mem_append, List.mem_map]
          right
          exact ⟨(s, b), mem_preds s b, by simp [retLen]; omega⟩
  · simp [blank] at h

theorem retBridge_cand (s : State) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.retBridge s b) e = some l) : Row.retBridge s b ∈ cand l := by
  simp only [tile, nativeReturnTile] at h
  split_ifs at h
  · cases h; simp [cand, retRows]
  · obtain ⟨l', h', hc⟩ := wrapNative_raw h
    rw [hc]
    simp only [returnBridge, tile2] at h'
    split_ifs at h' <;> cases h' <;> simp [cand, candNorth, retBridgeRows, transition]

/-- **The owner law**: every row carrying a label on some face is a candidate of that label. -/
theorem tile_cand (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) : r ∈ cand l := by
  cases r with
  | pre s i => exact pre_cand s i e l h
  | branch s b i => exact branch_cand s b i e l h
  | store s b i => exact store_cand s b i e l h
  | storeBridge s b => exact storeBridge_cand s b e l h
  | double s b i => exact double_cand s b i e l h
  | ret s b i => exact ret_cand s b i e l h
  | retBridge s b => exact retBridge_cand s b e l h
  | lo t tail => exact lo_cand t tail e l h
  | loTrig => exact loTrig_cand e l h
  | marker t i => exact marker_cand t i e l h
  | backwrite i => exact backwrite_cand i e l h
  | guide0 t tail => exact guide0_cand t tail e l h
  | guide0Trig => exact guide0Trig_cand e l h
  | guide t i => exact guide_cand t i e l h
  | fork t => exact fork_cand t e l h

/-! ## Candidates by face

The predecessor return rows of `cand (lo t k)` (one per transition into `t`) carry their `lo` label
only on face `xp`, the step from the last return point to the LO tail. Splitting them off
(`predsPart`) lets the stock look them up only for that face. -/

def candNorthCore : NorthPort → List Row
  | .lo _ t _ => (List.finRange 5).map (.pre t) ++ [.fork t, .lo t false, .lo t true, .loTrig]
  | port => candNorth port

def predsNorth : NorthPort → List Row
  | .lo _ t _ => (preds t).map fun sb => .ret sb.1 sb.2 (retLen sb.1 sb.2 - 1)
  | _ => []

/-- The candidates of a label other than the predecessor return rows. -/
def candCore : Label → List Row
  | .north port => candNorthCore port
  | .downDown l => candCore l
  | l => cand l

/-- The predecessor return rows among the candidates of a label. -/
def predsPart : Label → List Row
  | .north port => predsNorth port
  | .downDown l => predsPart l
  | _ => []

theorem cand_eq (l : Label) : cand l = candCore l ++ predsPart l := by
  induction l with
  | north port => cases port <;> first | rfl | exact (List.append_nil _).symm
  | downDown l ih => exact ih
  | _ => exact (List.append_nil _).symm

theorem predsPart_ret {l : Label} {r : Row} (h : r ∈ predsPart l) :
    ∃ s b, r = .ret s b (retLen s b - 1) := by
  induction l with
  | north port =>
    cases port <;> simp only [predsPart, predsNorth, List.not_mem_nil] at h
    obtain ⟨sb, -, rfl⟩ := List.mem_map.mp h
    exact ⟨sb.1, sb.2, rfl⟩
  | downDown l ih => exact ih h
  | _ => simp [predsPart] at h

/-- The last return tile meets the LO tail on face `xp`. -/
theorem lastFace (w : Bool) (i : Fin (Tile.Construction.Prefix.NativeReturn.returnPoints true
    w).length)
    (h : ¬ i.val + 1 < (Tile.Construction.Prefix.NativeReturn.returnPoints true w).length) :
    Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.NativeReturn.returnPoint
        true w i)
      (Tile.Construction.Prefix.NativeReturn.successor true w i) = xp := by
  revert i h
  cases w <;> decide

theorem wrapNative_preds {s : State} {t : PhysicalTile 3 Label} {e : Direction 3} {l : Label}
    (h : wrapNative s t e = some l) : ∃ l', t e = some l' ∧ predsPart l = predsPart l' := by
  unfold wrapNative at h
  split_ifs at h
  · beta_reduce at h
    cases ht : t e with
    | none => simp [ht] at h
    | some l' => rw [ht] at h; cases h; exact ⟨l', rfl, rfl⟩
  · exact ⟨l, h, rfl⟩

/-- A return row carrying a label with predecessor rows carries it on face `xp`. -/
theorem ret_face_xp (s : State) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret s b i) e = some l) (hp : predsPart l ≠ []) : e = xp := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · simp only [nativeReturnTile] at h
    split_ifs at h
    · cases h; exact (hp rfl).elim
    · obtain ⟨l', h', hc⟩ := wrapNative_preds h
      rw [hc] at hp
      simp only [shiftedReturnTile] at h'
      split_ifs at h' with hc1 hc2
      · cases h'; exact (hp rfl).elim
      · cases h'; exact (hp rfl).elim
      · simp only [Tile.Construction.Prefix.NativeReturn.returnTile] at h'
        split_ifs at h' with h5 h6 h7 <;> cases h'
        · exact (hp rfl).elim
        · exact (hp rfl).elim
        · subst h6; exact lastFace _ _ h7
  · simp [blank] at h

/-- **The owner law by face**: a row carrying `l` on face `e` is a core candidate of `l`, or one of
its predecessor return rows and then `e = xp`. -/
theorem tile_cand_face (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) :
    r ∈ candCore l ∨ (e = xp ∧ r ∈ predsPart l) := by
  have hc := tile_cand r e l h
  rw [cand_eq, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl hc
  · obtain ⟨s, b, rfl⟩ := predsPart_ret hc
    exact Or.inr ⟨ret_face_xp s b _ e l h (List.ne_nil_of_mem hc), hc⟩

end Tile.Construction.Prefix.StockStation
