/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeStation
public import Tile.Construction.Prefix.StockStates

@[expose] public section


/-!
# The PROBE6 station rows of the stock, by rule, and their owner law

The 17,258 PROBE6 rows are the distinct tiles of `Tile.Construction.Prefix.ProbeStation.stationPiece
p s b` over both parities, the 47 countdown states and both read bits. As for the Q6SER stations
(`Tile.Construction.Prefix.StockStation`), a tile is one row named by the parameters its labels
mention: the reader prefix `(p, s)`, the native part of the transition `(p, s, b)`, and the LO tail,
guide and fork of the successor `(p, t)`. `cand` lists the candidate owners of a label from its
constructor, and `tile_cand` is the owner law.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbe

open Tile.Construction.Prefix.StockStates (wcode wdec wdec_wcode wcode_lt prefix_length)
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Prefix.ProbeStore
open Tile.Construction.Prefix.ProbeStationShift Tile.Construction.Prefix.ProbeStation

abbrev PState := Tile.Construction.Prefix.ProbeState.State

/-! ## States as numbers -/

/-- Constructor kind of a countdown state. -/
def kindCode : PState → Nat
  | .head => 0 | .bad => 1 | .start _ => 2 | .digits0 _ => 3
  | .digits1 b _ => 4 + (if b then 1 else 0) | .ending b _ => 6 + (if b then 1 else 0)
  | .done b => 8 + (if b then 1 else 0)

def word : PState → Word
  | .head => [] | .bad => [] | .start p => p.1 | .digits0 p => p.1
  | .digits1 _ p => p.1 | .ending _ p => p.1 | .done _ => []

/-- Build a prefix-carrying countdown state from its word. -/
def mkQ (words : Finset Word) (w : Word) (k : Prefix words → PState) : Option PState :=
  if h : w ∈ prefixes words then some (k ⟨w, h⟩) else none

theorem mkQ_some {words : Finset Word} (p : Prefix words) (k : Prefix words → PState) :
    mkQ words p.1 k = some (k p) := by
  simp [mkQ, p.2]

def mk (k : Nat) (w : Word) : Option PState :=
  if k = 0 then some .head else if k = 1 then some .bad
  else if k = 2 then mkQ startWords w .start
  else if k = 3 then mkQ bitWords w .digits0
  else if k = 4 then mkQ bitOrZeroSeparator w (.digits1 false)
  else if k = 5 then mkQ bitOrZeroSeparator w (.digits1 true)
  else if k = 6 then mkQ endWords w (.ending false)
  else if k = 7 then mkQ endWords w (.ending true)
  else if k = 8 then some (.done false) else if k = 9 then some (.done true) else none

def encP (s : PState) : Nat := kindCode s * 63 + wcode (word s)

def decP (n : Nat) : Option PState :=
  match mk (n / 63) (wdec 5 (n % 63)) with
  | some s => if encP s = n then some s else none
  | none => none

theorem word_lt (s : PState) : wcode (word s) < 63 := by
  cases s <;> first | exact wcode_lt _ | simp [word, wcode]

theorem word_length (s : PState) : (word s).length ≤ 5 := by
  cases s <;> simp only [word] <;> first | exact prefix_length _ | simp

theorem mk_kind_word (s : PState) : mk (kindCode s) (word s) = some s := by
  cases s with
  | done b => cases b <;> rfl
  | digits1 b p => cases b <;> simp [mk, kindCode, word, mkQ_some]
  | ending b p => cases b <;> simp [mk, kindCode, word, mkQ_some]
  | _ => simp [mk, kindCode, word, mkQ_some]

theorem kindCode_lt (s : PState) : kindCode s < 10 := by
  cases s <;> simp only [kindCode] <;> (try split_ifs) <;> omega

theorem decP_encP (s : PState) : decP (encP s) = some s := by
  have hl := word_lt s
  have hd : encP s / 63 = kindCode s := by unfold encP; omega
  have hm : encP s % 63 = wcode (word s) := by unfold encP; omega
  unfold decP
  rw [hd, hm, wdec_wcode _ 5 (word_length s), mk_kind_word]
  simp

theorem encP_lt (s : PState) : encP s < 10 * 63 := by
  have := kindCode_lt s
  have := word_lt s
  unfold encP; omega

/-- All countdown states. -/
def allStates : List PState := (List.range (10 * 63)).filterMap decP

theorem mem_allStates (s : PState) : s ∈ allStates :=
  List.mem_filterMap.mpr ⟨encP s, List.mem_range.mpr (encP_lt s), decP_encP s⟩

/-! ## Rows -/

/-- A PROBE6 station row. -/
inductive Row where
  | pre (p : Bool) (s : PState) (r : Fin 5)
  | branch (p : Bool) (s : PState) (b : Bool) (r : Fin 3)
  | store (p : Bool) (s : PState) (b : Bool) (i : Nat)
  | storeBridge (p : Bool) (s : PState) (b : Bool)
  | ret (p : Bool) (s : PState) (b : Bool) (i : Nat)
  | retBridge (p : Bool) (s : PState) (b : Bool)
  | lo (p : Bool) (t : PState) (k : Fin 3)
  | guide (p : Bool) (t : PState) (i : Fin 63)
  | fork (p : Bool) (t : PState)
  deriving DecidableEq

def preRole (r : Fin 5) : ReaderRole :=
  if r.val = 0 then .lu else if r.val = 1 then .ln else if r.val = 2 then .pb
  else if r.val = 3 then .bl else .en

def branchRole (r : Fin 3) : ReaderRole :=
  if r.val = 0 then .branch else if r.val = 1 then .branchBack else .branchLow

def blank : PhysicalTile 3 Label := fun _ => none

def storeTile (p : Bool) (s : PState) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  match (rawStorePiece p s b)[i]? with
  | some (q, t) => shiftedStoreTile p s b q t
  | none => blank

def retTile (p : Bool) (s : PState) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  if h : i < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length then
    shiftedReturnTile p s b ⟨i, h⟩
  else blank

/-- LO tail tile `k` of the successor `t` (odd: one tile; even: three), with the station's guide
junction on the tile at `pos 7 1 0` (`nativeLoTile`). -/
def loTile (p : Bool) (t : PState) (k : Fin 3) : PhysicalTile 3 Label := fun e =>
  if p || k.val = 2 then
    (if e = zp then none else if e = xp then some (.guide p t .entrance)
     else if e = xm then some (.north (.lo p t (if p then 0 else 2))) else none)
  else if e = xm then some (.north (.lo p t k.val))
  else if e = xp then some (.north (.lo p t (k.val + 1))) else none

def forkTileOf (p : Bool) (t : PState) : PhysicalTile 3 Label := fun e =>
  if e = xm then some (.guide p t .fork)
  else if e = zp then some (.north (.lo p t 3))
  else if e = yp then some (.resetStart p (resetKey t))
  else none

/-- **The tile of a row.** -/
def tile : Row → PhysicalTile 3 Label
  | .pre p s r => rawTile p s false (preRole r)
  | .branch p s b r => rawTile p s b (branchRole r)
  | .store p s b i => storeTile p s b i
  | .storeBridge p s b => (storeBridge p s b).2
  | .ret p s b i => retTile p s b i
  | .retBridge p s b => (returnBridge p s b).2
  | .lo p t k => loTile p t k
  | .guide p t i => Tile.Construction.Prefix.ProbeGuide.guideTile p t i
  | .fork p t => forkTileOf p t

def storeLen (p : Bool) (s : PState) (b : Bool) : Nat := (rawStorePiece p s b).length
def retLen (p : Bool) (s : PState) (b : Bool) : Nat :=
  (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length

def nativeRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  (List.finRange 3).map (.branch p s b) ++
  (List.range (storeLen p s b)).map (.store p s b) ++ [.storeBridge p s b] ++
  (List.range (retLen p s b)).map (.ret p s b) ++ [.retBridge p s b]

def transitions : List (Bool × PState × Bool) :=
  [false, true].flatMap fun p => allStates.flatMap fun s => [(p, s, false), (p, s, true)]

def isSucc (t : PState) : Bool := transitions.any fun x => (step x.2.1 x.2.2).2 == t

def succRows (p : Bool) (t : PState) : List Row :=
  if isSucc t then
    (if p then [.lo p t 0] else (List.finRange 3).map (.lo p t)) ++
    (List.finRange 63).map (.guide p t) ++ [.fork p t]
  else []

/-- All PROBE6 rows (the enumeration the numbering follows). -/
def rows : List Row :=
  [false, true].flatMap fun p =>
    allStates.flatMap (fun s => (List.finRange 5).map (.pre p s)) ++
    allStates.flatMap (fun s => nativeRows p s false ++ nativeRows p s true) ++
    allStates.flatMap (succRows p)

/-! ## Candidate owners -/

def preds (p : Bool) (t : PState) : List (PState × Bool) :=
  (transitions.filter fun x => x.1 == p && (step x.2.1 x.2.2).2 == t).map Prod.snd

def storeRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .storeBridge p s b :: (List.range (storeLen p s b)).map (.store p s b)

def retRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .retBridge p s b :: (List.range (retLen p s b)).map (.ret p s b)

/-- The rows carrying the store bridge labels: the bridge tile and the store tiles at the two cells
around the cut (`shiftedStoreTile`). -/
def storeBridgeRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .storeBridge p s b :: (List.range (storeLen p s b)).filterMap fun i =>
    match (rawStorePiece p s b)[i]? with
    | some (q, _) =>
      if q = pos (storeX p) (sourceStoreY (step s b).1 - 1) 2 ∨
          q = pos (storeX p) (sourceStoreY (step s b).1) 2 then some (.store p s b i) else none
    | none => none

/-- The rows carrying the return bridge labels: the bridge tile and the return tiles that cross the
cut. -/
def retBridgeRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .retBridge p s b :: (List.range (retLen p s b)).filterMap fun i =>
    if h : i < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length then
      if crossesDown p (step s b).1 ⟨i, h⟩ || crossesIn p (step s b).1 ⟨i, h⟩ then
          some (.ret p s b i)
      else none
    else none

theorem mem_storeBridgeRows {p : Bool} {s : PState} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece p s b)[i]? = some (q, t))
    (hq : q = pos (storeX p) (sourceStoreY (step s b).1 - 1) 2 ∨
      q = pos (storeX p) (sourceStoreY (step s b).1) 2) :
    Row.store p s b i ∈ storeBridgeRows p s b := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hlt, ?_⟩)
  simp only [hi]
  rw [if_pos hq]

theorem mem_retBridgeRows {p : Bool} {s : PState} {b : Bool} {i : Nat}
    (hi : i < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length)
    (hc : crossesDown p (step s b).1 ⟨i, hi⟩ = true ∨ crossesIn p (step s b).1 ⟨i, hi⟩ = true) :
    Row.ret p s b i ∈ retBridgeRows p s b := by
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
  rw [dif_pos hi, if_pos (by rcases hc with hc | hc <;> simp [hc])]

def candNorth : NorthPort → List Row
  | .lo p t _ => (List.finRange 5).map (.pre p t) ++ [.fork p t] ++
                  (List.finRange 3).map (.lo p t) ++
      (preds p t).map fun sb => .ret p sb.1 sb.2 (retLen p sb.1 sb.2 - 1)
  | .ln p s _ => (List.finRange 5).map (.pre p s)
  | .bi p s => (List.finRange 5).map (.pre p s)
  | .cp p s => (List.finRange 5).map (.pre p s)
  | .branch p s b => (List.finRange 5).map (.pre p s) ++ (List.finRange 3).map (.branch p s b)
  | .q p s b => (List.finRange 3).map (.branch p s b)
  | .d p s b => (List.finRange 3).map (.branch p s b)
  | .sa p s b => (List.finRange 3).map (.branch p s b) ++ [.store p s b 0]
  | .store tr _ => (List.range 4).map (.store tr.parity tr.current tr.readBit)
  | .northPath tr n =>
      let st := if tr.parity then 4 else 3
      [.store tr.parity tr.current tr.readBit (st - 1 + n), .store tr.parity tr.current tr.readBit
          (st + n)]
  | .evenJog tr _ => storeRows tr.parity tr.current tr.readBit
  | .evenDrop tr _ => storeRows tr.parity tr.current tr.readBit
  | .oddRepair tr _ => storeRows tr.parity tr.current tr.readBit
  | .returnPath tr n =>
      [.store tr.parity tr.current tr.readBit (storeLen tr.parity tr.current tr.readBit - 1),
       .ret tr.parity tr.current tr.readBit n, .ret tr.parity tr.current tr.readBit (n - 1)]
  | .bridge tr k _ =>
      if k.val = 0 then storeBridgeRows tr.parity tr.current tr.readBit
      else retBridgeRows tr.parity tr.current tr.readBit

def candGuide (p : Bool) (t : PState) : GuidePort → List Row
  | .entrance => (List.finRange 3).map (.lo p t) ++ [.guide p t 0]
  | .edge i => [.guide p t ⟨i.val, by omega⟩, .guide p t ⟨i.val + 1, by omega⟩]
  | .fork => [.guide p t 62, .fork p t]

def keyState : ResetKey → PState
  | .continueKey => .done false
  | .terminalKey => .done true
  | .dormant s => s

def cand : Label → List Row
  | .north port => candNorth port
  | .guide p t port => candGuide p t port
  | .resetStart p key => [.fork p (keyState key)]

/-! ## The owner law -/

macro "cand_mem" : tactic =>
  `(tactic| first
    | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
    | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
       (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega))

theorem mem_transitions (p : Bool) (s : PState) (b : Bool) : (p, s, b) ∈ transitions := by
  unfold transitions
  refine List.mem_flatMap.mpr ⟨p, by cases p <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨s, mem_allStates s, ?_⟩
  cases b <;> simp

theorem mem_preds (p : Bool) (s : PState) (b : Bool) : (s, b) ∈ preds p (step s b).2 := by
  unfold preds
  exact List.mem_map.mpr ⟨(p, s, b), List.mem_filter.mpr ⟨mem_transitions p s b, by simp⟩, rfl⟩

theorem pre_cand (p : Bool) (s : PState) (r : Fin 5) (e : Direction 3) (l : Label)
    (h : tile (.pre p s r) e = some l) : Row.pre p s r ∈ cand l := by
  simp only [tile] at h
  unfold preRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> cand_mem

theorem branch_cand (p : Bool) (s : PState) (b : Bool) (r : Fin 3) (e : Direction 3) (l : Label)
    (h : tile (.branch p s b r) e = some l) : Row.branch p s b r ∈ cand l := by
  simp only [tile] at h
  unfold branchRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> cand_mem

theorem storeLen_odd (s : PState) (b : Bool) :
    storeLen true s b = northRunCount b (step s b).1 + 10 := by
  simp [storeLen, rawStorePiece, oddTerminal]

theorem storeLen_even (s : PState) (b : Bool) :
    storeLen false s b = northRunCount b (step s b).1 + 8 := by
  simp [storeLen, rawStorePiece, evenTerminal] <;> omega

theorem store_mem_storeRows {p : Bool} {s : PState} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece p s b)[i]? = some (q, t)) :
    Row.store p s b i ∈ storeRows p s b := by
  have := (List.getElem?_eq_some_iff.mp hi).1
  simp [storeRows, storeLen]
  omega

/-- Raw store tiles, odd parity. -/
theorem rawStore_cand_odd (s : PState) (b : Bool) (i : Nat) (q : Position 3)
    (t : PhysicalTile 3 Label)
    (hi : (rawStorePiece true s b)[i]? = some (q, t)) {e : Direction 3} {l : Label}
    (h : t e = some l) : Row.store true s b i ∈ cand l := by
  have hk := storeLen_odd s b
  have hmem := store_mem_storeRows hi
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

/-- Raw store tiles, even parity. -/
theorem rawStore_cand_even (s : PState) (b : Bool) (i : Nat) (q : Position 3)
    (t : PhysicalTile 3 Label)
    (hi : (rawStorePiece false s b)[i]? = some (q, t)) {e : Direction 3} {l : Label}
    (h : t e = some l) : Row.store false s b i ∈ cand l := by
  have hk := storeLen_even s b
  have hmem := store_mem_storeRows hi
  simp only [rawStorePiece, Bool.false_eq_true, if_false, List.cons_append, List.nil_append] at hi
  match i, hi with
  | 0, hi =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startTile, Bool.false_eq_true, if_false, tile2] at h
    split_ifs at h <;> cases h <;> cand_mem
  | 1, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [bridgeStartTile, tile2] at h
    split_ifs at h <;> cases h <;> cand_mem
  | 2, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [northCornerTile, tile2] at h
    split_ifs at h <;> cases h <;> cand_mem
  | j + 3, hi =>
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
      simp [evenTerminal] at hi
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
      | _ + 5, hi => simp at hi

theorem store_cand (p : Bool) (s : PState) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.store p s b i) e = some l) : Row.store p s b i ∈ cand l := by
  simp only [tile, storeTile] at h
  rcases hr : (rawStorePiece p s b)[i]? with _ | ⟨q, t⟩ <;> simp only [hr] at h
  · simp [blank] at h
  · have hmem := store_mem_storeRows hr
    simp only [shiftedStoreTile] at h
    split_ifs at h with hb1 hb2
    · cases h; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inl hb1.1)
    · cases h; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inr hb2.1)
    · cases p
      · exact rawStore_cand_even s b i q t hr h
      · exact rawStore_cand_odd s b i q t hr h

theorem storeBridge_cand (p : Bool) (s : PState) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.storeBridge p s b) e = some l) : Row.storeBridge p s b ∈ cand l := by
  simp only [tile, storeBridge, tile2] at h
  split_ifs at h <;> cases h <;> simp [cand, candNorth, storeBridgeRows, transition]

theorem ret_cand (p : Bool) (s : PState) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret p s b i) e = some l) : Row.ret p s b i ∈ cand l := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · have hmem : Row.ret p s b i ∈ retRows p s b := by simp [retRows, retLen]; omega
    simp only [shiftedReturnTile] at h
    split_ifs at h with hc1 hc2
    · cases h; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inl hc1.1)
    · cases h; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inr hc2.1)
    · simp only [Tile.Construction.Prefix.ProbeNativeReturn.returnTile] at h
      split_ifs at h <;> cases h
      · cand_mem
      · cand_mem
      · simp only [cand, candNorth, List.mem_append, List.mem_map]
        right
        exact ⟨(s, b), mem_preds p s b, by simp [retLen]; omega⟩
  · simp [blank] at h

theorem retBridge_cand (p : Bool) (s : PState) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.retBridge p s b) e = some l) : Row.retBridge p s b ∈ cand l := by
  simp only [tile, returnBridge, tile2] at h
  split_ifs at h <;> cases h <;> simp [cand, candNorth, retBridgeRows, transition]

theorem lo_cand (p : Bool) (t : PState) (k : Fin 3) (e : Direction 3) (l : Label)
    (h : tile (.lo p t k) e = some l) : Row.lo p t k ∈ cand l := by
  have hk := k.isLt
  cases p <;>
    simp only [tile, loTile, Bool.false_or, Bool.true_or, if_true, decide_eq_true_eq,
      Bool.false_eq_true, if_false] at h <;>
    split_ifs at h <;> cases h <;> cand_mem

theorem guide_cand (p : Bool) (t : PState) (i : Fin 63) (e : Direction 3) (l : Label)
    (h : tile (.guide p t i) e = some l) : Row.guide p t i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, Tile.Construction.Prefix.ProbeGuide.guideTile] at h
  split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.ProbeGuide.incoming; split_ifs <;> cand_mem
  · unfold Tile.Construction.Prefix.ProbeGuide.outgoing; split_ifs <;> cand_mem

theorem fork_cand (p : Bool) (t : PState) (e : Direction 3) (l : Label)
    (h : tile (.fork p t) e = some l) : Row.fork p t ∈ cand l := by
  simp only [tile, forkTileOf] at h
  split_ifs at h <;> cases h
  · simp [cand, candGuide]
  · simp [cand, candNorth]
  · simp only [cand, resetKey]
    split <;> simp [keyState]

/-- **The PROBE6 owner law.** -/
theorem tile_cand (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) : r ∈ cand l := by
  cases r with
  | pre p s i => exact pre_cand p s i e l h
  | branch p s b i => exact branch_cand p s b i e l h
  | store p s b i => exact store_cand p s b i e l h
  | storeBridge p s b => exact storeBridge_cand p s b e l h
  | ret p s b i => exact ret_cand p s b i e l h
  | retBridge p s b => exact retBridge_cand p s b e l h
  | lo p t k => exact lo_cand p t k e l h
  | guide p t i => exact guide_cand p t i e l h
  | fork p t => exact fork_cand p t e l h

/-! ## Candidates by face

As for the stations (`Tile.Construction.Prefix.StockStation.tile_cand_face`): the predecessor return
rows carry their `lo` label only on face `xp`. -/

def candNorthCore : NorthPort → List Row
  | .lo p t _ => (List.finRange 5).map (.pre p t) ++ [.fork p t] ++ (List.finRange 3).map (.lo p t)
  | port => candNorth port

def predsNorth : NorthPort → List Row
  | .lo p t _ => (preds p t).map fun sb => .ret p sb.1 sb.2 (retLen p sb.1 sb.2 - 1)
  | _ => []

def candCore : Label → List Row
  | .north port => candNorthCore port
  | l => cand l

def predsPart : Label → List Row
  | .north port => predsNorth port
  | _ => []

theorem cand_eq (l : Label) : cand l = candCore l ++ predsPart l := by
  cases l with
  | north port => cases port <;> first | rfl | exact (List.append_nil _).symm
  | _ => exact (List.append_nil _).symm

theorem predsPart_ret {l : Label} {r : Row} (h : r ∈ predsPart l) :
    ∃ p s b, r = .ret p s b (retLen p s b - 1) := by
  cases l with
  | north port =>
    cases port <;> simp only [predsPart, predsNorth, List.not_mem_nil] at h
    obtain ⟨sb, -, rfl⟩ := List.mem_map.mp h
    exact ⟨_, sb.1, sb.2, rfl⟩
  | _ => simp [predsPart] at h

theorem lastFace (p w : Bool) (i : Fin (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p
    w).length)
    (h : ¬ i.val + 1 < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p w).length) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward
        (Tile.Construction.Prefix.ProbeNativeReturn.returnPoint p w i)
      (Tile.Construction.Prefix.ProbeNativeReturn.successor p w i) = xp := by
  revert i h
  cases p <;> cases w <;> decide

theorem ret_face_xp (p : Bool) (s : PState) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret p s b i) e = some l) (hp : predsPart l ≠ []) : e = xp := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · simp only [shiftedReturnTile] at h
    split_ifs at h with hc1 hc2
    · cases h; exact (hp rfl).elim
    · cases h; exact (hp rfl).elim
    · simp only [Tile.Construction.Prefix.ProbeNativeReturn.returnTile] at h
      split_ifs at h with h5 h6 h7 <;> cases h
      · exact (hp rfl).elim
      · exact (hp rfl).elim
      · subst h6; exact lastFace _ _ _ h7
  · simp [blank] at h

/-- **The PROBE6 owner law by face.** -/
theorem tile_cand_face (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) :
    r ∈ candCore l ∨ (e = xp ∧ r ∈ predsPart l) := by
  have hc := tile_cand r e l h
  rw [cand_eq, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl hc
  · obtain ⟨p, s, b, rfl⟩ := predsPart_ret hc
    exact Or.inr ⟨ret_face_xp p s b _ e l h (List.ne_nil_of_mem hc), hc⟩

end Tile.Construction.Prefix.StockProbe
