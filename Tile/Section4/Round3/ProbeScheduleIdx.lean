/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowsRegionalComplete
public import Tile.Section4.Round3.ProbeScheduleIdxKeys

@[expose] public section


/-!
# Index-level schedule of the diagnostic PROBE chronology

The data path uses integer coordinate triples and stock-template row indices.
These indices are local to the generated-template schedule bridge; exterior
and window tables use stable semantic row IDs. The final bridge decodes each
index to its physical tile and identifies the original placement sequence.
This schedule concerns the diagnostic crop (563, 35, [false, false, true]).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbe (probeDriver)
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame
open Tile.Section4.Round3.ProbeRowsAllCuts
open Tile.Section4.Round3.ProbeRowsRegionalComplete
open Tile.Section4.Round3.ProbeRowLedger (resetScheduleAt)

abbrev IdxEntry := Key × ℕ

def addKey (u v : Key) : Key :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def shiftEntries (v : Key) (es : List IdxEntry) : List IdxEntry :=
  es.map fun e => (addKey v e.1, e.2)

/-- The same right-anchored station recursion as `Driver.passSchedule`, on
numeric template entries. -/
def passKeys {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    State → List Bool → List IdxEntry
  | _, [] => []
  | s, b :: rest => shiftEntries (origin rest.length) (template s b) ++
      passKeys step template origin (step s b) rest

def entryIdx (e : Entry) : IdxEntry := (e.cell, e.2.2.2)

def chainPieceIdx (part : CKind × ℤ) : List IdxEntry :=
  (chainTmpl part.1).map fun e =>
    (addKey (col part.2) (Entry.cell e), e.2.2.2)

def chainRouteIdx : List (CKind × ℤ) → List IdxEntry
  | [] => []
  | part :: rest => chainPieceIdx part ++ chainRouteIdx rest

def chainIdx (C M : ℕ) : List IdxEntry :=
  chainRouteIdx ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))

def rowOffsetKey (C M : ℕ) (ds : List Bool) (k : ℕ) : Key :=
  (32 * ((C : ℤ) - M + (probeTail ds k).length),
   17 * ((k : ℤ) + 1), -14)

def probeStationIdx (p : Parity) (v : Key) (s : PState)
    (b : Bool) (remaining : ℕ) : List IdxEntry :=
  shiftEntries (addKey v (-32 * (remaining : ℤ), 0, 0))
    ((pgeomK (pgeoOf p s b)).zip (pidx p s b))

def probePassIdx (p : Parity) (v : Key) : PState → List Bool → List IdxEntry
  := passKeys (fun s b => (pdelta s b).2)
       (fun s b => shiftEntries v ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
       (fun k => (-32 * (k : ℤ), 0, 0))

def resetColumnIdx (p : Parity) (n : ℕ) (s : Bool)
    (remaining : ℕ) : List IdxEntry :=
  shiftEntries (col ((remaining : ℤ) - n)) ((colT p s).map entryIdx)

def resetColumnsIdx (p : Parity) (n : ℕ) : Bool → List Bool → List IdxEntry
  := passKeys (fun _ _ => false)
       (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
       (fun k => col k)

def resetIdx (p : Parity) (n : ℕ) : List IdxEntry :=
  (resetTail p).map entryIdx ++
    resetColumnsIdx p n true (List.replicate (n + 1) false) ++
    shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)

def roundIdx (C M : ℕ) (ds : List Bool) (k : ℕ) : List IdxEntry :=
  probePassIdx (rowParity k) (rowOffsetKey C M ds k)
      pInitial (probeWord (rowWord ds k)) ++
    shiftEntries (rowOffsetKey C M ds k)
      (resetIdx (rowParity k) (probeTail ds k).length)

def entryScheduleIdx (C M : ℕ) (ds : List Bool) : ℕ → List IdxEntry
  | 0 => chainIdx C M
  | k + 1 => entryScheduleIdx C M ds k ++ roundIdx C M ds k

/-- The same chain, continuing rounds, and terminal probe pass as the
canonical schedule, computed entirely on coordinate keys and template rows. -/
def completeScheduleIdx (C M : ℕ) (ds : List Bool) : List IdxEntry :=
  entryScheduleIdx C M ds (val ds) ++
    probePassIdx (rowParity (val ds)) (rowOffsetKey C M ds (val ds))
      pInitial (probeWord (rowWord ds (val ds)))

/-- Decode an index-level entry only at the bridge boundary. -/
def decodeIdx (e : IdxEntry) : Key × PhysicalTile 3 Label :=
  (e.1, PassDriverQ6ser.tileOf e.2)

/-- The coordinate representation of a physical placement. -/
def placementKey (S : System 3 Label) (pl : S.Placement) :
    Key × PhysicalTile 3 Label := (keyPos pl.position, pl.tile)

def moveKey (m : PhysicalMove 3 Label) : Key × PhysicalTile 3 Label :=
  (keyPos m.1, m.2)

theorem placementKey_of_move (S : System 3 Label) (m : PhysicalMove 3 Label) :
    placementKey S (Move.toPlacement S m) = moveKey m := rfl

theorem keyPos_cellPos (u : Key) : keyPos (cellPos u) = u := by
  rcases u with ⟨x, y, z⟩
  rfl

theorem keyPos_translate (v p : Position 3) :
    keyPos (Position.translate v p) = addKey (keyPos v) (keyPos p) := by
  rfl

theorem addKey_assoc (u v w : Key) :
    addKey (addKey u v) w = addKey u (addKey v w) := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  rcases w with ⟨wx, wy, wz⟩
  simp [addKey, add_assoc]

theorem shiftEntries_add (u v : Key) (es : List IdxEntry) :
    shiftEntries u (shiftEntries v es) =
      shiftEntries (addKey u v) es := by
  simp [shiftEntries, List.map_map, addKey_assoc]

theorem decode_entry (e : Entry) : moveKey (dec e) = decodeIdx (entryIdx e) := by
  simp [moveKey, dec, Stock.decode, ent, entryIdx, decodeIdx,
    PassDriverQ6ser.tileOf, keyPos_cellPos]

theorem entryList_bridge (es : List Entry) :
    (mv es).map moveKey = (es.map entryIdx).map decodeIdx := by
  simp [mv, List.map_map, decode_entry]

theorem stockList_bridge (es : List (Position 3 × ℕ)) :
    (es.map (stock.decode (N := labelCount))).map moveKey =
      (es.map (fun e => (keyPos e.1, e.2))).map decodeIdx := by
  simp [List.map_map, moveKey, Stock.decode, decodeIdx,
    PassDriverQ6ser.tileOf]

theorem zip_key (xs : List (Position 3)) (ys : List ℕ) :
    (xs.zip ys).map (fun e => (keyPos e.1, e.2)) =
      (xs.map keyPos).zip ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

theorem probeTemplate_bridge (p : Parity) (s : PState) (b : Bool) :
    ((probeDriver p).template s b).map moveKey =
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)).map decodeIdx := by
  rw [show (probeDriver p).template s b =
      (ptemplate p s b).map (stock.decode (N := labelCount)) from rfl]
  rw [stockList_bridge]
  simp only [ptemplate, zip_key, pgeom_key]

theorem rowOffsetKey_eq (C M : ℕ) (ds : List Bool) (k : ℕ) :
    keyPos (rowOffset C M ds k) = rowOffsetKey C M ds k := by
  rfl

/-- Coordinate translation commutes with decoding an index-level list. -/
theorem translated_moves (v : Position 3) (es : List (PhysicalMove 3 Label))
    (is : List IdxEntry)
    (h : es.map moveKey = is.map decodeIdx) :
    (es.map (translateMove v)).map moveKey =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  simp only [List.map_map]
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, moveKey, shiftEntries, decodeIdx,
    translateMove, keyPos_translate] using h'

theorem offsetTemplate_bridge (D : PassDriver.Driver 3 Label)
    (v : Position 3) (template : D.State → Bool → List IdxEntry)
    (h : ∀ s b, (D.template s b).map moveKey = (template s b).map decodeIdx)
    (s : D.State) (b : Bool) :
    ((D.offset v).template s b).map moveKey =
      (shiftEntries (keyPos v) (template s b)).map decodeIdx := by
  change ((D.template s b).map (translateMove v)).map moveKey = _
  exact translated_moves v (D.template s b) (template s b) (h s b)

/-- Generic station and whole-word bridge for any raw-index template. -/
theorem passKeys_bridge (S : System 3 Label) (D : PassDriver.Driver 3 Label)
    (step : D.State → Bool → D.State)
    (template : D.State → Bool → List IdxEntry) (origin : ℕ → Key)
    (hstep : ∀ s b, D.step s b = step s b)
    (htemplate : ∀ s b, (D.template s b).map moveKey =
      (template s b).map decodeIdx)
    (horigin : ∀ k, keyPos (D.origin k) = origin k)
    (s : D.State) (word : List Bool) :
    (D.passSchedule S s word).map (placementKey S) =
      (passKeys step template origin s word).map decodeIdx := by
  have station (s : D.State) (b : Bool) (k : ℕ) :
      (D.stationSchedule S s b k).map (placementKey S) =
        (shiftEntries (origin k) (template s b)).map decodeIdx := by
    simpa only [PassDriver.Driver.stationSchedule, PassDriver.Driver.placed,
      List.map_map, Function.comp_def, placementKey_of_move, horigin k] using
      (translated_moves (D.origin k) (D.template s b) (template s b)
        (htemplate s b))
  induction word generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp only [PassDriver.Driver.passSchedule_cons, passKeys, List.map_append]
      rw [station s b rest.length, hstep s b, ih (step s b)]

theorem probePass_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) (word : List Bool) :
    ((rowDriver C M ds k).passSchedule S pInitial word).map (placementKey S) =
      (probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial word).map decodeIdx := by
  let p := rowParity k
  let v := rowOffset C M ds k
  change (((probeDriver p).offset v).passSchedule S pInitial word).map
      (placementKey S) = _
  apply passKeys_bridge S ((probeDriver p).offset v)
    (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries (rowOffsetKey C M ds k)
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0))
  · intro s b
    rfl
  · intro s b
    simpa only [← rowOffsetKey_eq C M ds k] using
      (offsetTemplate_bridge (probeDriver p) v
        (fun s b => (pgeomK (pgeoOf p s b)).zip (pidx p s b))
        (probeTemplate_bridge p) s b)
  · intro j
    rw [PassDriver.Driver.offset_origin]
    simp [keyPos, PassDriver.Driver.origin_apply, probeDriver, pos]
    ring

theorem resetColumns_bridge (S : System 3 Label) (p : Parity) (n : ℕ)
    (word : List Bool) :
    ((resetDriver p n).passSchedule S true word).map (placementKey S) =
      (resetColumnsIdx p n true word).map decodeIdx := by
  apply passKeys_bridge S (resetDriver p n)
    (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j)
  · intro s b
    rfl
  · intro s b
    change (((returnDriver p).offset (cellPos (col (-(n : ℤ))))).template s b).map
      moveKey = _
    simpa only [keyPos_cellPos] using
      (offsetTemplate_bridge (returnDriver p) (cellPos (col (-(n : ℤ))))
        (fun s _ => (colT p s).map entryIdx)
        (by intro t bit; change (mv (colT p t)).map moveKey = _;
            exact entryList_bridge (colT p t)) s b)
  · intro j
    rw [resetDriver, PassDriver.Driver.offset_origin, return_origin]
    exact keyPos_cellPos (col j)

theorem reset_bridge (S : System 3 Label) (p : Parity) (n : ℕ) :
    (resetSchedule S p n).map (placementKey S) =
      (resetIdx p n).map decodeIdx := by
  have htail : ((tailMoves p).map (Move.toPlacement S)).map (placementKey S) =
      ((resetTail p).map entryIdx).map decodeIdx := by
    simpa only [tailMoves, List.map_map, Function.comp_def,
      placementKey_of_move] using entryList_bridge (resetTail p)
  have hhead : ((headMoves p n).map (Move.toPlacement S)).map (placementKey S) =
      (shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)).map decodeIdx := by
    have h := entryList_bridge (atL (col (-(n : ℤ))) (resetHead p))
    simpa only [headMoves, List.map_map, Function.comp_def,
      placementKey_of_move, atL, entryIdx, atE, Entry.cell,
      shiftEntries, addKey] using h
  simp only [resetSchedule, resetIdx, List.map_append]
  rw [htail, resetColumns_bridge S p n (resetWord n), hhead]
  rfl

theorem chainPiece_bridge (part : CKind × ℤ) :
    (pm part).map moveKey = (chainPieceIdx part).map decodeIdx := by
  rw [show pm part = mv (atL (col part.2) (chainTmpl part.1)) from rfl]
  rw [entryList_bridge]
  simp [chainPieceIdx, atL, entryIdx, atE, Entry.cell,
    addKey, List.map_map]

theorem chainRoute_bridge (parts : List (CKind × ℤ)) :
    (route parts).map moveKey = (chainRouteIdx parts).map decodeIdx := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
      simp only [route, chainRouteIdx, List.map_append]
      rw [chainPiece_bridge, ih]

theorem chain_bridge (S : System 3 Label) (C M : ℕ) :
    ((walkMoves C M).map (Move.toPlacement S)).map (placementKey S) =
      (chainIdx C M).map decodeIdx := by
  change ((route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Move.toPlacement S)).map
    (placementKey S) = _
  simpa only [List.map_map, Function.comp_def, placementKey_of_move, chainIdx] using
    chainRoute_bridge ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))

theorem translated_placements (S : System 3 Label) (v : Position 3)
    (es : List S.Placement) (is : List IdxEntry)
    (h : es.map (placementKey S) = is.map decodeIdx) :
    (es.map fun pl => (⟨Position.translate v pl.position, pl.tile⟩ : S.Placement)).map
      (placementKey S) =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, placementKey, shiftEntries, decodeIdx,
    keyPos_translate] using h'

theorem resetAt_bridge (S : System 3 Label) (v : Position 3)
    (p : Parity) (n : ℕ) :
    (resetScheduleAt S v p n).map (placementKey S) =
      (shiftEntries (keyPos v) (resetIdx p n)).map decodeIdx := by
  exact translated_placements S v (resetSchedule S p n) (resetIdx p n)
    (reset_bridge S p n)

theorem round_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (roundSchedule S C M ds k).map (placementKey S) =
      (roundIdx C M ds k).map decodeIdx := by
  simp only [roundSchedule, roundIdx, List.map_append]
  rw [probePass_bridge S C M ds k]
  rw [resetAt_bridge S (rowOffset C M ds k) (rowParity k) (probeTail ds k).length]
  rw [rowOffsetKey_eq C M ds k]

theorem entrySchedule_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (entrySchedule S C M ds k).map (placementKey S) =
      (entryScheduleIdx C M ds k).map decodeIdx := by
  induction k with
  | zero => exact chain_bridge S C M
  | succ k ih =>
      simp only [entrySchedule, entryScheduleIdx, List.map_append]
      rw [ih, round_bridge S C M ds k]

/-- The index schedule decodes to precisely the original canonical placement
sequence for every parameter tuple and every system over the pinned labels. -/
theorem completeSchedule_eq_idx (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    (completeSchedule S C M ds).map
        (fun pl => (keyPos pl.position, pl.tile)) =
      (completeScheduleIdx C M ds).map
        (fun e => (e.1, PassDriverQ6ser.tileOf e.2)) := by
  change (completeSchedule S C M ds).map (placementKey S) =
    (completeScheduleIdx C M ds).map decodeIdx
  simp only [completeSchedule, completeScheduleIdx, List.map_append]
  rw [entrySchedule_bridge S C M ds (val ds),
    probePass_bridge S C M ds (val ds)]

end Tile.Section4.Round3.ProbeScheduleIdx

#print axioms Tile.Section4.Round3.ProbeScheduleIdx.completeSchedule_eq_idx
