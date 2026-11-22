/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Station
public import Tile.Checker.ReaderStock
import all Init.Data.Bool
import all Init.Prelude
import all Init.Core
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas

@[expose] public section


/-! # The cells of an odd Q6SER station, by rule

Erasure of semantic station labels leaves only four geometric controls: the read bit, the written
bit, the tail flag and the trigger flag. `positions` lists the cells of the odd station
`stationPiece true s b` in path order from these four controls (`station_positions`), built from the
source path constructors and independent of every numeric tile row and label.

`suffix` is the part after the common six-cell reader prefix (`readerPrefix`); the station templates
of `Tile.Construction.Prefix.ReaderTemplates` take their seven geometries from it. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.SemanticGeometry
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite
open Tile.Construction.Prefix.Station

def rawStore (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  let ys := sourceStartY b
  [pos 0 ys 0, pos (-1) ys 0, pos (-1) ys 1, pos (-1) ys 2] ++
    ((List.finRange (northRunCount b w)).map fun i =>
      pos (-1) (ys + 1 + (i.val : Int)) 2) ++
    [pos (-1) y 2, pos (-1) y 1, pos 0 y 1,
      pos 1 y 1, pos 2 y 1, pos 2 y 0]

def store (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStore b w).flatMap fun q =>
    if q = pos (-1) y 2 then [pos (-1) y 2, northShift y q]
    else [northShift y q]

def returning (w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints true w).length).flatMap fun i =>
    let q := returnPoint true w i
    let shifted := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown true w i then [shifted, pos 5 y 3] else [shifted]

def double (w : Bool) : List (Position 3) :=
  (List.finRange 30).map fun i =>
    let q := doublePoint (sourceStoreY w + 1) i
    pos q.1 q.2.1 q.2.2

def marker : List (Position 3) :=
  (List.finRange 90).map fun i =>
    let q := markerPoint i
    pos q.1 q.2.1 q.2.2

def backwrite : List (Position 3) :=
  (List.finRange 534).map fun i =>
    let q := backwritePoint i
    pos q.1 q.2.1 q.2.2

def guide : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    pos q.1 q.2.1 q.2.2

/-- Read bit, written bit, tail flag, trigger flag are the entire geometric
input. Semantic state identities affect only labels. -/
def positions (b w tail trigger : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
      (readerPos b) ++ store b w ++
    (if tail then double w else []) ++ returning w ++
    [northShift (sourceStoreY w) (pos 7 1 0)] ++
    (if tail then marker else []) ++ (if trigger then backwrite else []) ++
    guide ++ [pos 31 1 0]

/-- The cells after the common reader prefix: the two remaining branch cells and the station
path. -/
def suffix (b w tail trigger : Bool) : List (Position 3) :=
  [readerPos b .branchBack, readerPos b .branchLow] ++ store b w ++
    (if tail then double w else []) ++ returning w ++
    [northShift (sourceStoreY w) (pos 7 1 0)] ++
    (if tail then marker else []) ++ (if trigger then backwrite else []) ++
    guide ++ [pos 31 1 0]

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

private theorem rawStore_positions (s : State) (b : Bool) :
    (rawStorePiece true s b).map Prod.fst = rawStore b (step s b).1 := by
  simp [rawStorePiece, rawStore, oddTerminal, storeX, List.map_append,
    List.map_map, Function.comp_def]

private theorem store_positions (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map Prod.fst = store b (step s b).1 := by
  rw [store, ← rawStore_positions s b]
  simp only [shiftedStorePiece, List.map_flatMap, List.flatMap_map]
  congr 1
  funext m
  simp only [storeX, Bool.true_eq, ↓reduceIte]
  split_ifs <;> simp only [List.map_cons, List.map_nil, storeBridge, storeX,
    Bool.true_eq, ↓reduceIte]

private theorem return_positions (s : State) (b : Bool) :
    (shiftedReturnPiece true s b).map Prod.fst = returning (step s b).1 := by
  simp only [shiftedReturnPiece, returning, List.map_flatMap]
  congr 1
  funext i
  split_ifs <;> simp only [List.map_cons, List.map_nil, returnBridge,
    Bool.true_eq, ↓reduceIte]

/-- Exact source erasure, including the inserted north-shift bridges and
the full BACKWRITE order. There is no geometric or stock premise. -/
theorem station_positions (s : State) (b : Bool) :
    (stationPiece true s b).map Prod.fst =
      positions b (step s b).1 (hasTail s) (isTrigger s b) := by
  cases ht : hasTail s <;> cases hi : isTrigger s b <;>
    simp only [stationPiece, nativePiece, ht, hi, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.append_nil, positions,
      store_positions, return_positions, readerPiece, doublePiece,
      markerPiece, backwritePiece, patchedGuidePiece, guidePiece,
      shiftedLoTail, oddLoTail, double, marker, backwrite, guide,
      List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      Bool.true_eq, ↓reduceIte]

#print axioms positions_eq
#print axioms station_positions
end Tile.Construction.Passes.Lift.SemanticGeometry
