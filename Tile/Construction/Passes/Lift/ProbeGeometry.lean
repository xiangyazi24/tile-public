/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeStation
public import Tile.Construction.Prefix.ReaderProbeTemplates

@[expose] public section


/-! PROBE source geometry erases all source names. Its only parameters are
parity, the read bit, and the emitted bit. No numeric tile row is inspected. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.ProbeGeometry
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Prefix.ProbeStore
open Tile.Construction.Prefix.ProbeNativeReturn Tile.Construction.Prefix.ProbeStationShift
open Tile.Construction.Prefix.ProbeGuide Tile.Construction.Prefix.ProbeStation

def rawStore (p b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  let ys := sourceStartY b
  let x := storeX p
  ([pos 0 ys 0] ++ (if p then [pos (-1) ys 0] else []) ++
    [pos x ys 1, pos x ys 2]) ++
  ((List.finRange (northRunCount b w)).map fun i => pos x (ys + 1 + (i.val : Int)) 2) ++
  if p then [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1, pos 2 y 1, pos 2 y 0]
  else [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0]

def store (p b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStore p b w).flatMap fun q =>
    if q = pos (storeX p) y 2 then [pos (storeX p) y 2, northShift y q]
    else [northShift y q]

def returning (p w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let shifted := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown p w i then [shifted, pos (if p then 5 else 3) y 3] else [shifted]

def tail (p w : Bool) : List (Position 3) :=
  (if p then [pos 7 1 0] else [pos 5 1 0, pos 6 1 0, pos 7 1 0]).map
    (northShift (sourceStoreY w))

def guide : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    pos q.1 q.2.1 q.2.2

/-- The exact source station path, with tile labels erased before any indexed
component is expanded. The final fork is part of this path. -/
def positions (p b w : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List ReaderRole).map
    (readerPos b) ++ store p b w ++ returning p w ++ tail p w ++ guide ++ [pos 31 1 0]

theorem rawStore_positions (p : Bool) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst = rawStore p b (step s b).1 := by
  cases p <;> simp [rawStorePiece, rawStore, evenTerminal, oddTerminal, storeX,
    List.map_append, List.map_map, Function.comp_def]

theorem store_positions (p : Bool) (s : State) (b : Bool) :
    (shiftedStorePiece p s b).map Prod.fst = store p b (step s b).1 := by
  rw [store, ← rawStore_positions p s b]
  simp only [shiftedStorePiece, List.map_flatMap, List.flatMap_map]
  congr 1
  funext m
  split_ifs <;> simp only [List.map_cons, List.map_nil, storeBridge]

theorem return_positions (p : Bool) (s : State) (b : Bool) :
    (shiftedReturnPiece p s b).map Prod.fst = returning p (step s b).1 := by
  simp only [shiftedReturnPiece, returning, List.map_flatMap]
  congr 1
  funext i
  split_ifs <;> simp_all only [List.map_cons, List.map_nil, returnBridge, Bool.false_eq_true,
      Bool.true_eq, ite_true, ite_false]

theorem tail_positions (p : Bool) (s : State) (b : Bool) :
    (shiftedLoTail p s b).map Prod.fst = tail p (step s b).1 := by
  cases p <;> simp only [shiftedLoTail, tail, Bool.false_eq_true, Bool.true_eq,
    ite_false, ite_true, evenLoTail, oddLoTail, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil]

/-- Exact full source erasure, for every semantic state and read bit. -/
theorem station_positions (p : Bool) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst = positions p b (step s b).1 := by
  simp only [stationPiece, nativePiece, positions, List.map_append,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    store_positions, return_positions, tail_positions, readerPiece, guidePiece, guide]

/-- The original eight geometric templates encode parity/read/write flags. -/
def shape (p b w : Bool) : Nat :=
  (if p then 4 else 0) + (if b then if w then 1 else 3 else if w then 2 else 0)

/-- The source constructor reduces to each of the eight numeric coordinate lists.
This exact data bridge inspects no PState, tile decoder, source name, or stock row. -/
theorem source_geometry (p b w : Bool) :
    positions p b w = Tile.Construction.Prefix.Q6serGen.pgeom (shape p b w) := by
  cases p <;> cases b <;> cases w <;> rfl

/-- The actual typed station uses the original coordinate template determined
by its parity, read bit, and emitted bit. Numeric pgeoOf is not assumed here. -/
theorem station_geometry (p : Bool) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst =
      Tile.Construction.Prefix.Q6serGen.pgeom (shape p b (step s b).1) :=
  (station_positions p s b).trans (source_geometry p b (step s b).1)

#print axioms station_geometry
#print axioms station_positions
#print axioms source_geometry
end Tile.Construction.Passes.Lift.ProbeGeometry
