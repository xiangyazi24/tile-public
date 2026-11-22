/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Station
public import Tile.Construction.Prefix.StockStates

@[expose] public section


/-!
# The Q6SER station rows of the stock, by rule

The 88,251 Q6SER station rows of the Q6SER / PROBE6 stock are the distinct tiles of
`Tile.Construction.Prefix.Station.stationPiece true s b` over the 894 transitions `(s, b)`. A tile
shared by several stations is one row, indexed by exactly the parameters its labels mention:

- `pre s r`: the reader roles LU LN PB BL EN of state `s` (shared by both read bits);
- `branch`, `store`, `storeBridge`, `double`, `ret`, `retBridge` of the transition `(s, b)`: the
  native part of one station, in source order;
- `lo t tail`, `guide0 t tail`: the LO3 tile and the first guide tile of the successor `t`, patched
  by the station class (ordinary or tail); `loTrig`, `guide0Trig`: the same at the one backwrite
  trigger;
- `marker t i`, `guide t i`, `fork t`: the Q6SEAL marker, guide tiles `1 .. 62` and the decision
  fork of the successor `t`;
- `backwrite i`: the BACKWRITE detour (one station).

Each row's tile is the renderer's tile with the renderer's patches (`nativeStoreTile`,
`nativeReturnTile`, `nativeLoTile`, `firstGuideTile`), so the stock stays the image of the source
construction.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.StockStates

/-- A Q6SER station row: a source tile named by the parameters its labels mention. -/
inductive Row where
  | pre (s : State) (r : Fin 5)
  | branch (s : State) (b : Bool) (r : Fin 3)
  | store (s : State) (b : Bool) (i : Nat)
  | storeBridge (s : State) (b : Bool)
  | double (s : State) (b : Bool) (i : Fin 30)
  | ret (s : State) (b : Bool) (i : Nat)
  | retBridge (s : State) (b : Bool)
  | lo (t : State) (tail : Bool)
  | loTrig
  | marker (t : State) (i : Fin 90)
  | backwrite (i : Fin 534)
  | guide0 (t : State) (tail : Bool)
  | guide0Trig
  | guide (t : State) (i : Fin 62)
  | fork (t : State)
  deriving DecidableEq

def preRole (r : Fin 5) : Role :=
  if r.val = 0 then .lu else if r.val = 1 then .ln else if r.val = 2 then .pb
  else if r.val = 3 then .bl else .en

def branchRole (r : Fin 3) : Role :=
  if r.val = 0 then .branch else if r.val = 1 then .branchBack else .branchLow

/-- The state with the backwrite trigger (`isTrigger`: BODY prefix `00` reading `0`). -/
def triggerState : State := .body ⟨[false, false], by decide +kernel⟩

/-- The successor of the backwrite trigger. -/
def triggerNext : State := (step triggerState false).2

/-- The blank tile (no row has it; used outside the index ranges). -/
def blank : PhysicalTile 3 Label := fun _ => none

/-- The store-height shift of the transition. -/
def storeY (s : State) (b : Bool) : Int := sourceStoreY (step s b).1

def storeTile (s : State) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  match (rawStorePiece true s b)[i]? with
  | some (q, t) => nativeStoreTile true s b (northShift (storeY s b) q)
                      (shiftedStoreTile true s b q t)
  | none => blank

def retTile (s : State) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  if h : i < (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length then
    let q := Tile.Construction.Prefix.NativeReturn.returnPoint true (step s b).1 ⟨i, h⟩
    nativeReturnTile true s b (northShift (storeY s b) (pos q.1 q.2.1 q.2.2))
      (shiftedReturnTile true s b ⟨i, h⟩)
  else blank

/-- LO3 before the station patches: `lo t 0` in, `lo t 3` up. -/
def loRaw (t : State) : PhysicalTile 3 Label :=
  tile2 xm (.north (.lo true t 0)) zp (.north (.lo true t 3))

/-- `wrapNative` of LO3: wrapped by `downDown` at tail stations (`c = 1`). -/
def loOriginal (t : State) (c : Fin 3) : PhysicalTile 3 Label :=
  if c.val = 1 then fun e => (loRaw t e).map .downDown else loRaw t

/-- LO3 of the successor `t` in a station of class `c` (`nativeLoTile` at `pos 7 1 0`). -/
def loTile (t : State) (c : Fin 3) : PhysicalTile 3 Label := fun e =>
  if e = zp then none
  else if e = xp then (if c.val = 0 then some (.guide true t .entrance) else none)
  else if e = zm then
    (if c.val = 1 then some (.markIn true t) else if c.val = 2 then some .backwriteIn
     else loOriginal t c e)
  else loOriginal t c e

/-- The first guide tile of `t` in a station of class `c` (`firstGuideTile` at `pos 8 1 0`). -/
def guide0Tile (t : State) (c : Fin 3) : PhysicalTile 3 Label :=
  let g := Tile.Construction.Prefix.Guide.guideTile true t 0
  fun e =>
    if e = xm && c.val != 0 then none
    else if e = zm then
      (if c.val = 1 then some (.guide true t .entrance)
       else if c.val = 2 then some .backwriteResume else g e)
    else g e

/-- The decision fork of the successor `t` (`forkTile`). -/
def forkTileOf (t : State) : PhysicalTile 3 Label := fun e =>
  if e = xm then some (.guide true t .fork)
  else if e = zp then some (.north (.lo true t 3))
  else if e = yp then some (.resetStart true (resetKey t))
  else none

/-- **The tile of a row.** -/
def tile : Row → PhysicalTile 3 Label
  | .pre s r => readerTile true s false (preRole r)
  | .branch s b r => readerTile true s b (branchRole r)
  | .store s b i => storeTile s b i
  | .storeBridge s b => nativeStoreTile true s b (storeBridge true s b).1 (storeBridge true s b).2
  | .double s b i => doubleTile true s b i
  | .ret s b i => retTile s b i
  | .retBridge s b => nativeReturnTile true s b (returnBridge true s b).1 (returnBridge true s b).2
  | .lo t tail => loTile t (if tail then 1 else 0)
  | .loTrig => loTile triggerNext 2
  | .marker t i => markerTile true t i
  | .backwrite i => Tile.Construction.Prefix.Backwrite.backwriteTile i
  | .guide0 t tail => guide0Tile t (if tail then 1 else 0)
  | .guide0Trig => guide0Tile triggerNext 2
  | .guide t i => Tile.Construction.Prefix.Guide.guideTile true t ⟨i.val + 1, by omega⟩
  | .fork t => forkTileOf t

/-! ## The row set -/

/-- The native rows of one station, in source order. -/
def nativeRows (s : State) (b : Bool) : List Row :=
  (List.finRange 3).map (.branch s b) ++
  (List.range (rawStorePiece true s b).length).map (.store s b) ++ [.storeBridge s b] ++
  (if hasTail s then (List.finRange 30).map (.double s b) else []) ++
  (List.range (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length).map
      (.ret s b) ++
  [.retBridge s b]

/-- The 894 transitions. -/
def transitions : List (State × Bool) := allStates.flatMap fun s => [(s, false), (s, true)]

/-- The classes `c` of the stations with successor `t`. -/
def classesInto (t : State) : List (Fin 3) :=
  (List.finRange 3).filter fun c =>
    transitions.any fun sb => (step sb.1 sb.2).2 == t && stationClass sb.1 sb.2 == c.val

/-- The rows of the successor `t`. -/
def succRows (t : State) : List Row :=
  let cs := classesInto t
  if cs.isEmpty then [] else
  cs.flatMap (fun c => if c.val = 2 then [.loTrig] else [.lo t (c.val == 1)]) ++
  cs.flatMap (fun c => if c.val = 2 then [.guide0Trig] else [.guide0 t (c.val == 1)]) ++
  (if cs.contains 1 then (List.finRange 90).map (.marker t) else []) ++
  (List.finRange 62).map (.guide t) ++ [.fork t]

/-- All Q6SER station rows (the enumeration the numbering follows). -/
def rows : List Row :=
  allStates.flatMap (fun s => (List.finRange 5).map (.pre s)) ++
  transitions.flatMap (fun sb => nativeRows sb.1 sb.2) ++
  allStates.flatMap succRows ++
  (List.finRange 534).map .backwrite

end Tile.Construction.Prefix.StockStation
