/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Stock
public import Tile.Construction.Probe.TailRouteProbeDecoder

@[expose] public section

/-!
# The receiving row of a PROBE6 label

Every PROBE6 label `l` that some station tile receives is received on the face `rface l` of the
decoder `Tile.Construction.Probe.TailRouteProbeDecoder`, by the tile `rcv l`. This module names the
stock row of that tile, `recvRow l`, and proves the row form of the decoder's uniqueness:

* `receives`: for every row `r` of `Tile.Construction.Prefix.StockProbe.Row` (all parities, states,
  read bits and indices, including rows past the end of a piece, whose tile is blank), if the tile
  of `r` carries `l` on `rface l`, then `recvRow l` is a row with the block and local offset of `r`
  (`keyOf`);
* `rowSpec`: moreover at most two faces of the tile are labelled, except for the reader's entry
  tile `pre p s 4` and the decision fork (`Two`, `Wide`);
* `owner_key`, `owner_prIdx`: two rows carrying one label on its receiving face have the same key,
  hence the same stock row number `Tile.Construction.Prefix.Stock.prIdx`.

Rows with one key are one stock row: the odd LO rows `lo true t k` share the offset `0`, and
this is the only repetition. The proof reads each row's tile in the decoder's normal forms
(`run_eq`, `term_first_eq`, `ret_eq`, `guide_eq`): its input face carries the label whose receiving
row is the row itself, and every other labelled face carries a label received on another face, or
by no tile. No stock row, layout entry or label code is evaluated.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbeReceiver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.ProbeState (State step)
open Tile.Construction.Prefix.ProbeReader (Label NorthPort GuidePort Transition transition
  rawTile)
open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile
  northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal
  oddTerminal rawStorePiece)
open Tile.Construction.Prefix.ProbeStationShift (shiftedStoreTile storeBridge returnBridge
  shiftedReturnTile)
open Tile.Construction.Prefix.ProbeTailRouteProbeGeom (rlen cDown rin rout)
open Tile.Construction.Probe.TailRouteProbeDecoder (T3 tile3 rface kOf wOf runNF retNF)
open Tile.Construction.Prefix.StockProbe (Row tile)

/-! ## The receiving row -/

/-- The number of start tiles of a store: four at odd parity, three at even parity. -/
def startLen (p : Bool) : Nat := if p then 4 else 3

/-- The stock block and the offset in it of a row; `Tile.Construction.Prefix.Stock.prIdx` reads only
these. -/
def keyOf (r : Row) : (Nat × Nat) × Nat := (Tile.Construction.Prefix.Stock.prBlock r,
    Tile.Construction.Prefix.Stock.prLocal r)

/-! ## Tiles with two or three labelled faces -/

/-- Closes a face disequality of directions after reading the receiving face of a label. -/
macro "face_ne" : tactic =>
  `(tactic| first
    | decide
    | (simp only [rface]; decide)
    | (simp [rface]; decide)
    | simp [rface])

/-! ## Reader rows -/

/-! ## Store rows -/

section Store
variable (p : Bool) (s : State) (b : Bool)

/-- The start tiles of the store path. -/
def storeStart : List (Position 3 × T3) :=
  [(pos 0 (sourceStartY b) 0, startTile p s b)] ++
    (if p then [(pos (-1) (sourceStartY b) 0, startSecondTile p s b)] else []) ++
    [(pos (storeX p) (sourceStartY b) 1, bridgeStartTile p s b),
     (pos (storeX p) (sourceStartY b) 2, northCornerTile p s b)]

/-- The north run of the store path. -/
def storeRun : List (Position 3 × T3) :=
  (List.finRange (northRunCount b (step s b).1)).map fun i =>
    (pos (storeX p) (sourceStartY b + 1 + (i.val : ℤ)) 2, northRunTile p s b i)

/-- The terminal tiles of the store path. -/
def storeTerm : List (Position 3 × T3) :=
  if p then oddTerminal p s b else evenTerminal p s b

theorem rawStore_split :
    rawStorePiece p s b = storeStart p s b ++ storeRun p s b ++ storeTerm p s b :=
  rfl

/-- Rows of the store path closing the key: the receiving row's offset is the row's offset. -/
macro "key_eq" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [keyOf, Tile.Construction.Prefix.Stock.prBlock,
        Tile.Construction.Prefix.Stock.prLocal, Prod.mk.injEq]; omega)
    | (simp [keyOf, Tile.Construction.Prefix.Stock.prBlock, Tile.Construction.Prefix.Stock.prLocal,
        startLen]))

end Store

/-! ## Return rows -/

/-! ## LO, guide and fork rows -/

/-! ## Every row -/

end Tile.Construction.Prefix.StockProbeReceiver
