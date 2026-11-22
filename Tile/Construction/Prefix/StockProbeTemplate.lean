/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Stock

@[expose] public section

/-!
# PROBE6 station rows in source path order

The row constructors follow the reader, pitched store, pitched return, LO tail,
guide and fork of the typed station. Bridge rows are inserted at the same
cuts as the source path. Length agreement is proved by the constructors at
variable parity, state and read bit, without inspecting stock rows.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbeTemplate

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Prefix.ProbeStore
open Tile.Construction.Prefix.ProbeStationShift Tile.Construction.Prefix.StockProbe

/-- Store rows in path order, with the northward bridge before the cut cell. -/
def storePathRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  let y := sourceStoreY (step s b).1
  ((rawStorePiece p s b).zipIdx).flatMap fun e =>
    if e.1.1 = pos (storeX p) y 2 then [.storeBridge p s b, .store p s b e.2]
    else [.store p s b e.2]

/-- Return rows in path order, with the bridge after the downward crossing. -/
def returnPathRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  (List.finRange (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p
      (step s b).1).length).flatMap
    fun i =>
    if crossesDown p (step s b).1 i then [.ret p s b i.val, .retBridge p s b]
    else [.ret p s b i.val]

/-- LO rows of the successor: one at odd parity and three at even parity. -/
def loPathRows (p : Bool) (s : PState) : List Row :=
  if p then [.lo p s 0] else [.lo p s 0, .lo p s 1, .lo p s 2]

/-- The source row grammar of a complete station. -/
def templateRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  [.pre p s 0, .pre p s 1, .pre p s 2, .pre p s 3, .pre p s 4,
    .branch p s b 0, .branch p s b 1, .branch p s b 2] ++
    storePathRows p s b ++ returnPathRows p s b ++ loPathRows p (step s b).2 ++
    (List.finRange 63).map (.guide p (step s b).2) ++ [.fork p (step s b).2]

/-- The five shared reader tiles ignore the read bit; the three branch tiles retain it. -/
theorem readerRows_tiles (p : Bool) (s : PState) (b : Bool) :
    ([.pre p s 0, .pre p s 1, .pre p s 2, .pre p s 3, .pre p s 4,
      .branch p s b 0, .branch p s b 1, .branch p s b 2] : List Row).map tile =
      (readerPiece p s b).map Prod.snd := rfl

/-- The first emitted row is the incoming LU role, for every station. -/
theorem templateRows_head (p : Bool) (s : PState) (b : Bool) :
    (templateRows p s b).head? = some (.pre p s 0) := rfl

end Tile.Construction.Prefix.StockProbeTemplate

#print axioms Tile.Construction.Prefix.StockProbeTemplate.readerRows_tiles
