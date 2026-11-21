/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StationCompose
public import Tile.Construction.Passes.Fan.ExcursionEntrance
public import Tile.Construction.Passes.Fan.ExcursionRoute

@[expose] public section


/-! Source-order store to excursion seam for the native FAN station. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StoreRoute
open Tile.Construction.Passes.Fan.ExcursionEntrance
open Tile.Construction.Passes.Fan.RouteComposition
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

private theorem terminal_split (p : Parity) (s : State) (b : Bool) :
    terminalMoves p s b = (terminalMoves p s b).dropLast ++ [storeLast p s b] := by
  rw [terminal_decomposition]
  cases p <;> rfl

/-- The source's final patched DST occurs once, at the end of the native store. -/
theorem nativeStore_split (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b =
      (nativeStorePiece p s b).dropLast ++ [storeLast p s b] := by
  let pre := startMoves p s b ++
    (List.finRange (northRunCount b (output s b).1)).map
      (Tile.Construction.Passes.Fan.NorthRunReceivers.nativeRunMove p s b) ++
    storeBridge p s b :: (terminalMoves p s b).dropLast
  have hshape : nativeStorePiece p s b = pre ++ [storeLast p s b] := by
    rw [nativeStore_decomposition,terminal_split]
    simp only [pre,List.append_assoc,List.cons_append]
  rw [hshape]
  simp

#print axioms terminal_split
#print axioms nativeStore_split

end Tile.Construction.Passes.Fan.StoreExcursionCompose
