/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.StoreNorth

@[expose] public section


/-! The first native north-run tile is the thirteenth placement of the
actual odd DELAY driver template. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.StoreNorth
open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreBridge
open Tile.Construction.Passes.Delay.StorePrefix
open Tile.Construction.Passes.Delay.ReaderRoute
open Tile.Construction.Passes.Delay.Reader
open Tile.Construction.Passes.Delay.StoreDecoder
open Tile.Construction.Passes.Delay.Inventory

/-- Actual source prefix through the first north-run cell for either parity. -/
def readerFirstRunPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerCornerPrefix μ p s b ++
    [(pos (storeX p) (sourceStartY b + 1) 2,firstNorthRunTile μ p s b)]

/-- Append the first run cell to the checked common reader/store prefix. -/
theorem readerFirstRunPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A (readerCornerPrefix μ p s b))
    (hvacant : pos (storeX p) (sourceStartY b + 1) 2 ∉ A) :
    RouteOK S (canonicalIndex S.tileSet) A (readerFirstRunPrefix μ p s b) := by
  let B := Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
      (readerCornerPrefix μ p s b).dropLast
  have hp : pos (storeX p) (sourceStartY b) 1 ∈ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    simp [readerCornerPrefix,readerBridgePrefix]
  have hv : pos (storeX p) (sourceStartY b + 1) 2 ∉ B := by
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    cases p <;> cases b <;>
      simp_all [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,oddReaderStorePrefix,
        readerStoreRoute,readerPos,sourceStartY,branchY,storeX,pos]
  have hs : (readerCornerPrefix μ p s b).dropLast ++
      [(pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)] =
      readerCornerPrefix μ p s b := by simp [readerCornerPrefix]
  rw [←hs] at hpre
  have hlocal := corner_firstRun_localStep S hstock hpositive μ p s b B hp hv
  have h := Tile.Construction.Passes.Delay.IndexedRoute.route_splice S (canonicalIndex S.tileSet) A
    (readerCornerPrefix μ p s b).dropLast
    (pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)
    [(pos (storeX p) (sourceStartY b + 1) 2,firstNorthRunTile μ p s b)]
    hpre ⟨⟨yp,hlocal⟩,trivial⟩
  unfold readerFirstRunPrefix
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h

end Tile.Construction.Passes.Delay.PassRouteNorth

#print axioms Tile.Construction.Passes.Delay.PassRouteNorth.readerFirstRunPrefix_route
