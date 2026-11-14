/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStoreNorth

@[expose] public section


/-! The first native north-run tile is the thirteenth placement of the
actual odd DELAY driver template. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralPassRouteNorth

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralStoreNorth
open Tile.Section4.U4.DelayStructuralStoreCorner

open Tile.Section4.U4.DelayStructuralStoreBridge
open Tile.Section4.U4.DelayStructuralStorePrefix
open Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralStoreDecoder
open Tile.Section4.U4.DelayStructuralInventory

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
  let B := DelayStructuralIndexedRoute.occupiedAfter A (readerCornerPrefix μ p s b).dropLast
  have hp : pos (storeX p) (sourceStartY b) 1 ∈ B := by
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    right
    simp [readerCornerPrefix,readerBridgePrefix]
  have hv : pos (storeX p) (sourceStartY b + 1) 2 ∉ B := by
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    cases p <;> cases b <;>
      simp_all [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,oddReaderStorePrefix,
        readerStoreRoute,readerPos,sourceStartY,branchY,storeX,pos]
  have hs : (readerCornerPrefix μ p s b).dropLast ++
      [(pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)] =
      readerCornerPrefix μ p s b := by simp [readerCornerPrefix]
  rw [←hs] at hpre
  have hlocal := corner_firstRun_localStep S hstock hpositive μ p s b B hp hv
  have h := DelayStructuralIndexedRoute.route_splice S (canonicalIndex S.tileSet) A
    (readerCornerPrefix μ p s b).dropLast
    (pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)
    [(pos (storeX p) (sourceStartY b + 1) 2,firstNorthRunTile μ p s b)]
    hpre ⟨⟨yp,hlocal⟩,trivial⟩
  unfold readerFirstRunPrefix
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h

def oddReaderFirstRunPrefix (μ : Mode) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  oddReaderCornerPrefix μ s b ++
    [(pos (-1) (sourceStartY b + 1) 2, firstNorthRunTile μ .odd s b)]

private theorem odd_raw_first5_prefix (μ : Mode) (s : DState) (b : Bool) :
    [(pos 0 (sourceStartY b) 0, startTile μ .odd s b),
     (pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b),
     (pos (-1) (sourceStartY b) 1, bridgeStartTile μ .odd s b),
     (pos (-1) (sourceStartY b) 2, northCornerTile μ .odd s b),
     (pos (-1) (sourceStartY b + 1) 2, firstNorthRunTile μ .odd s b)]
      <+: rawStorePiece μ .odd s b := by
  let run := (List.finRange (northRunCount b (delta s b).1)).map fun i =>
    (pos (-1) (sourceStartY b + 1 + (i.val : Int)) 2,
      northRunTile μ .odd s b i)
  have hhead : run.head? =
      some (pos (-1) (sourceStartY b + 1) 2,
        firstNorthRunTile μ .odd s b) := by
    let n := northRunCount b (delta s b).1 - 1
    have hn : northRunCount b (delta s b).1 = n + 1 := by
      dsimp [n]
      have hp := northRunCount_pos b (delta s b).1
      omega
    simp [run, firstNorthRunTile]
    refine ⟨⟨0, northRunCount_pos b (delta s b).1⟩, ?_, by simp, rfl⟩
    simpa [List.head?_eq_getElem?, List.finRange,
      northRunCount_pos b (delta s b).1]
  have hrun : run =
      (pos (-1) (sourceStartY b + 1) 2,
        firstNorthRunTile μ .odd s b) :: run.tail := by
    cases hr : run with
    | nil => simp [hr] at hhead
    | cons x xs =>
        have hx : x = (pos (-1) (sourceStartY b + 1) 2,
            firstNorthRunTile μ .odd s b) := by
          simpa [hr] using hhead
        subst x
        simp [hr]
  refine ⟨run.drop 1 ++ oddTerminal μ .odd s b, ?_⟩
  have hdrop : run.drop 1 = run.tail := by
    cases hr : run <;> simp [hr]
  rw [hdrop]
  calc
    _ = [(pos 0 (sourceStartY b) 0, startTile μ .odd s b),
         (pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b),
         (pos (-1) (sourceStartY b) 1, bridgeStartTile μ .odd s b),
         (pos (-1) (sourceStartY b) 2, northCornerTile μ .odd s b)] ++
        (run ++ oddTerminal μ .odd s b) := by
      rw [hrun]
      simp [List.append_assoc]
    _ = rawStorePiece μ .odd s b := by
      simp [rawStorePiece, run, storeX, List.append_assoc]

theorem odd_firstRun_template_prefix (μ : Mode) (s : DState) (b : Bool) :
    oddReaderFirstRunPrefix μ s b <+:
      (DelayStructuralPassDriver.driver μ .odd).template s b := by
  let early : List (PhysicalMove 3 Label) :=
    [(pos 0 (sourceStartY b) 0, startTile μ .odd s b),
     (pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b),
     (pos (-1) (sourceStartY b) 1, bridgeStartTile μ .odd s b),
     (pos (-1) (sourceStartY b) 2, northCornerTile μ .odd s b),
     (pos (-1) (sourceStartY b + 1) 2, firstNorthRunTile μ .odd s b)]
  obtain ⟨tail,hraw⟩ := odd_raw_first5_prefix μ s b
  have hnative : early <+: nativeStorePiece μ .odd s b := by
    unfold nativeStorePiece
    rw [← hraw, List.flatMap_append]
    refine ⟨tail.flatMap (fun (q,t) =>
      let y := sourceStoreY (delta s b).1
      let translated := (northShift y q, changedStoreTile μ .odd s b q t)
      if q = pos (storeX .odd) y 2 then
        [storeBridge μ .odd s b, translated] else [translated]), ?_⟩
    generalize hw : (delta s b).1 = w
    cases b <;> cases w <;>
      simp [early, firstNorthRunTile, northShift, changedStoreTile,
        sourceStartY, sourceStoreY, storeX, pos] <;>
      (first
        | (constructor <;> (funext e; simp [hw]))
        | (funext e; simp [hw]))
  obtain ⟨nativeTail,hnative⟩ := hnative
  refine ⟨nativeTail ++ nativeReturnPiece μ .odd s b ++
    DelayStructuralGuide.guidePiece μ .odd (delta s b).2 ++
    [(pos 31 1 0, forkTile μ .odd s b)], ?_⟩
  change oddReaderFirstRunPrefix μ s b ++ _ = stationPiece μ .odd s b
  simp only [stationPiece, nativeStationPiece]
  rw [← hnative]
  simp [oddReaderFirstRunPrefix, oddReaderCornerPrefix,
    oddReaderBridgePrefix, oddReaderStorePrefix, readerStoreRoute,
    readerPiece, early, List.append_assoc]

theorem odd_firstRun_template_take (μ : Mode) (s : DState) (b : Bool) :
    ((DelayStructuralPassDriver.driver μ .odd).template s b).take 13 =
      oddReaderFirstRunPrefix μ s b := by
  obtain ⟨tail,h⟩ := odd_firstRun_template_prefix μ s b
  rw [← h]
  simp [oddReaderFirstRunPrefix, oddReaderCornerPrefix,
    oddReaderBridgePrefix, oddReaderStorePrefix,
    readerStoreRoute, readerPiece]

theorem driver_odd_firstRun_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ occupied)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ occupied)
    (hsecondVac : pos (-1) (sourceStartY b) 0 ∉ occupied)
    (hbridgeVac : pos (-1) (sourceStartY b) 1 ∉ occupied)
    (hcornerVac : pos (-1) (sourceStartY b) 2 ∉ occupied)
    (hfirstVac : pos (-1) (sourceStartY b + 1) 2 ∉ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (((DelayStructuralPassDriver.driver μ .odd).template s b).take 13) := by
  rw [odd_firstRun_template_take]
  exact readerFirstRunPrefix_route S hstock hpositive μ .odd s b occupied
    (oddReaderCornerPrefix_route S hstock hpositive μ s b occupied
      hparent hguard hreaderVac hstartVac hsecondVac hbridgeVac hcornerVac) hfirstVac

#check odd_firstRun_template_prefix
#print axioms odd_firstRun_template_prefix
#check odd_firstRun_template_take
#print axioms odd_firstRun_template_take
#check driver_odd_firstRun_route
#print axioms driver_odd_firstRun_route

end Tile.Section4.U4.DelayStructuralPassRouteNorth

#print axioms Tile.Section4.U4.DelayStructuralPassRouteNorth.readerFirstRunPrefix_route
