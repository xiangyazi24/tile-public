/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralLowerWestRoute
public import Tile.ATAM.SpatialBlock
public import Tile.Checker.FiniteSingletonRouteEffect
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.U4.FanStructuralHeadFibre
public import Tile.Section4.U4.FanStructuralReleaseTailFork
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Section4.U4.FanStructuralReleaseLowerHandoff
public import Tile.Section4.Round3.CrossBlock

@[expose] public section


/-! The source lower and west corridors carry the singleton frontier to the
middle fork, starting at the station-release handoff's second lower move. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralLowerWestConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralLowerPolyline
open Tile.Section4.U4.FanStructuralLowerSteps
open Tile.Section4.U4.FanStructuralLowerWestJoint
open Tile.Section4.U4.FanStructuralWestForkJoint
open Tile.Section4.U4.FanStructuralLowerWestRoute
open Tile.Section4.U4.FanStructuralReleaseLowerHandoff

def lowerWestPrefix (p : Parity) : List (PhysicalMove 3 Label) :=
  (List.range' 1 ((lowerPoints true 31).length-1)).map (lowerMoveNat p) ++
    (List.range' 0 30).map (westMoveNat p)

theorem lowerWestPrefix_exit (p : Parity) :
    lowerWestPrefix p ++ [middleMove p] = lowerWestRoute p := by
  simp only [lowerWestPrefix,lowerWestRoute,List.append_assoc]

theorem lowerWestPrefix_first (p : Parity) :
    ∃ rest, lowerWestPrefix p = lowerSecond p :: rest := by
  have hlen : 0 < (lowerPoints true 31).length - 1 := by decide +kernel
  let rest := ((List.range' 2 ((lowerPoints true 31).length-2)).map
    (lowerMoveNat p)) ++ (List.range' 0 30).map (westMoveNat p)
  refine ⟨rest,?_⟩
  have hlen' : ((lowerPoints true 31).length-1) =
      ((lowerPoints true 31).length-2)+1 := by omega
  simp only [lowerWestPrefix,rest]
  rw [hlen',List.range'_succ,List.map_cons]
  have hfirst : lowerMoveNat p 1 = lowerSecond p := by
    cases p <;> decide +kernel
  rw [hfirst]
  congr 1


end Tile.Section4.U4.FanStructuralLowerWestConsumer
