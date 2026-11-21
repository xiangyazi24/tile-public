/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.LowerWestRoute
public import Tile.ATAM.SpatialBlock
public import Tile.Checker.FiniteSingletonRouteEffect
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Passes.Fan.HeadFibre
public import Tile.Construction.Passes.Fan.ReleaseTailFork
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Construction.Passes.Fan.ReleaseLowerHandoff

@[expose] public section


/-! The source lower and west corridors carry the singleton frontier to the
middle fork, starting at the station-release handoff's second lower move. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.LowerPolyline
open Tile.Construction.Passes.Fan.LowerSteps
open Tile.Construction.Passes.Fan.LowerWestJoint
open Tile.Construction.Passes.Fan.WestForkJoint
open Tile.Construction.Passes.Fan.LowerWestRoute
open Tile.Construction.Passes.Fan.ReleaseLowerHandoff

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


end Tile.Construction.Passes.Fan.LowerWestConsumer
