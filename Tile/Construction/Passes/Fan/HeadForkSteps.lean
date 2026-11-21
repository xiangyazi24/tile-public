/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadSteps
public import Tile.Construction.Passes.Fan.HeadGateFibre

@[expose] public section


/-! Exact source-local frontier update at the three head forks. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadForkSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.HeadBays
open Tile.Construction.Passes.Fan.HeadSegments
open Tile.Construction.Passes.Fan.HeadPolyline
open Tile.Construction.Passes.Fan.HeadLocal
open Tile.Construction.Passes.Fan.HeadGateFibre
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

def gatePosition (k : Bay) : Position 3 :=
  nbr (headPosition (bayForkIndex k)) zp

theorem gatePosition_eq (k : Bay) :
    gatePosition k = pos (-1) 18 (-(21 * (k.val : Int))) := by
  fin_cases k <;> decide +kernel

def gatePoint (k : Bay) : Pt := (-1,18,-(21 * (k.val : Int)))

theorem gatePoint_not_headPoints (k : Bay) :
    gatePoint k ∉ headPoints (-1) := by
  rw [headPoints_eq_segments]
  simp only [List.singleton_append,List.mem_cons,List.mem_flatMap,
    List.mem_nil_iff,or_false,not_or]
  constructor
  · fin_cases k <;> decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ headSegments,
        gatePoint k ∉ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
      fin_cases k <;> decide +kernel
    exact (hfresh ab hab) hseg

#print axioms gatePoint_not_headPoints

end Tile.Construction.Passes.Fan.HeadForkSteps
