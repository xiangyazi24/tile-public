/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralHeadSteps
public import Tile.Section4.U4.FanStructuralHeadGateFibre

@[expose] public section


/-! Exact source-local frontier update at the three head forks. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralHeadForkSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralHeadBays
open Tile.Section4.U4.FanStructuralHeadSegments
open Tile.Section4.U4.FanStructuralHeadPolyline
open Tile.Section4.U4.FanStructuralHeadLocal
open Tile.Section4.U4.FanStructuralHeadGateFibre
open Tile.Section4.U4.FanStructuralCanonicalInventory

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
        gatePoint k ∉ Tile.Section4.Round3.Q6StructuralGuide.axisSegment ab.1 ab.2 := by
      fin_cases k <;> decide +kernel
    exact (hfresh ab hab) hseg

theorem gatePosition_not_headOccupied (k : Bay)
    (i : Fin (headPoints (-1)).length) :
    gatePosition k ∉ headOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hne : gatePosition k ≠ pos (-1) 8 5 := by
      fin_cases k <;> decide +kernel
    exact hne hparent
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hpast
    have hjb : j < (headPoints (-1)).length := by
      have hjlt : j < i.val := Finset.mem_range.mp hj
      omega
    have hpt : point (headPoints (-1)) ⟨j,hjb⟩ = gatePoint k := by
      apply ptPos_injective
      simpa [headPositionNat,hjb,headPosition,gatePoint,gatePosition_eq] using heq
    exact gatePoint_not_headPoints k (by
      rw [← hpt]
      exact List.getElem_mem hjb)

theorem continuing_neighbor (k : Fin 2) :
    nbr (headPosition (bayForkIndex (continuingBay k))) zm =
      headPosition (bayNextIndex k) := by
  fin_cases k <;> decide +kernel

#print axioms gatePoint_not_headPoints
#print axioms gatePosition_not_headOccupied

end Tile.Section4.U4.FanStructuralHeadForkSteps
