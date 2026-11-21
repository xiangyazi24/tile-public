/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReleaseForkBranch
public import Tile.ATAM.DeclaredPass

@[expose] public section


/-! The real station pass occupies the upper neighbor of the first release
fork, so the two-vacant-neighbor certificate is not its reachable cut. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseGuideBlocker

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.Driver
open Tile.Construction.Passes.Driver

def guideBlockerIndex : Fin 63 := ⟨40,by decide⟩

/-- This is the actual guide cell immediately above the first release fork. -/
theorem guideBlocker_point : thisPoint guideBlockerIndex = (31,8,6) := by
  decide

theorem guideBlocker_mem_station (p : Parity) (s : State) (b : Bool) :
    (pos 31 8 6,guideTile p (nextState s b) guideBlockerIndex) ∈
      stationPiece p s b := by
  have hg : (pos 31 8 6,guideTile p (nextState s b) guideBlockerIndex) ∈
      guidePiece p (nextState s b) := by
    unfold guidePiece
    apply List.mem_map.mpr
    refine ⟨guideBlockerIndex,by simp,?_⟩
    simp only [guideBlocker_point]
  simp only [stationPiece,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl (Or.inr hg)

#print axioms guideBlocker_point
#print axioms guideBlocker_mem_station

end Tile.Construction.Passes.Fan.ReleaseGuideBlocker
