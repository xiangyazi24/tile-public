/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReleaseForkBranch
public import Tile.ATAM.DeclaredPass

@[expose] public section


/-! The real station pass occupies the upper neighbor of the first release
fork, so the two-vacant-neighbor certificate is not its reachable cut. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReleaseGuideBlocker

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.Round3.PassDriver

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

/-- The last station's guide blocker occurs in every full pass schedule at
the origin, independent of the earlier word and its translated stations. -/
theorem guideBlocker_mem_passSchedule (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool) :
    ({ position := pos 31 8 6,
       tile := guideTile p (nextState ((fanDriver p).lastStation s b w).1
         ((fanDriver p).lastStation s b w).2) guideBlockerIndex } : S.Placement) ∈
      (fanDriver p).passSchedule S s (b :: w) := by
  apply (Driver.mem_passSchedule (fanDriver p) S s (b :: w) _).mpr
  refine ⟨(((fanDriver p).lastStation s b w).1,
    ((fanDriver p).lastStation s b w).2, ([] : List Bool)),
    Driver.lastStation_mem_stations (fanDriver p) s b w,
    (pos 31 8 6,guideTile p
      (nextState ((fanDriver p).lastStation s b w).1
        ((fanDriver p).lastStation s b w).2) guideBlockerIndex),
    guideBlocker_mem_station p _ _,?_⟩
  simpa [Driver.origin_zero,translate_zero,translateMove,Move.toPlacement]

/-- Any forced realization of the actual station schedule leaves its guide
blocker present at the upper neighbor of the release fork. -/
theorem guideBlocker_occupied_at_pass_end (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (L : Nat) (F : ForcedPrefix S L)
    (hplaces : List.ofFn (fun i : Fin L =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
      (fanDriver p).passSchedule S s (b :: w)) :
    ¬ Configuration.Vacant (F.state (Fin.last L)).1 (pos 31 8 6) := by
  have hmem := guideBlocker_mem_passSchedule S p s b w
  rw [← hplaces] at hmem
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
  have hpos : F.pos i = pos 31 8 6 := by
    have hp := congrArg (fun pl : S.Placement => pl.position) hi
    simpa using hp
  rw [← hpos]
  exact F.occupied_last i

/-- The source station pass blocks every upper-branch tile at the fork's
neighbor cell, even though upperStart has a physical stock receiver. -/
theorem no_upper_attach_at_pass_end (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (L : Nat) (F : ForcedPrefix S L)
    (hplaces : List.ofFn (fun i : Fin L =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
      (fanDriver p).passSchedule S s (b :: w))
    (t : PhysicalTile 3 Label) :
    ¬ S.CanAttach (F.state (Fin.last L)) (pos 31 8 6) t := by
  intro hattach
  exact guideBlocker_occupied_at_pass_end S p s b w L F hplaces hattach.2.1

#print axioms guideBlocker_point
#print axioms guideBlocker_mem_station
#print axioms guideBlocker_mem_passSchedule
#print axioms guideBlocker_occupied_at_pass_end
#print axioms no_upper_attach_at_pass_end

end Tile.Section4.U4.FanStructuralReleaseGuideBlocker
