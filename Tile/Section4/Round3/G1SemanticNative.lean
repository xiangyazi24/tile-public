/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.G1SemanticSchedule
import Tile.Section4.Round3.P5ApexWriteSeparation
import Tile.Section4.Round3.R5CertSelNativeProved
import Tile.Section4.Round3.R5DispEnvTail
import Tile.Section4.Round3.P5SchedVacNeed
import Tile.Section4.Round3.R5NativeDispData
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

/-! Actual native N1 seed replay of the semantic Q6 chronology. The system,
seed payload and first attachment are the original native objects. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.G1SemanticNative
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock Tile.Gadgets.Competition
open Tile.Section4.U4
open R5FamNativeIntake (laneF)
open Q6serGen (qInitial)
open PassDriver PassDriverQ6ser
open G1SemanticWord G1SemanticSchedule
open P5LawU (refP5)

noncomputable section
attribute [local irreducible] R5Platform.platform R5SeedInput.seedPayload

private theorem source_origin (k : Nat) :
    q6serDriver.origin k = pos (-32 * (k : Int)) 0 0 := by
  induction k with
  | zero =>
      funext i
      fin_cases i <;> simp [Driver.origin_zero, pos]
  | succ k ih =>
      rw [Driver.origin_succ, ih]
      funext i
      fin_cases i <;>
        simp [q6serDriver, Position.translate_apply, pos, Nat.cast_add] <;> ring

private theorem first_position_cancel (C : Nat) (p : Position 3) :
    Position.translate (Q6serRetFrame.qFrame C + q6serDriver.origin (C + 1)) p = p := by
  rw [source_origin]
  funext i
  fin_cases i <;>
    simp [Q6serRetFrame.qFrame, Position.translate_apply, pos, Nat.cast_add] <;> ring

private theorem replay_chain (T : System 3 String) (hτ : T.TemperatureOne)
    (start : T.State) (a : T.Placement) (rest : List T.Placement)
    (ha : T.CanAttach start a.position a.tile)
    (hchain : List.IsChain (PositiveBond T) (a :: rest))
    (hn : ((a :: rest).map System.Placement.position).Nodup)
    (hstock : ∀ m ∈ rest, m.tile ∈ T.tileSet)
    (hfree : ∀ m ∈ rest, Configuration.Vacant start.1 m.position) :
    ∃ finish, T.PlacementRun start (a :: rest) finish := by
  let after : T.State := T.attachState start a.position a.tile ha
  have hp : after.1 a.position = some a.tile := by
    dsimp only [after]
    rw [T.attachState_val]
    exact Configuration.place_same _ _ _
  have hparts := List.nodup_cons.mp hn
  have hv : ∀ m ∈ rest.map (fun m => (m.position, m.tile)),
      Configuration.Vacant after.1 m.1 := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have hne : p.position ≠ a.position := by
      intro he
      exact hparts.1 (List.mem_map.mpr ⟨p, hp, he⟩)
    dsimp only [after, Configuration.Vacant]
    rw [T.attachState_val, Configuration.place_of_ne _ _ hne]
    exact hfree p hp
  obtain ⟨finish, hr, _, _⟩ := T.placementRunPositivePath hτ after
    (a.position, a.tile) (rest.map fun m => (m.position, m.tile)) hp
    (path_of_chain T a rest hchain)
    (by simpa only [List.map_map, Function.comp_def] using hparts.2)
    (by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hstock p hp) hv
  have hrest : T.PlacementRun after rest finish := by
    simp only [List.map_map, Function.comp_def, System.placementOfNode] at hr
    change T.PlacementRun after (rest.map id) finish at hr
    simpa only [List.map_id] using hr
  exact ⟨finish, System.PlacementRun.cons ha hrest⟩

end
end Tile.Section4.Round3.G1SemanticNative
