/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralMiddleForkLowerStep
public import Tile.Section4.U4.FanStructuralSegmentTranslation

@[expose] public section


/-! The fork handoff's enabled move is exactly the next middle segment head. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralMiddleSegmentFirst

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralMiddlePolyline
open Tile.Section4.U4.FanStructuralMiddleWestFullRoute
open Tile.Section4.U4.FanStructuralMiddleSteps
open Tile.Section4.U4.FanStructuralMiddleForkLowerFibre
open Tile.Section4.U4.FanStructuralMiddleSegmentIdentity
open Tile.Section4.U4.FanStructuralMiddleForkLowerStep

theorem base_middle_first (p : Parity) :
    (middleWestRoute p).head? = some (nextMiddleFirst p) := by
  have hlen : 0 < (lowerPoints false 31).length := middleFirstIndex.isLt
  have hr : (List.range' 0 (lowerPoints false 31).length).head? = some 0 := by
    cases h : (lowerPoints false 31).length with
    | zero => omega
    | succ k => simp [List.range'_succ]
  have hne : ((List.range' 0 (lowerPoints false 31).length).map
      (middleLowerMoveNat p)) ≠ [] := by
    have hm : 0 < ((List.range' 0 (lowerPoints false 31).length).map
        (middleLowerMoveNat p)).length := by simpa using hlen
    intro he
    simp [he] at hm
  rw [middleWestRoute]
  rw [List.append_assoc]
  rw [List.head?_append_of_ne_nil _ hne,
    List.head?_map,hr]
  have hmove : middleLowerMoveNat p 0 = nextMiddleFirst p := by
    rw [middleLowerMoveNat_eq p 0 hlen]
    have hi : (⟨0,hlen⟩ : Fin (lowerPoints false 31).length) =
        middleFirstIndex := Fin.ext rfl
    rw [hi]
    change (middlePosition middleFirstIndex,
      roleTile p (.lowerMiddle middleFirstIndex)) = _
    have hp : middlePosition middleFirstIndex = pos 31 8 4 := by rfl
    simp only [nextMiddleFirst,hp]
  simpa [hmove]

#print axioms base_middle_first
end Tile.Section4.U4.FanStructuralMiddleSegmentFirst
