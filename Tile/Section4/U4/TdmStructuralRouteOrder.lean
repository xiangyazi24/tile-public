/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TdmStructuralRouteShear

@[expose] public section


/-!
The source order of a keyed TDM return route, expressed by structural roles.
The parameter `n0` means one first reset block plus `n0` middle reset blocks,
so the source station count is `n0 + 1`.  Translation of repeated blocks does
not change their physical tile types.

The outer-shear order inserts each Fin-7 bridge immediately before the shifted
endpoint role, matching the stateful Python traversal while retaining a small
finite semantic index.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.TdmStructuralRouteOrder

open Tile.ATAM Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.TdmStructuralCore
open Tile.Section4.U4.TdmStructuralRouteFamily
open Tile.Section4.U4.TdmStructuralRouteShear
open Tile.Section4.U4.DelayStructuralRouteGeometry

def tailRoles : List Role :=
  (List.finRange (tailPoints 31 0 false).length).map Role.tail

def lowerFirstRoles : List Role :=
  (List.finRange (lowerPoints 31 0 true).length).map Role.lowerFirst

def lowerMiddleRoles : List Role :=
  (List.finRange (lowerPoints 31 0 false).length).map Role.lowerMiddle

def westRoles : List Role :=
  (List.finRange 30).map Role.west

def headRoles : List Role :=
  (List.finRange (headPoints (-1) 0).length).map Role.head

def firstBlock : List Role :=
  lowerFirstRoles ++ westRoles ++ [.middleFork]

def middleBlock : List Role :=
  lowerMiddleRoles ++ westRoles ++ [.middleFork]

/-- Exact pre-shear source order for `n0 + 1` stations. -/
def routeRoleOrder (n0 : Nat) : List Role :=
  tailRoles ++ [.tailFork] ++ firstBlock ++
    (List.replicate n0 middleBlock).flatten ++ headRoles

theorem routeRoleOrder_length (n0 : Nat) :
    (routeRoleOrder n0).length = 65 + 78 * (n0 + 1) := by
  have htail : (tailPoints 31 0 false).length = 13 := by decide
  have hfirst : (lowerPoints 31 0 true).length = 47 := by decide
  have hmiddle : (lowerPoints 31 0 false).length = 47 := by decide
  have hhead : (headPoints (-1) 0).length = 51 := by decide
  simp [routeRoleOrder, tailRoles, firstBlock, middleBlock,
    lowerFirstRoles, lowerMiddleRoles, westRoles, headRoles,
    htail, hfirst, hmiddle, hhead]
  omega

def bridgeRoles (c : Crossing) : List ShearedRole :=
  (List.finRange 7).map (ShearedRole.bridge c)

/-- Insert one bridge chain immediately before each shifted endpoint role. -/
def expandRole : Role → List ShearedRole
  | r@(.lowerFirst i) =>
      if i.val = 11 then bridgeRoles .lowerFirstUp ++ [.base r]
      else if i.val = 36 then bridgeRoles .lowerFirstDown ++ [.base r]
      else [.base r]
  | r@(.lowerMiddle i) =>
      if i.val = 11 then bridgeRoles .lowerMiddleUp ++ [.base r]
      else if i.val = 36 then bridgeRoles .lowerMiddleDown ++ [.base r]
      else [.base r]
  | r@(.head i) =>
      if i.val = 12 then bridgeRoles .headUp ++ [.base r]
      else [.base r]
  | r => [.base r]

def shearedRoleOrder (n0 : Nat) : List ShearedRole :=
  (routeRoleOrder n0).flatMap expandRole

def shearedTileOrder (j : Pass) (mu : Mode) (p : Parity) (n0 : Nat) :
    List (PhysicalTile 3 String) :=
  (shearedRoleOrder n0).map (shearedRoleTile j mu p)

theorem base_mem_shearedRoleOrder (n0 : Nat) (r : Role)
    (hr : r ∈ routeRoleOrder n0) :
    .base r ∈ shearedRoleOrder n0 := by
  simp only [shearedRoleOrder, List.mem_flatMap]
  refine ⟨r, hr, ?_⟩
  cases r with
  | tail i => simp [expandRole]
  | tailFork => simp [expandRole]
  | lowerFirst i =>
      by_cases h₁ : i.val = 11
      · simp [expandRole, h₁]
      · by_cases h₂ : i.val = 36 <;> simp [expandRole, h₁, h₂]
  | lowerMiddle i =>
      by_cases h₁ : i.val = 11
      · simp [expandRole, h₁]
      · by_cases h₂ : i.val = 36 <;> simp [expandRole, h₁, h₂]
  | west i => simp [expandRole]
  | middleFork => simp [expandRole]
  | head i =>
      by_cases h : i.val = 12 <;> simp [expandRole, h]

theorem lowerFirstUp_bridge_mem (n0 : Nat) (k : Fin 7)
    (hr : Role.lowerFirst ⟨11, by decide⟩ ∈ routeRoleOrder n0) :
    .bridge .lowerFirstUp k ∈ shearedRoleOrder n0 := by
  simp only [shearedRoleOrder, List.mem_flatMap]
  refine ⟨.lowerFirst ⟨11, by decide⟩, hr, ?_⟩
  fin_cases k <;> simp [expandRole, bridgeRoles]

theorem headUp_bridge_mem (n0 : Nat) (k : Fin 7)
    (hr : Role.head ⟨12, by decide⟩ ∈ routeRoleOrder n0) :
    .bridge .headUp k ∈ shearedRoleOrder n0 := by
  simp only [shearedRoleOrder, List.mem_flatMap]
  refine ⟨.head ⟨12, by decide⟩, hr, ?_⟩
  fin_cases k <;> simp [expandRole, bridgeRoles]

/-- Two source stations already exhibit every physical route role: the first
station supplies `lowerFirst`, and the replicated middle station supplies
`lowerMiddle`.  Longer routes repeat these same physical types. -/
theorem routeRole_mem_two (r : Role) : r ∈ routeRoleOrder 1 := by
  cases r with
  | tail i =>
      simp [routeRoleOrder, tailRoles]
  | tailFork =>
      simp [routeRoleOrder]
  | lowerFirst i =>
      simp [routeRoleOrder, firstBlock, lowerFirstRoles]
  | lowerMiddle i =>
      simp [routeRoleOrder, middleBlock, lowerMiddleRoles]
  | west i =>
      simp [routeRoleOrder, firstBlock, westRoles]
  | middleFork =>
      simp [routeRoleOrder, firstBlock]
  | head i =>
      simp [routeRoleOrder, headRoles]

theorem crossing_after_mem_two (c : Crossing) :
    (match c with
      | .lowerFirstUp => Role.lowerFirst ⟨11, by decide⟩
      | .lowerFirstDown => Role.lowerFirst ⟨36, by decide⟩
      | .lowerMiddleUp => Role.lowerMiddle ⟨11, by decide⟩
      | .lowerMiddleDown => Role.lowerMiddle ⟨36, by decide⟩
      | .headUp => Role.head ⟨12, by decide⟩) ∈ routeRoleOrder 1 := by
  cases c <;> apply routeRole_mem_two

theorem bridge_mem_shearedRoleOrder_two (c : Crossing) (k : Fin 7) :
    .bridge c k ∈ shearedRoleOrder 1 := by
  simp only [shearedRoleOrder, List.mem_flatMap]
  refine ⟨match c with
    | .lowerFirstUp => Role.lowerFirst ⟨11, by decide⟩
    | .lowerFirstDown => Role.lowerFirst ⟨36, by decide⟩
    | .lowerMiddleUp => Role.lowerMiddle ⟨11, by decide⟩
    | .lowerMiddleDown => Role.lowerMiddle ⟨36, by decide⟩
    | .headUp => Role.head ⟨12, by decide⟩,
    crossing_after_mem_two c, ?_⟩
  cases c <;> fin_cases k <;> simp [expandRole, bridgeRoles]

/-- The finite semantic index is exactly witnessed by the two-station source
order after inserting the five shear bridges. -/
theorem shearedRole_mem_two (r : ShearedRole) :
    r ∈ shearedRoleOrder 1 := by
  cases r with
  | base r => exact base_mem_shearedRoleOrder 1 r (routeRole_mem_two r)
  | bridge c k => exact bridge_mem_shearedRoleOrder_two c k

theorem mem_shearedTileOrder_two_iff (j : Pass) (mu : Mode) (p : Parity)
    (t : PhysicalTile 3 String) :
    t ∈ shearedTileOrder j mu p 1 ↔
      ∃ r : ShearedRole, shearedRoleTile j mu p r = t := by
  constructor
  · intro ht
    rw [shearedTileOrder] at ht
    obtain ⟨r, hr, hrt⟩ := List.mem_map.mp ht
    exact ⟨r, hrt⟩
  · rintro ⟨r, rfl⟩
    rw [shearedTileOrder]
    exact List.mem_map.mpr ⟨r, shearedRole_mem_two r, rfl⟩

#print axioms routeRoleOrder_length
#print axioms base_mem_shearedRoleOrder
#print axioms lowerFirstUp_bridge_mem
#print axioms headUp_bridge_mem
#print axioms routeRole_mem_two
#print axioms shearedRole_mem_two
#print axioms mem_shearedTileOrder_two_iff

end Tile.Section4.U4.TdmStructuralRouteOrder
