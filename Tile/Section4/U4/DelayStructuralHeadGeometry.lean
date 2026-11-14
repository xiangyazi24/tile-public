/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStageGeometry

@[expose] public section


/-! The fixed source head climbs to the next-generation reader. This indexed
geometry is consumed by the structural head route required by head_phase. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralHeadGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralRouteGeometry
open Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralRouteContinuation
open Tile.Section4.U4.DelayStructuralStageGeometry

def headPosition (i : Fin (headPoints (-1) 0).length) : Position 3 :=
  pointPosition (point (headPoints (-1) 0) i)

def headIncoming (i : Fin (headPoints (-1) 0).length) : Direction 3 :=
  FanStructuralGuide.toward (point (headPoints (-1) 0) i)
    (prior (headPoints (-1) 0) (-1,8,5) i)

def headOutgoing (i : Fin (headPoints (-1) 0).length) : Direction 3 :=
  if h : i.val+1 < (headPoints (-1) 0).length then
    FanStructuralGuide.toward (point (headPoints (-1) 0) i)
      (point (headPoints (-1) 0) ⟨i.val+1,h⟩)
  else zp

/-- The source corner list has 51 head cells. -/
theorem head_length : (headPoints (-1) 0).length = 51 := by decide

/-- The source incoming and outgoing assignments never mask one another. -/
theorem head_ports_distinct : ∀ i, headIncoming i ≠ headOutgoing i := by decide

/-- Every internal source edge reaches the next head cell on its receiving face. -/
theorem head_internal_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ∀ h : i.val+1 < (headPoints (-1) 0).length,
      nbr (headPosition i) (headOutgoing i) = headPosition ⟨i.val+1,h⟩ ∧
      headIncoming ⟨i.val+1,h⟩ = (headOutgoing i).opposite := by decide

/-- An incoming neighbor is exactly the declared parent or predecessor. -/
theorem head_predecessor_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    (i.val = 0 → nbr (headPosition i) (headIncoming i) = pos (-1) 8 5) ∧
    (∀ h : 0 < i.val,
      nbr (headPosition i) (headIncoming i) = headPosition ⟨i.val-1,by omega⟩) := by decide

/-- The final source cell exposes the reader directly above it. -/
theorem head_final_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ¬i.val+1 < (headPoints (-1) 0).length →
      headPosition i = pos (-1) 18 0 ∧ headOutgoing i = zp ∧
      nbr (headPosition i) (headOutgoing i) = pos (-1) 18 1 := by decide

theorem headGeom_eq : headGeom =
    (List.finRange (headPoints (-1) 0).length).map headPosition := rfl

/-- The head plus the next-generation LU has no repeated position. -/
theorem head_exit_nodup : (headGeom ++ [pos (-1) 18 1]).Nodup := by decide

/-- The initial reset-fork parent is separate from the entire route. -/
theorem head_parent_fresh : pos (-1) 8 5 ∉ headGeom ++ [pos (-1) 18 1] := by decide

#print axioms head_internal_geometry
#print axioms head_predecessor_geometry
#print axioms head_exit_nodup
end Tile.Section4.U4.DelayStructuralHeadGeometry
