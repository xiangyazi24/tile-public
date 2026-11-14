/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.IntakeSelectedGeometry
import Tile.Section4.Round3.P5RetSeparation
import Tile.Section4.Round3.R5IntakeTailRuns
import Tile.Section4.Round3.R5NativeApexGeometryReduction

set_option autoImplicit false

namespace Tile.Section4.Round3.IntakeRetIdle

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.Q6serRetFrame (retBase)
open Tile.Section4.Round3.R5NativeIntakeSeparation (apexLocal)
open Tile.Section4.Round3.R5IntakeTailConcrete (apexOff)

private theorem ret_A_z :
    ∀ c ∈ hCells ++ aPCells ++ astopCells, 0 < c.2.2 := by decide +kernel

private theorem ret_B_x :
    ∀ c ∈ binCells ++ bPCells ++ bstopCells ++ [cprimeIn.cell],
      c.1 ≤ 1 := by decide +kernel

/-- The A arm is above the apex plane. The B arm is on the far
left of that plane, even at the C-prime entry. -/
theorem ret_positive_z_or_left
    (n m : ℕ) (c : PassDriverReturnGenerated.Cell)
    (hc : c ∈ cellsWA n m ++ cellsWB m) :
    0 < c.2.2 ∨ c.1 ≤ 1 := by
  rcases List.mem_append.mp hc with ha | hb
  · rcases mem_cellsWA ha with ha | ha | ha
    all_goals
      obtain ⟨i, hi, t, ht, rfl⟩ := ha
      left
      have hz : 0 < t.2.2 := by
        apply ret_A_z t
        simp only [List.mem_append]
        tauto
      simpa only [addCell, aAnchor, zero_add] using hz
  · rcases mem_cellsWB hb with hb | hb | hb | hb
    all_goals
      obtain ⟨i, hi, t, ht, rfl⟩ := hb
      right
      have hx : t.1 ≤ 1 := by
        apply ret_B_x t
        simp only [List.mem_append]
        tauto
      simpa only [addCell, bAnchor, zero_add] using hx

theorem apexLocal_ne_ret
    (C M m : ℕ) (j : Fin 55)
    (en : PassDriverReturnGenerated.Entry)
    (hen : en ∈ walk (M + 1) m ++ [cprimeIn]) :
    apexLocal C M m j ≠ Position.translate (retBase C M) (cellPos en.cell) := by
  have hc : en.cell ∈ cellsWA (M + 1) m ++ cellsWB m := by
    rw [← walk_cells]
    exact List.mem_map_of_mem hen
  have hclass := ret_positive_z_or_left (M + 1) m en.cell hc
  have hx := (R5ZoneTable.apexOff_bounds j).1
  intro he
  have h0 := congrArg (fun q : Position 3 => q 0) he
  have h2 := congrArg (fun q : Position 3 => q 2) he
  rw [R5NativeIntakeSeparation.apexLocal_z] at h2
  simp only [Position.translate_apply, retBase, cellPos_two,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
  change 32 * ((C : ℤ) - M) +
      (apexOff j 0 + (32 * ((M + 1 : ℕ) : ℤ) + 49)) =
    32 * ((C : ℤ) - M) + en.cell.1 at h0
  push_cast at h0
  rcases hclass with hz | hx'
  · omega
  · omega

end Tile.Section4.Round3.IntakeRetIdle

#print axioms Tile.Section4.Round3.IntakeRetIdle.ret_positive_z_or_left
#print axioms Tile.Section4.Round3.IntakeRetIdle.apexLocal_ne_ret