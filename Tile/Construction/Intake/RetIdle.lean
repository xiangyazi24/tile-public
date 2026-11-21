/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.SelectedGeometry
import Tile.Construction.Intake.ProbeTailRetSeparation
import Tile.Construction.Intake.TailRuns
import Tile.Construction.Native.ApexGeometryReduction

set_option autoImplicit false

namespace Tile.Construction.Intake.RetIdle

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
open Tile.Construction.Native.IntakeSeparation (apexLocal)
open Tile.Construction.Intake.TailConcrete (apexOff)

/-- A polyline whose corners lie in a region lies in it. -/
private theorem poly_reg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Tile.Construction.Return.Generated.Cell}
    (h : ∀ c ∈ xs, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ c ∈ Tile.Geometry.Segments.polyline xs, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 c :=
  Tile.Geometry.SegmentCorners.polyline_inReg h

/-- Route A (RET_START, the first fork, the A period, ASTOP) stays above the plane `z = 0`:
every corner of its rule does (`Tile.Construction.Return.WinnerReturnForced.hCells_eq` and the other rule equations). -/
private theorem ret_A_z :
    ∀ c ∈ hCells ++ aPCells ++ astopCells, 0 < c.2.2 := by
  have hR : ∀ c ∈ hCellsR ++ aPCellsR ++ astopCellsR,
      Tile.Geometry.Segments.InReg (-100) 100 (-100) 100 1 100 c := by
    intro c hc
    simp only [hCellsR, aPCellsR, astopCellsR, List.mem_append] at hc
    rcases hc with ((hc | hc) | (hc | hc)) | hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, startCorners]) c hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, ainCorners]) c hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, acontCorners]) c hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, ainCorners]) c hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, astopCorners]) c hc
  rw [hCells_eq, aPCells_eq, astopCells_eq]
  intro c hc
  obtain ⟨-, -, -, -, h, -⟩ := hR c hc
  omega

/-- Route B (BIN and the fork, the B period, BSTOP) and the C' entry stay in `x ≤ 1`: every
corner of its rule does. -/
private theorem ret_B_x :
    ∀ c ∈ binCells ++ bPCells ++ bstopCells ++ [cprimeIn.cell],
      c.1 ≤ 1 := by
  have hR : ∀ c ∈ binCellsR ++ bPCellsR ++ bstopCellsR ++ [cprimeCellR],
      Tile.Geometry.Segments.InReg (-100) 1 (-100) 100 (-100) 100 c := by
    intro c hc
    simp only [binCellsR, bPCellsR, bstopCellsR, List.mem_append, List.mem_singleton] at hc
    rcases hc with (((hc | (hc | hc)) | hc) | rfl)
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, binCorners]) c hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, bcontCorners]) c hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, binCorners]) c hc
    · exact poly_reg (by simp [Tile.Geometry.Segments.InReg, bstopCorners]) c hc
    · simp [Tile.Geometry.Segments.InReg, cprimeCellR]
  rw [binCells_eq, bPCells_eq, bstopCells_eq, cprimeIn_cellR]
  intro c hc
  obtain ⟨-, h, -, -, -, -⟩ := hR c hc
  exact h

/-- The A arm is above the apex plane. The B arm is on the far
left of that plane, even at the C-prime entry. -/
theorem ret_positive_z_or_left
    (n m : ℕ) (c : Tile.Construction.Return.Generated.Cell)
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

end Tile.Construction.Intake.RetIdle

#print axioms Tile.Construction.Intake.RetIdle.ret_positive_z_or_left