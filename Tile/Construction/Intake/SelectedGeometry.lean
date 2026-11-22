/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.PrefixRet
import Tile.Construction.Native.ClaimFactsS4
import Tile.Construction.Select.Fits
import Tile.Construction.Select.TraceProved

set_option autoImplicit false

namespace Tile.Construction.Intake.SelectedGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Chain.RetentionCommit (at_)
open Tile.Construction.Model.ServiceInstallLayout
  (slice incoming opp gX gY)
open Tile.Construction.Model.PayloadScale (r5C r5M)

section RawRet

open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced

/-- RET_START climbs and runs south in the column `x = 49` (up to `y = 39`), then runs west at
`y = 8`; the first fork stays at `y = 8`.  Read off the corners of the rule
(`Tile.Construction.Return.WinnerReturnForced.hCells_eq`): every cell lies in the column `x = 49, y
≤ 39` or in the region `x ≤ 49, y ≤ 38`. -/
private theorem ret_head_bound :
    ∀ c ∈ hCells, c.1 ≤ 49 ∧ c.2.1 ≤ 39 ∧
      (c.2.1 = 39 → c.1 = 49) := by
  have key : ∀ c : Tile.Construction.Return.Generated.Cell,
      (∃ r ∈ ([(49, 49, -100, 39, -100, 100), (-100, 49, -100, 38, -100, 100)] :
          List Tile.Geometry.SegmentCorners.Bounds),
        Tile.Geometry.SegmentCorners.InBounds r c) →
        c.1 ≤ 49 ∧ c.2.1 ≤ 39 ∧ (c.2.1 = 39 → c.1 = 49) := by
    rintro c ⟨r, hr, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals
      simp only [Tile.Geometry.SegmentCorners.InBounds, Tile.Geometry.Segments.InReg] at hc
      obtain ⟨h1, h2, -, h4, -, -⟩ := hc
      exact ⟨by omega, by omega, fun _ => by omega⟩
  rw [hCells_eq, hCellsR]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact key c (Tile.Geometry.SegmentCorners.polyline_pairsIn _ (by
      simp [Tile.Geometry.SegmentCorners.PairsIn, Tile.Geometry.SegmentCorners.InBounds,
        Tile.Geometry.Segments.InReg, startCorners]) c hc)
  · exact key c (Tile.Geometry.SegmentCorners.polyline_pairsIn _ (by
      simp [Tile.Geometry.SegmentCorners.PairsIn, Tile.Geometry.SegmentCorners.InBounds,
        Tile.Geometry.Segments.InReg, ainCorners]) c hc)

/-- The region `x ≤ 49, y ≤ 21` (with generous other bounds). -/
private def BodyReg (c : Tile.Construction.Return.Generated.Cell) : Prop :=
  Tile.Geometry.Segments.InReg (-100) 49 (-100) 21 (-100) 100 c

/-- A polyline whose corners lie in `BodyReg` lies in it. -/
private theorem body_poly {xs : List Tile.Construction.Return.Generated.Cell}
    (h : ∀ c ∈ xs, BodyReg c) : ∀ c ∈ Tile.Geometry.Segments.polyline xs, BodyReg c :=
  Tile.Geometry.SegmentCorners.polyline_inReg h

/-- Every other template cell, and the C' entry, has `x ≤ 49` and `y ≤ 21`: their corners do
(`Tile.Construction.Return.WinnerReturnForced.aPCells_eq` and the other rule equations). -/
private theorem ret_body_bound :
    ∀ c ∈ aPCells ++ astopCells ++ binCells ++ bPCells ++
      bstopCells ++ [cprimeIn.cell],
      c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by
  have hA : ∀ c ∈ aPCellsR, BodyReg c := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact body_poly (by simp [BodyReg, Tile.Geometry.Segments.InReg, acontCorners]) c hc
    · exact body_poly (by simp [BodyReg, Tile.Geometry.Segments.InReg, ainCorners]) c hc
  have hS : ∀ c ∈ astopCellsR, BodyReg c :=
    body_poly (by simp [BodyReg, Tile.Geometry.Segments.InReg, astopCorners])
  have hB : ∀ c ∈ binCellsR, BodyReg c :=
    body_poly (by simp [BodyReg, Tile.Geometry.Segments.InReg, binCorners])
  have hP : ∀ c ∈ bPCellsR, BodyReg c := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact body_poly (by simp [BodyReg, Tile.Geometry.Segments.InReg, bcontCorners]) c hc
    · exact hB c hc
  have hT : ∀ c ∈ bstopCellsR, BodyReg c :=
    body_poly (by simp [BodyReg, Tile.Geometry.Segments.InReg, bstopCorners])
  have hE : BodyReg cprimeCellR := by simp [BodyReg, Tile.Geometry.Segments.InReg, cprimeCellR]
  rw [aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq, cprimeIn_cellR]
  intro c hc
  have hc' : BodyReg c := by
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | rfl
    exacts [hA c hc, hS c hc, hB c hc, hP c hc, hT c hc, hE]
  obtain ⟨-, h2, -, h4, -, -⟩ := hc'
  exact ⟨h2, h4⟩

private theorem bodyA {T : List Tile.Construction.Return.Generated.Cell}
    (hT : ∀ c ∈ T, c.1 ≤ 49 ∧ c.2.1 ≤ 21)
    {n m : ℕ} {c : Tile.Construction.Return.Generated.Cell}
    {O : ℤ → Prop} (hc : InA m T O c)
    (hO : ∀ i, O i → i ≤ n) :
    c.1 ≤ 32 * (n : ℤ) + 49 ∧ c.2.1 < 17 * (m : ℤ) + 39 := by
  obtain ⟨i, hi, t, ht, rfl⟩ := hc
  obtain ⟨hx, hy⟩ := hT t ht
  have hi' := hO i hi
  simp only [addCell, aAnchor]
  omega

private theorem bodyB {T : List Tile.Construction.Return.Generated.Cell}
    (hT : ∀ c ∈ T, c.1 ≤ 49 ∧ c.2.1 ≤ 21)
    {n m : ℕ} {c : Tile.Construction.Return.Generated.Cell}
    {O : ℤ → Prop} (hc : InB T O c)
    (hO : ∀ i, O i → i ≤ m) :
    c.1 ≤ 32 * (n : ℤ) + 49 ∧ c.2.1 < 17 * (m : ℤ) + 39 := by
  obtain ⟨i, hi, t, ht, rfl⟩ := hc
  obtain ⟨hx, hy⟩ := hT t ht
  have hi' := hO i hi
  simp only [addCell, bAnchor]
  omega

theorem ret_cells_cone (n m : ℕ)
    (c : Tile.Construction.Return.Generated.Cell)
    (hc : c ∈ cellsWA n m ++ cellsWB m) :
    c.1 ≤ 32 * (n : ℤ) + 49 ∧
      c.2.1 ≤ 17 * (m : ℤ) + 39 ∧
      (c.2.1 = 17 * (m : ℤ) + 39 →
        c.1 = 32 * (n : ℤ) + 49) := by
  have ha : ∀ c ∈ aPCells, c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by
    intro c hc
    apply ret_body_bound c
    simp only [List.mem_append]
    tauto
  have hs : ∀ c ∈ astopCells, c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by
    intro c hc
    apply ret_body_bound c
    simp only [List.mem_append]
    tauto
  have hb : ∀ c ∈ binCells, c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by
    intro c hc
    apply ret_body_bound c
    simp only [List.mem_append]
    tauto
  have hp : ∀ c ∈ bPCells, c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by
    intro c hc
    apply ret_body_bound c
    simp only [List.mem_append]
    tauto
  have ht : ∀ c ∈ bstopCells, c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by
    intro c hc
    apply ret_body_bound c
    simp only [List.mem_append]
    tauto
  have he : ∀ c ∈ [cprimeIn.cell], c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by
    intro c hc
    apply ret_body_bound c
    simp only [List.mem_append]
    tauto
  rcases List.mem_append.mp hc with hA | hB
  · rcases mem_cellsWA hA with hh | hh | hh
    · obtain ⟨i, hi, t, ht, rfl⟩ := hh
      obtain ⟨hx, hy, ha⟩ := ret_head_bound t ht
      simp only [addCell, aAnchor]
      omega
    · have h := bodyA (n := n) ha hh (by intro i hi; omega)
      exact ⟨h.1, h.2.le, by omega⟩
    · have h := bodyA (n := n) hs hh (by intro i hi; omega)
      exact ⟨h.1, h.2.le, by omega⟩
  · rcases mem_cellsWB hB with hh | hh | hh | hh
    · have h := bodyB (n := n) (m := m) hb hh (by intro i hi; omega)
      exact ⟨h.1, h.2.le, by omega⟩
    · have h := bodyB (n := n) (m := m) hp hh (by intro i hi; omega)
      exact ⟨h.1, h.2.le, by omega⟩
    · have h := bodyB (n := n) (m := m) ht hh (by intro i hi; omega)
      exact ⟨h.1, h.2.le, by omega⟩
    · have h := bodyB (n := n) (m := m) he hh (by intro i hi; omega)
      exact ⟨h.1, h.2.le, by omega⟩

end RawRet

noncomputable section

--/: keep the generated installed stock opaque.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1} {sp : ℕ}
  {dec : List (Option ℕ)}

local notation "D" => Tile.Construction.Native.KeysClaims.nD code hcode hseed sp dec
local notation "U" => Tile.Construction.Model.Witness.R5CodeData.simulator D

end
end Tile.Construction.Intake.SelectedGeometry

#print axioms Tile.Construction.Intake.SelectedGeometry.ret_cells_cone