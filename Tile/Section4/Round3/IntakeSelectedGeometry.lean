/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.IntakeQ6Ret
import Tile.Section4.Round3.R5ClaimFactsS4
import Tile.Section4.Round3.R5SelectFits
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false

namespace Tile.Section4.Round3.IntakeSelectedGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service
open Tile.Section4.U4
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.RetentionR5Commit (at_)
open Tile.Section4.Round3.R5ServiceInstallLayout
  (slice incoming opp gX gY)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5FamNativeSelected2 (nR mR kR)

def RetCone (v : Pt) : Prop :=
  v.1 ≤ 0 ∧ v.2.1 ≤ 0 ∧ (v.2.1 = 0 → v.1 = 0)

def ConeAt (n : ℕ) (b : Macro) (s : Side) (p : Cell) : Prop :=
  ∃ v : Pt, RetCone v ∧ p = at_ n (slice.embed b) (rot v (opp s))

section RawRet

open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn

private theorem ret_head_bound :
    ∀ c ∈ hCells, c.1 ≤ 49 ∧ c.2.1 ≤ 39 ∧
      (c.2.1 = 39 → c.1 = 49) := by decide +kernel

private theorem ret_body_bound :
    ∀ c ∈ aPCells ++ astopCells ++ binCells ++ bPCells ++
      bstopCells ++ [cprimeIn.cell],
      c.1 ≤ 49 ∧ c.2.1 ≤ 21 := by decide +kernel

private theorem bodyA {T : List PassDriverReturnGenerated.Cell}
    (hT : ∀ c ∈ T, c.1 ≤ 49 ∧ c.2.1 ≤ 21)
    {n m : ℕ} {c : PassDriverReturnGenerated.Cell}
    {O : ℤ → Prop} (hc : InA m T O c)
    (hO : ∀ i, O i → i ≤ n) :
    c.1 ≤ 32 * (n : ℤ) + 49 ∧ c.2.1 < 17 * (m : ℤ) + 39 := by
  obtain ⟨i, hi, t, ht, rfl⟩ := hc
  obtain ⟨hx, hy⟩ := hT t ht
  have hi' := hO i hi
  simp only [addCell, aAnchor]
  omega

private theorem bodyB {T : List PassDriverReturnGenerated.Cell}
    (hT : ∀ c ∈ T, c.1 ≤ 49 ∧ c.2.1 ≤ 21)
    {n m : ℕ} {c : PassDriverReturnGenerated.Cell}
    {O : ℤ → Prop} (hc : InB T O c)
    (hO : ∀ i, O i → i ≤ m) :
    c.1 ≤ 32 * (n : ℤ) + 49 ∧ c.2.1 < 17 * (m : ℤ) + 39 := by
  obtain ⟨i, hi, t, ht, rfl⟩ := hc
  obtain ⟨hx, hy⟩ := hT t ht
  have hi' := hO i hi
  simp only [addCell, bAnchor]
  omega

theorem ret_cells_cone (n m : ℕ)
    (c : PassDriverReturnGenerated.Cell)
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
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1} {sp : ℕ}
  {dec : List (Option ℕ)}

local notation "D" => R5NativeKeysClaims.nD code hcode hseed sp dec
local notation "U" => R5Witness.R5CodeData.simulator D

section SelectedRow

open Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect

def slotX31B (D0 : Data) : Bool :=
  [false, true].all fun b => [false, true].all fun bp =>
    (D0.slots b bp).all fun x => decide (x.1 0 ≤ 31)

theorem slot_x_upper {D0 : Data}
    (h : slotX31B D0 = true) (b bp : Bool) (c : Position 3)
    (hc : c ∈ (D0.slots b bp).map Prod.fst) : c 0 ≤ 31 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  have hb : ∀ b bp : Bool,
      (D0.slots b bp).all (fun x => decide (x.1 0 ≤ 31)) = true := by
    intro b bp
    simp only [slotX31B, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true] at h
    cases b <;> cases bp
    exacts [h.1.1, h.1.2, h.2.1, h.2.2]
  have hg := List.all_eq_true.mp (hb b bp) x hx
  simpa using hg

end SelectedRow

end
end Tile.Section4.Round3.IntakeSelectedGeometry

#print axioms Tile.Section4.Round3.IntakeSelectedGeometry.ret_cells_cone