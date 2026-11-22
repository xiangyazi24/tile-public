/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Templates
public import Tile.Construction.Passes.Tdn.KSep

@[expose] public section


/-!
# Source phase and physical slot of generated TDN cells

This refines the all-word local shape with the phase and physical slot of the TDN position
schedule (`Tile.Construction.Passes.Tdn.Chain.fullCells_kind`). In particular a west segment cannot
occur at slot zero.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossTdnPhysicalShape

open Tile.Construction.Passes.Tdn.KPass (fullCells)
open Tile.Construction.Passes.Tdn.KTables
open Tile.Construction.Chain.TdnBox
open Tile.Construction.Chain.Templates
open Tile.Construction.Chain.RetentionHome (Lz)
open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

/-- Exact source-list phase and the slot constraint attached to that phase. -/
def TdnPieceAt (m k : ℕ) (c : Cell) : Prop :=
  (∃ p b, c ∈ stationCells p b) ∨
  (∃ p, c ∈ prefixCells p ∧ k = 0) ∨
  (∃ p east, c ∈ segCells p east ∧
    ((east = true ∧ k = 0) ∨ (east = false ∧ 1 ≤ k))) ∨
  (∃ p, c ∈ headCells p ∧ k = m)

/-- Every original generated TDN cell has a literal source phase and its
physical slot; the result remains uniform over all generated words. -/
theorem tdnCells_physical_shape (n : ℕ)
    {v : Tile.Construction.Model.Scale.Pt}
    (hv : v ∈ tdnCells n) :
    ∃ (m k : ℕ) (c : Cell), (m : ℤ) + 1 = Lz n ∧ k ≤ m ∧
      TdnPieceAt m k c ∧
      v = (c.1 - 32 * (k : ℤ) + 32 * (m : ℤ), c.2.1, c.2.2) := by
  obtain ⟨p, b, w, u, hw, q, hq, rfl⟩ := hv
  obtain ⟨κ, k, c, hc, ⟨hk, -⟩, rfl⟩ := Tile.Construction.Passes.Tdn.Chain.fullCells_kind hq
  refine ⟨w.length, k, c, hw, ?_, ?_, legLocal_cAt_slot w u c k⟩
  · cases κ <;> simp only [Tile.Construction.Passes.Tdn.KSep.slotOK] at hk <;> omega
  · cases κ <;> simp only [Tile.Construction.Passes.Tdn.KSep.slotOK,
                  Tile.Construction.Passes.Tdn.KSep.kCells] at hk hc
    · exact Or.inl ⟨p, _, hc⟩
    · exact Or.inr (Or.inl ⟨p, hc, hk⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, true, hc, Or.inl ⟨rfl, hk⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨p, false, hc, Or.inr ⟨rfl, hk.1⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hc, hk⟩))

end Tile.Construction.Chain.CrossTdnPhysicalShape

#print axioms Tile.Construction.Chain.CrossTdnPhysicalShape.tdnCells_physical_shape
