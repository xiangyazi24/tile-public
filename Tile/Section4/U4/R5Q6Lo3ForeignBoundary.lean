/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralSpellingFields
public import Tile.Section4.U4.R5Q6Lo3Q6DAbsorption
public import Tile.Section4.U4.R5Q6Lo3ForeignFrames

@[expose] public section


/-! Boundary gates have a blank downward face. The finite checks below concern
only physical direction rotation of one source tile, never a stock enumeration. -/
set_option autoImplicit false
namespace Tile.Section4.U4.R5Q6Lo3ForeignBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3 Q6StructuralState
open R5Inventory R5Q6Lo3ForeignFrames

/-- A family with a uniformly blank receiving face has no nonblank receiver. -/
theorem blank_fibre_empty (F : Family String) (s : State)
    (hblank : ∀ t ∈ F.stock, t zm = none) :
    F.fibre zm (some (query s)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  rw [hblank t hs] at hf
  contradiction

/-- Rotation in the horizontal plane preserves the gate's blank lower face. -/
theorem bgate_blank (j : Fin 4) : FrozenBgateFrames.frameKey j zm = none := by
  fin_cases j <;> decide +kernel

/-- Replacing a horizontal side input does not change the blank lower face. -/
theorem bgateSide_blank (side j : Fin 4) :
    FrozenBgateSideFrames.key side j zm = none := by
  fin_cases side <;> fin_cases j <;> decide +kernel

/-- All origin gates retain the same blank lower face. -/
theorem originGate_blank (j : Fin 4) : FamilyOriginE.gateTile j zm = none := by
  fin_cases j <;> decide +kernel

/-- The origin seal has only a horizontal input and an upward output. -/
theorem originSeal_blank (j : Fin 4) : FamilyOriginE.rotate j FamilyOriginE.seal0 zm = none := by
  fin_cases j <;> decide +kernel

end Tile.Section4.U4.R5Q6Lo3ForeignBoundary
