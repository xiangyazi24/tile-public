/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SpellingFields
public import Tile.Construction.Prefix.Lo3PrefixDecrementAbsorption
public import Tile.Construction.Prefix.Lo3ForeignFrames

@[expose] public section


/-! Boundary gates have a blank downward face. The finite checks below concern
only physical direction rotation of one source tile, never a stock enumeration. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.Lo3ForeignBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State
open Tile.Construction.Labels.Inventory Tile.Construction.Prefix.Lo3ForeignFrames

/-- Rotation in the horizontal plane preserves the gate's blank lower face. -/
theorem bgate_blank (j : Fin 4) : Tile.Construction.Frames.FrozenBgate.frameKey j zm = none := by
  fin_cases j <;> decide +kernel

/-- Replacing a horizontal side input does not change the blank lower face. -/
theorem bgateSide_blank (side j : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.key side j zm = none := by
  fin_cases side <;> fin_cases j <;> decide +kernel

/-- All origin gates retain the same blank lower face. -/
theorem originGate_blank (j : Fin 4) : Tile.Construction.Family.OriginE.gateTile j zm = none := by
  fin_cases j <;> decide +kernel

/-- The origin seal has only a horizontal input and an upward output. -/
theorem originSeal_blank (j : Fin 4) : Tile.Construction.Family.OriginE.rotate j
    Tile.Construction.Family.OriginE.seal0 zm = none := by
  fin_cases j <;> decide +kernel

end Tile.Construction.Prefix.Lo3ForeignBoundary
