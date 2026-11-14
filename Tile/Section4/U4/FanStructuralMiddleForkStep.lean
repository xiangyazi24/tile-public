/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralMiddleForkHeadFibre
public import Tile.Section4.U4.FanStructuralHeadRanges

@[expose] public section


/-! The occupied lower branch blocks the middle fork's only other output,
leaving the first source head move as the unique new frontier move. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralMiddleForkStep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralReleaseForkBranch
open Tile.Section4.U4.FanStructuralMiddleForkHeadFibre
open Tile.Section4.U4.FanStructuralLowerWestJoint
open Tile.Section4.U4.FanStructuralWestForkJoint
open Tile.Section4.U4.FanStructuralHeadRanges
open Tile.Section4.U4.FanStructuralHeadSegments

def middleOccupied : Finset (Position 3) :=
  {pos 0 8 5,pos (-1) 8 4}

theorem middle_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) middleOccupied
      ⟨middleMove p,zp,headMoveNat p 0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  -- Closed position facts: checked by the kernel per parity, never by the unifier
  -- (a `change` to the literal positions made it evaluate the head polyline).
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    have hhead : (headMoveNat p 0).2 = roleTile p (.head headFirstIndex) := by
      have h0 : 0 < (headPoints (-1)).length := by decide +kernel
      rw [headMoveNat_eq p 0 h0]
      change roleTile p (.head (⟨0,h0⟩ : Fin _)) =
        roleTile p (.head headFirstIndex)
      congr 1
    simpa only [middleMove,Finset.mem_singleton,hhead] using
      mem_middle_head_receivers_iff S hstock hpos p t
  · intro d hd
    by_cases hxp : d = xp
    · subst d
      left
      change nbr (pos (-1) 8 5) xp ∈ middleOccupied
      decide +kernel
    by_cases hzm : d = zm
    · subst d
      left
      change nbr (pos (-1) 8 5) zm ∈ middleOccupied
      decide +kernel
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zp at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide +kernel))
      | exact False.elim (hxp (by decide +kernel))
      | exact False.elim (hzm (by decide +kernel))
      | (cases p <;> decide +kernel)

#print axioms middle_localStep

end Tile.Section4.U4.FanStructuralMiddleForkStep
