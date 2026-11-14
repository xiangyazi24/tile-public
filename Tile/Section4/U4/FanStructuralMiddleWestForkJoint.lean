/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralLowerWestJoint
public import Tile.Section4.U4.FanStructuralMiddleSteps
public import Tile.Section4.U4.FanStructuralMiddleWestRoute

@[expose] public section


/-! The final west tile exposes the middle fork as its sole forward move. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralMiddleWestForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralLowerWestJoint (westMove)
open Tile.Section4.U4.FanStructuralWestJoint
open Tile.Section4.U4.FanStructuralMiddleWestRoute

def middleMove (p : Parity) : PhysicalMove 3 Label :=
  (pos (-1) 8 5,middleForkTile p)

theorem westLast_next (p : Parity) :
    nbr (westPosition 29) xm = (middleMove p).1 := by
  change nbr (pos 0 8 5) xm = pos (-1) 8 5
  decide

theorem westLast_next_fresh (p : Parity) :
    (middleMove p).1 ∉ westOccupied 29 := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := middleAll_x_ge _ hlower
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    rw [hmid] at hx
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < 29 := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hx : 0 ≤ (westPosition ⟨j,hjlen⟩) 0 := by
      simp [westPosition,westMove,pos]
      omega
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    have hx' := congrFun he 0
    simp [westPositionNat,hjlen] at hx'
    omega

theorem westLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (westPosition 29) d ∈ westOccupied 29 ∨
      westTile p 29 d = none := by
  by_cases hp : d = xp
  · left
    subst d
    exact west_prev_occupied 29
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hp rfl)
      | (cases p <;> decide)

theorem westLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied 29)
      ⟨westMove p 29,xm,middleMove p⟩ := by
  refine ⟨westLast_next p,westLast_next_fresh p,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_arrive_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases westLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

#print axioms westLast_localStep

end Tile.Section4.U4.FanStructuralMiddleWestForkJoint
