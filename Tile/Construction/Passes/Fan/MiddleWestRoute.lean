/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.LowerWestJoint
public import Tile.Construction.Passes.Fan.MiddleSteps
public import Tile.Construction.Passes.Fan.Receivers
public import Tile.Construction.Passes.Fan.MiddleWestJoint

@[expose] public section


/-! Static occupancy and singleton steps through the source west corridor. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.MiddlePolyline
open Tile.Construction.Passes.Fan.MiddleSteps
open Tile.Construction.Passes.Fan.MiddleWestJoint
open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)
open Tile.Construction.Passes.Fan.StructuralWestJoint

def westPosition (i : Fin 30) : Position 3 := (westMove false i).1

def westPositionNat (k : Nat) : Position 3 :=
  if h : k < 30 then westPosition ⟨k,h⟩ else pos 0 0 0

def middleAllOccupied : Finset (Position 3) :=
  insert (middlePosition middleLast) (middleOccupied middleLast)

def westOccupied (i : Fin 30) : Finset (Position 3) :=
  middleAllOccupied ∪ (Finset.range i.val).image westPositionNat

theorem middleAll_x_ge (q : Position 3) (hq : q ∈ middleAllOccupied) :
    30 ≤ q 0 := by
  rcases Finset.mem_insert.mp hq with hlast | hrest
  · rw [hlast,middleLast_position]
    decide
  · rcases Finset.mem_insert.mp hrest with hparent | hprior
    · rw [hparent]
      decide
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hprior
      have hjlen : j < (lowerPoints false 31).length := by
        have hjlt : j < middleLast.val := Finset.mem_range.mp hj
        have hl := middleLast.isLt
        omega
      have hpt := middle_point_x_ge
        (point (lowerPoints false 31) ⟨j,hjlen⟩) (List.getElem_mem hjlen)
      rw [← he]
      simpa [middlePositionNat,hjlen,middlePosition,pos] using hpt

theorem westPosition_x_lt (i : Fin 30) : (westPosition i) 0 < 30 := by
  simp [westPosition,westMove,pos]
  omega

theorem westPosition_inj : Function.Injective westPosition := by
  intro i j h
  exact west_position_injective 31 (by simpa [westPosition,westMove] using h)

theorem westPosition_next (i : Fin 30) (hi : i.val+1 < 30) :
    nbr (westPosition i) xm = westPosition ⟨i.val+1,hi⟩ := by
  simpa [westPosition,westMove] using west_position_next 31 i hi

theorem west_next_fresh (i : Fin 30) (hi : i.val+1 < 30) :
    westPosition ⟨i.val+1,hi⟩ ∉ westOccupied i := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := middleAll_x_ge _ hlower
    have hx' := westPosition_x_lt ⟨i.val+1,hi⟩
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hpos : westPosition ⟨j,hjlen⟩ = westPosition ⟨i.val+1,hi⟩ := by
      simpa [westPositionNat,hjlen] using he
    have heq := westPosition_inj hpos
    have hv := congrArg Fin.val heq
    simp only [Fin.val_mk] at hv
    omega

theorem west_prev_occupied (i : Fin 30) :
    nbr (westPosition i) xp ∈ westOccupied i := by
  by_cases hz : i.val = 0
  · have hi0 : i = 0 := Fin.ext hz
    subst i
    have hparent : nbr (westPosition 0) xp = middlePosition middleLast := by
      rw [middleLast_position]
      decide
    rw [hparent]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · let j : Fin 30 := ⟨i.val-1,by omega⟩
    have hjlt : j.val < i.val := by dsimp [j]; omega
    have hprev : nbr (westPosition i) xp = westPosition j := by
      have hjnext : j.val+1 < 30 := by dsimp [j]; omega
      have hstep := westPosition_next j hjnext
      have hidx : (⟨j.val+1,hjnext⟩ : Fin 30) = i := Fin.ext (by dsimp [j]; omega)
      rw [hidx] at hstep
      have hback := nbr_nbr_opposite (westPosition j) xm
      rw [hstep] at hback
      simpa [Direction.opposite,AxisSign.opposite,xm,xp] using hback
    rw [hprev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j.val,Finset.mem_range.mpr hjlt,?_⟩
    simp [westPositionNat,j.isLt]

theorem westOccupied_succ (i : Fin 30) (hi : i.val+1 < 30) :
    westOccupied ⟨i.val+1,hi⟩ = insert (westPosition i) (westOccupied i) := by
  simp only [westOccupied,Fin.val_mk,Finset.range_add_one,Finset.image_insert]
  have he : westPositionNat i.val = westPosition i := by
    simp [westPositionNat,i.isLt]
  rw [he]
  simp [Finset.union_comm,Finset.insert_union]

theorem west_localStep_source (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val+1 < 30) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied i)
      ⟨westMove p i,xm,westMove p ⟨i.val+1,hi⟩⟩ := by
  have hnext := west_next_fresh i hi
  have hprev := west_prev_occupied i
  have h := west_localStep S hstock hpos p i hi
    (westPosition i) (westOccupied i)
    (by simpa [westPosition_next i hi] using hnext) hprev
  rw [westPosition_next i hi] at h
  simpa [westPosition,westMove] using h

#print axioms west_localStep_source

end Tile.Construction.Passes.Fan.MiddleWestRoute
