/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralMiddleSegmentIdentity

@[expose] public section


/-! Both source segment constructors shift rigidly with their route column.
This is the geometric normalization needed by the whole-word route. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralSegmentTranslation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralTranslate
open Tile.Section4.U4.FanStructuralMiddleSegmentIdentity

theorem lower_piece_shift (p : Parity) (first : Bool) (x : Int) :
    lowerPiece p first x =
      (lowerPiece p first 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece,lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints first 31).length := by
      simpa [lowerPiece,serialPiece,lowerPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := lowerPoints_shiftX first 31 (x-31)
    rw [hx] at hpoints
    have hpoint : point (lowerPoints first x) ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩ =
        shiftX (x-31) (point (lowerPoints first 31) ⟨i,hbase⟩) := by
      simp [point,hpoints]
    simp only [lowerPiece,serialPiece,List.getElem_map,List.getElem_finRange]
    simp only [translateMove,Prod.mk.injEq]
    constructor
    · simp [hpoint,shiftX,Position.translate,pos]
      omega
    · exact lowerTile_eq p first x ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩

theorem segment_piece_shift (p : Parity) (first : Bool) (j : Nat) :
    segmentPiece p first j =
      (segmentPiece p first 1).map
        (translateMove (pos (routeColumn j - 31) 0 0)) := by
  let x := routeColumn j
  have hbase : routeColumn 1 = 31 := by decide
  simp only [segmentPiece,hbase,List.map_append,List.map_cons,List.map_nil]
  rw [lower_piece_shift p first (routeColumn j),
    middle_west_piece_shift p (routeColumn j)]
  congr 1
  simp [translateMove,Position.translate,pos,x]
  omega

theorem segment_piece_normalized (p : Parity) (first : Bool) (j : Nat) :
    (segmentPiece p first j).map
      (translateMove (pos (31 - routeColumn j) 0 0)) =
        segmentPiece p first 1 := by
  rw [segment_piece_shift,List.map_map]
  have hf : (translateMove (pos (31 - routeColumn j) 0 0)) ∘
      (translateMove (pos (routeColumn j - 31) 0 0)) =
      (id : PhysicalMove 3 Label → PhysicalMove 3 Label) := by
    funext m
    cases m with
    | mk q t =>
      apply Prod.ext
      · funext i
        fin_cases i <;> simp [Function.comp_def,translateMove,
          Position.translate_apply,pos] <;> omega
      · rfl
  rw [hf,List.map_id]

#print axioms lower_piece_shift
#print axioms segment_piece_shift
#print axioms segment_piece_normalized
end Tile.Section4.U4.FanStructuralSegmentTranslation
