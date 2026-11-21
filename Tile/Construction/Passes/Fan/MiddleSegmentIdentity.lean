/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadConsumer
public import Tile.Construction.Passes.Fan.MiddleWestFullRoute
public import Tile.Construction.Passes.Fan.LowerWestRoute

@[expose] public section


/-! Connect the structural middle route certificate with the source
`segmentPiece` constructor at the one-pitch template column. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSegmentIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.MiddlePolyline
open Tile.Construction.Passes.Fan.MiddleSteps
open Tile.Construction.Passes.Fan.MiddleWestFullRoute
open Tile.Construction.Passes.Fan.MiddleWestForkJoint
open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)
open Tile.Construction.Passes.Fan.StructuralTranslate
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.LowerPolyline (lowerPosition)
open Tile.Construction.Passes.Fan.LowerSteps (lowerMoveNat lowerMove)
open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute)

theorem middle_lower_piece_shift (p : Parity) (x : Int) :
    lowerPiece p false x =
      (lowerPiece p false 31).map (translateMove (pos (x-31) 0 0)) := by
  -- The lower-path flag is generalized: at the literal `false` the unifier evaluates the closed
  -- polyline `lowerPoints false 31` (beyond the default recursion depth).
  generalize false = first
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

theorem middle_lower_piece_eq_route (p : Parity) :
    lowerPiece p false 31 =
      (List.range' 0 (lowerPoints false 31).length).map
        (middleLowerMoveNat p) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece]
  · intro i hi hj
    have hlen : i < (lowerPoints false 31).length := by
      simpa [lowerPiece,serialPiece] using hi
    simp [lowerPiece,serialPiece,middleLowerMoveNat,hlen,
      middleLowerMove,roleTile,middlePosition,point]

theorem first_lower_piece_eq_route (p : Parity) :
    lowerPiece p true 31 =
      (List.range' 0 (lowerPoints true 31).length).map (lowerMoveNat p) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece]
  · intro i hi hj
    have hlen : i < (lowerPoints true 31).length := by
      simpa [lowerPiece,serialPiece] using hi
    simp [lowerPiece,serialPiece,lowerMoveNat,hlen,
      lowerMove,roleTile,lowerPosition,point]

theorem middle_west_piece_eq_route (p : Parity) :
    westRoutePiece p 31 =
      (List.range' 0 30).map (westMoveNat p) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    have hlen : i < 30 := by simpa [westRoutePiece] using hi
    simp [westRoutePiece,westMoveNat,hlen,westMove]

theorem middle_west_piece_shift (p : Parity) (x : Int) :
    westRoutePiece p x =
      (westRoutePiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    simp [westRoutePiece,translateMove,Position.translate,pos]
    omega

theorem middle_segment_shift (p : Parity) (j : Nat) :
    segmentPiece p false j =
      (segmentPiece p false 1).map
        (translateMove (pos (routeColumn j - 31) 0 0)) := by
  let x := routeColumn j
  have hx : x = routeColumn j := rfl
  have hbase : routeColumn 1 = 31 := by decide
  simp only [segmentPiece,hbase,List.map_append,List.map_cons,List.map_nil]
  rw [← hx]
  rw [middle_lower_piece_shift p x,middle_west_piece_shift p x]
  congr 1
  simp [translateMove,Position.translate,pos,x]
  omega

theorem middle_segment_one_eq_route (p : Parity) :
    segmentPiece p false 1 = middleWestRoute p := by
  simp only [segmentPiece,routeColumn]
  change lowerPiece p false 31 ++ westRoutePiece p 31 ++
    [(pos (-1) 8 5,middleForkTile p)] = middleWestRoute p
  rw [middle_lower_piece_eq_route,middle_west_piece_eq_route]
  rfl

theorem first_segment_one_eq_tail (p : Parity) :
    segmentPiece p true 1 = lowerMoveNat p 0 :: lowerWestRoute p := by
  have hlen : 0 < (lowerPoints true 31).length := by decide +kernel
  have hlen' : (lowerPoints true 31).length =
      (lowerPoints true 31).length - 1 + 1 := by omega
  have hrange : ((List.range' 0 (lowerPoints true 31).length).map
      (lowerMoveNat p)) =
      lowerMoveNat p 0 ::
        ((List.range' 1 ((lowerPoints true 31).length-1)).map
          (lowerMoveNat p)) := by
    conv_lhs => rw [hlen']
    rw [List.range'_succ,List.map_cons]
  simp only [segmentPiece,routeColumn]
  change lowerPiece p true 31 ++ westRoutePiece p 31 ++
    [(pos (-1) 8 5,middleForkTile p)] = _
  rw [first_lower_piece_eq_route,middle_west_piece_eq_route,hrange]
  simp only [List.cons_append,List.append_assoc,lowerWestRoute]
  rfl

/-- The verbatim statement below proves its `Fin` index bound with `by decide`, which evaluated the
137-point polyline in the elaborator (beyond the default recursion depth). This local instance
decides that bound from a kernel-checked closed fact instead; the statement text is unchanged. -/
local instance middleIndexZeroBound : Decidable (0 < (lowerPoints false 31).length) :=
  isTrue (by decide +kernel)

/- Past this point the middle route is used only through its certificate: sealed, a
`RouteOK … (middleWestRoute p)` type is not unfolded into the 137-point polyline when it is
reduced (by the constructor-name linter on a local hypothesis, or by the unifier). -/
attribute [local irreducible] Tile.Construction.Passes.Fan.MiddleWestFullRoute.middleWestRoute

theorem middle_segment_route_ok (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (j : Nat) :
    RouteOK S (canonicalIndex S.tileSet)
      ((middleOccupied ⟨0,by decide⟩).image
        (Position.translate (pos (routeColumn j - 31) 0 0)))
      (segmentPiece p false j) := by
  rw [middle_segment_shift,middle_segment_one_eq_route]
  exact RouteOK.translate (middleWestRoute p)
    (middleOccupied ⟨0,by decide⟩)
    (middleWestRoute_ok S hstock hpos p)
    (pos (routeColumn j - 31) 0 0)

#print axioms middle_segment_one_eq_route
#print axioms first_segment_one_eq_tail
#print axioms middle_segment_route_ok

end Tile.Construction.Passes.Fan.MiddleSegmentIdentity
