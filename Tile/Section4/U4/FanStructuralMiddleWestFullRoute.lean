/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralMiddleWestForkJoint

@[expose] public section


/-! Checked route from the second lower cell to the middle-fork sentinel. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralMiddleWestFullRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralMiddlePolyline
open Tile.Section4.U4.FanStructuralMiddleSteps
open Tile.Section4.U4.FanStructuralMiddleWestJoint
open Tile.Section4.U4.FanStructuralLowerWestJoint (westMove)
open Tile.Section4.U4.FanStructuralMiddleWestRoute
open Tile.Section4.U4.FanStructuralMiddleWestForkJoint

def westMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < 30 then westMove p ⟨k,h⟩ else westMove p 0

theorem westMoveNat_eq (p : Parity) (k : Nat) (hk : k < 30) :
    westMoveNat p k = westMove p ⟨k,hk⟩ := by
  simp [westMoveNat,hk]

theorem west_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat) (hk : k < 30)
    (hbound : k+n = 30) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (westOccupied ⟨k,hk⟩)
      ((List.range' k n).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hk29 : k = 29 := by omega
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied 29) ⟨westMoveNat p 29,out,middleMove p⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (westMoveNat p 29).1 (westOccupied 29)) [middleMove p]
      exact ⟨⟨xm,by simpa [westMoveNat_eq p 29 (by omega)] using
        westLast_localStep S hstock hpos p⟩,trivial⟩
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied ⟨k,hk⟩)
        ⟨westMoveNat p k,out,westMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < 30 := by omega
        refine ⟨xm,?_⟩
        simpa only [westMoveNat_eq p k hk,westMoveNat_eq p (k+1) hk1]
          using west_localStep_source S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < 30 := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := westOccupied_succ ⟨k,hk⟩ hk1
        rw [westMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (westPosition ⟨k,hk⟩) (westOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem west_full_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) middleAllOccupied
      ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  have h := west_suffix_route S hstock hpos p 30 0 (by omega) (by omega) (by omega)
  simpa [westOccupied,middleAllOccupied] using h

theorem middle_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (lowerPoints false 31).length)
    (hbound : k+n = (lowerPoints false 31).length) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (middleOccupied ⟨k,hk⟩)
      ((List.range' k n).map (middleLowerMoveNat p) ++
        (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hkLast : k = middleLast.val := by
        have hl := middleLast.isLt
        dsimp [middleLast] at hl ⊢
        omega
      have hindex : (⟨k,hk⟩ : Fin (lowerPoints false 31).length) =
          middleLast := Fin.ext hkLast
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (middleOccupied ⟨middleLast.val,hk⟩)
        ⟨middleLowerMoveNat p middleLast.val,out,westMoveNat p 0⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (middleLowerMoveNat p middleLast.val).1
            (middleOccupied ⟨middleLast.val,hk⟩))
          ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p])
      constructor
      · refine ⟨xm,?_⟩
        simpa [hindex,middleLowerMoveNat_eq p middleLast.val hk,
          westMoveNat_eq p 0 (by omega)] using
          middleLast_localStep S hstock hpos p
      · have hroute := west_full_route S hstock hpos p
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (middlePosition middleLast)
            (middleOccupied middleLast)) _ at hroute
        simpa [hindex,middleLowerMoveNat_eq p middleLast.val hk,middleLowerMove,
          westMoveNat_eq p 0 (by omega)] using hroute
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (middleOccupied ⟨k,hk⟩)
        ⟨middleLowerMoveNat p k,out,middleLowerMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (lowerPoints false 31).length := by omega
        refine ⟨middleDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [middleLowerMoveNat_eq p k hk,middleLowerMoveNat_eq p (k+1) hk1,
          middleNext] using middle_localStep S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < (lowerPoints false 31).length := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := middleOccupied_succ ⟨k,hk⟩ hk1
        rw [middleLowerMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (middlePosition ⟨k,hk⟩) (middleOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

def middleWestRoute (p : Parity) : List (PhysicalMove 3 Label) :=
  (List.range' 0 (lowerPoints false 31).length).map (middleLowerMoveNat p) ++
    (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]

theorem west_full_position (p : Parity) (q : Position 3)
    (hq : q ∈ (((List.range' 0 30).map (westMoveNat p)).map Prod.fst)) :
    0 ≤ q 0 ∧ q 0 < 30 := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hj
  have hlen : i < 30 := by omega
  simp [westMoveNat_eq p i hlen,westMove,pos]
  omega

private theorem west_full_nodup (p : Parity) :
    (((List.range' 0 30).map (westMoveNat p)).map Prod.fst).Nodup := by
  rw [List.map_map]
  apply List.Nodup.map_on _ List.nodup_range'
  intro x hx y hy he
  have hxl : x < 30 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
    omega
  have hyl : y < 30 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hy
    omega
  have hp : westPosition ⟨x,hxl⟩ = westPosition ⟨y,hyl⟩ := by
    simpa [westMoveNat_eq p x hxl,westMoveNat_eq p y hyl,
      westPosition,westMove] using he
  exact congrArg Fin.val (westPosition_inj hp)

/-- The verbatim statement below proves its `Fin` index bound with `by decide`, which evaluated the
137-point polyline in the elaborator (beyond the default recursion depth). This local instance
decides that bound from a kernel-checked closed fact instead; the statement text is unchanged. -/
local instance middleIndexZeroBound : Decidable (0 < (lowerPoints false 31).length) :=
  isTrue (by decide +kernel)

theorem middleWestRoute_ok (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet)
      (middleOccupied ⟨0,by decide⟩) (middleWestRoute p) := by
  -- The polyline length is a closed fact checked once by the kernel; the suffix lemma is
  -- applied at the literal length, so elaboration never evaluates the polyline.
  have hL : (lowerPoints false 31).length = 137 := by decide +kernel
  have h := middle_suffix_route S hstock hpos p 137 0 (by rw [hL]; decide) (by rw [hL]) (by decide)
  have hr : middleWestRoute p = (List.range' 0 137).map (middleLowerMoveNat p) ++
      (List.range' 0 30).map (westMoveNat p) ++ [middleMove p] := by
    simp only [middleWestRoute, hL]
  rw [hr]
  exact h

#print axioms middleWestRoute_ok

end Tile.Section4.U4.FanStructuralMiddleWestFullRoute
