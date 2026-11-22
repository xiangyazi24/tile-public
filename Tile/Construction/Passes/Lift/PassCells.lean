/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.OutgoingSource

@[expose] public section


/-!
# Literal cells of the LIFT₁ and COPY passes

Membership facts, by source structure only (no stock or census), for the cells of a whole
sheared LIFT₁ / COPY pass that carry the next pass's strip:

* `shifted_mem_shearMoves`: the +7 shear keeps the shifted cell of every source move;
* `lower_marker_mem`, `head_stop_mem`: the lower-path marker `(x, y+18|19, 1|0)` and the head
  stop `(x, y+25, 4)` are points of the source polylines;
* `route_marker_mem`, `route_stop_mem`: in `routePieceN p k n` segment `c` carries the marker
  at `x = 32c+31`, final exactly when `c+1 = n`, and the head carries `(-1,25,4)`;
* `store_cell_mem`: every LIFT₁ station places its north-shifted store cell
  `(2, sourceStoreY w + 1, 0)` for its written bit `w`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PassCells

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)

/-! ### The +7 shear keeps every shifted source cell -/

theorem shearGo_mem :
    ∀ (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
        (oldPrev shiftedPrev : Tile.Construction.Passes.Lift.Lft1Shear.Move),
      shiftedPrev.1 ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs).map
          Prod.fst ∧
      ∀ m ∈ xs, (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
        (Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs).map Prod.fst := by
  intro xs
  induction xs with
  | nil => intro oldPrev shiftedPrev; simp [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
  | cons cur rest ih =>
    intro oldPrev shiftedPrev
    unfold Tile.Construction.Passes.Lift.Lft1Shear.shearGo
    split_ifs
    · obtain ⟨h1, h2⟩ := ih cur (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
        (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
        (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev true) true)
      refine ⟨by simp [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge], ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have h : (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
          (Tile.Construction.Passes.Lift.Lft1Shear.shearGo m
            (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
                (Tile.Construction.Passes.Lift.Lft1Shear.shifted m)
              (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev true) true) rest).map
                  Prod.fst := by
          simpa only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge] using h1
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
      · have h := h2 m hm
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
    · obtain ⟨h1, h2⟩ := ih cur (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
        (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
        (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev false) false)
      refine ⟨by simp [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge], ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have h : (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
          (Tile.Construction.Passes.Lift.Lft1Shear.shearGo m
            (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
                (Tile.Construction.Passes.Lift.Lft1Shear.shifted m)
              (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev false) false) rest).map
                  Prod.fst := by
          simpa only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge] using h1
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
      · have h := h2 m hm
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
    · obtain ⟨h1, h2⟩ := ih cur (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
      refine ⟨by simp, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [List.map_cons, List.mem_cons]
        exact Or.inr h1
      · simp only [List.map_cons, List.mem_cons]
        exact Or.inr (h2 m hm)

theorem shifted_mem_shearMoves (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (m : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hm : m ∈ xs) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
        (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs).map Prod.fst := by
  cases xs with
  | nil => cases hm
  | cons first rest =>
    obtain ⟨h1, h2⟩ := shearGo_mem rest first (Tile.Construction.Passes.Lift.Lft1Shear.shifted
                                                first)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h1
    · exact h2 m hm

/-- A cell at height at least 13 moves up by 7 in `z`. -/
theorem shifted_high (m : Tile.Construction.Passes.Lift.Lft1Shear.Move) (h : 13 ≤ m.1 1) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 = pos (m.1 0) (m.1 1) (m.1 2 + 7) := by
  simp [Tile.Construction.Passes.Lift.Lft1Shear.shifted, h]

/-! ### Polyline points -/

private theorem mem_of_drop_one {α : Type} {q : α} (xs : List α)
    (member : q ∈ xs.drop 1) : q ∈ xs := by
  cases xs with
  | nil => exact member
  | cons a xs => exact List.mem_cons_of_mem a member

private theorem polyline_drop_prefix (before : List Pt) (a : Pt) (rest : List Pt)
    (q : Pt) (member : q ∈ (polyline (a :: rest)).drop 1) :
    q ∈ (polyline (before ++ a :: rest)).drop 1 := by
  induction before with
  | nil => exact member
  | cons p before ih =>
    cases before with
    | nil =>
      change q ∈ axisSegment p a ++ (polyline (a :: rest)).drop 1
      exact List.mem_append_right _ ih
    | cons b bs =>
      change q ∈ axisSegment p b ++
        (polyline (b :: (bs ++ a :: rest))).drop 1
      exact List.mem_append_right _ ih

/-- A point of the axis segment of two consecutive corners is a polyline point. -/
theorem polyline_segment_member (before : List Pt) (a b : Pt)
    (after : List Pt) (q : Pt) (member : q ∈ axisSegment a b) :
    q ∈ polyline (before ++ a :: b :: after) := by
  have localMember : q ∈ (polyline (a :: b :: after)).drop 1 := by
    change q ∈ axisSegment a b ++ (polyline (b :: after)).drop 1
    exact List.mem_append_left _ member
  exact mem_of_drop_one _ (polyline_drop_prefix before a (b :: after) q localMember)

theorem x_endpoint_one (x y z : Int) : (x, y, z) ∈ axisSegment (x - 1, y, z) (x, y, z) := by
  have difference : x - (x - 1) = 1 := by omega
  simp [axisSegment, difference]

theorem x_endpoint_two (x y z : Int) : (x, y, z) ∈ axisSegment (x - 2, y, z) (x, y, z) := by
  have difference : x - (x - 2) = 2 := by omega
  simp [axisSegment, difference]
  exact ⟨1, le_refl _, by omega⟩

/-- The lower-path marker: `(x, y+18, 1)` on the first segment, `(x, y+19, 0)` otherwise. -/
theorem lower_marker_mem (x y : Int) (first : Bool) :
    (x, y + (if first then 18 else 19), (if first then (1 : Int) else 0)) ∈
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x y first := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerCorners
  dsimp only
  have h := polyline_segment_member
    [(x,y+8,4), (x,y+9,4), (x-1,y+9,4), (x-1,y+9,9),
      (x-1,y + (if first then 18 else 19),9)]
    (x-1, y + (if first then 18 else 19), (if first then (1 : Int) else 0))
    (x, y + (if first then 18 else 19), (if first then (1 : Int) else 0))
    (if first then
      [(x+1,y + (if first then 18 else 19),(if first then (1 : Int) else 0)),
        (x+1,y + (if first then 18 else 19),-1),
        (x-1,y + (if first then 18 else 19),-1), (x-1,y+8,-1), (x-1,y+8,5)]
    else
      [(x,y + (if first then 18 else 19),-1), (x-1,y + (if first then 18 else 19),-1),
        (x-1,y+8,-1), (x-1,y+8,5)])
    _ (x_endpoint_one _ _ _)
  simpa using h

/-- The head stop `(x, y+25, 4)`. -/
theorem head_stop_mem (x y : Int) :
    (x, y + 25, (4 : Int)) ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints x
        y := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.headCorners
  have h := polyline_segment_member
    [(x,y+8,6), (x-2,y+8,6), (x-2,y+8,11), (x-2,y+24,11), (x-2,y+24,4)]
    (x-2, y+25, 4) (x, y+25, 4)
    [(x+2,y+25,4), (x+2,y+25,-1), (x,y+25,-1), (x,y+18,-1), (x,y+18,0)]
    _ (x_endpoint_two _ _ _)
  simpa using h

/-! ### LIFT₁ route cells -/

theorem serial_mem (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (q : Pt) (hq : q ∈ xs) :
    pos q.1 q.2.1 q.2.2 ∈
      (Tile.Construction.Passes.Lift.Lft1Route.serialPiece xs producer incoming edge finalPort).map
          Prod.fst := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
  unfold Tile.Construction.Passes.Lift.Lft1Route.serialPiece
  simp only [List.map_map, Function.comp_def]
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- Segment `c` of the LIFT₁ route carries the lower marker at `x = 32c+31`. -/
theorem route_marker_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n c : Nat) (hc : c < n) :
    pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
        (if decide (c + 1 = n) then 1 else 0) ∈
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n).map Prod.fst := by
  have hx : (32 * ((c + 1 : Nat) : Int) - 1) = 32 * (c : Int) + 31 := by push_cast; ring
  have h := lower_marker_mem (32 * (c : Int) + 31) 0 (decide (c + 1 = n))
  rw [zero_add] at h
  have hseg : pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
      (if decide (c + 1 = n) then 1 else 0) ∈
      (Tile.Construction.Passes.Lift.Lft1Route.segmentPiece p k (decide (c + 1 = n)) (c + 1)).map
          Prod.fst := by
    unfold Tile.Construction.Passes.Lift.Lft1Route.segmentPiece
        Tile.Construction.Passes.Lift.Lft1Route.lowerPiece
    simp only [List.map_append]
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [hx]
    exact serial_mem _ _ _ _ _ _ h
  unfold Tile.Construction.Passes.Lift.Lft1Route.routePieceN
  simp only [List.map_append]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [List.map_flatMap]
  exact List.mem_flatMap.mpr ⟨c, by simpa using hc, hseg⟩

/-- The LIFT₁ route head carries the stop `(-1,25,4)`. -/
theorem route_stop_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : Nat) :
    pos (-1) 25 4 ∈ (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n).map Prod.fst := by
  have h := head_stop_mem (-1) 0
  rw [zero_add] at h
  unfold Tile.Construction.Passes.Lift.Lft1Route.routePieceN
      Tile.Construction.Passes.Lift.Lft1Route.headPiece
  simp only [List.map_append]
  exact List.mem_append_right _ (serial_mem _ _ _ _ _ _ h)

/-! ### LIFT₁ station cells -/

/-- Every LIFT₁ station places its north-shifted store cell. -/
theorem store_cell_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) :
    pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
        (Tile.Construction.Passes.Lift.Lft1Control.written s b) + 1) 0 ∈
      (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b).map Prod.fst := by
  have raw : pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
      (Tile.Construction.Passes.Lift.Lft1Control.written s b)) 0 ∈
      (Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b).map Prod.fst := by
    cases p <;> simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece,
        Tile.Construction.Passes.Lift.Lft1Store.evenTerminal,
      Tile.Construction.Passes.Lift.Lft1Store.oddTerminal]
  obtain ⟨⟨q, t⟩, hm, hq⟩ := List.mem_map.mp raw
  have native : Tile.Construction.Passes.Lift.Lft1Station.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Lift.Lft1Control.written s b)) q ∈
      (Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b).map Prod.fst := by
    unfold Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨(q, t), hm, ?_⟩
    dsimp only
    split_ifs <;> simp
  have e : Tile.Construction.Passes.Lift.Lft1Station.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Lift.Lft1Control.written s b)) q =
      pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Lift.Lft1Control.written s b) + 1) 0 := by
    dsimp only at hq
    subst hq
    funext d
    fin_cases d <;> simp [Tile.Construction.Passes.Lift.Lft1Station.northShift, pos]
  rw [e] at native
  unfold Tile.Construction.Passes.Lift.Lft1Station.stationPiece
      Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left; left; right
  exact native

#print axioms shifted_mem_shearMoves
#print axioms shifted_high
#print axioms lower_marker_mem
#print axioms head_stop_mem
#print axioms route_marker_mem
#print axioms route_stop_mem
#print axioms store_cell_mem

end Tile.Construction.Passes.Lift.PassCells
