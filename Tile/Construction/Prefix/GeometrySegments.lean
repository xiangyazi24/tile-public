/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.ProbeGeometry
public import Tile.Construction.Prefix.PathGeometry

@[expose] public section


/-!
# PROBE6 station geometry as source segments

Each of the eight station geometries `pgeom g` is the interpolation of a short
list of source waypoints (`probeCorners`), parameterised by parity, read bit and
written bit. A source segment stays in the box spanned by its two waypoints, so
every coordinate bound on the station follows from the same bound on the
waypoints; no interpolated cell is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.PathGeometry
open Tile.Construction.Prefix.Guide (axisSegment)

abbrev ProbePoint := ℤ × ℤ × ℤ

/-- Reader corners, native store/return corners, then the common guide corners.
The first waypoint is the incoming parent and is excluded from the station. -/
def probeCorners (p b w : Bool) : List ProbePoint :=
  let branchY := if b then 2 else 0
  let ys := Tile.Construction.Prefix.ProbeStore.sourceStartY b
  let x := Tile.Construction.Prefix.ProbeStore.storeX p
  let y := Tile.Construction.Prefix.ProbeStore.sourceStoreY w + 1
  [(-1,1,0), (-1,1,1), (1,1,1), (1,1,0), (2,1,0),
    (2,branchY,0), (1,branchY,0), (1,ys,0), (x,ys,0), (x,ys,2), (x,y,2)] ++
  (if p then
    [(x,y,1), (2,y,1), (2,y,0), (4,y,0), (4,y,3),
      (4,20,3), (5,20,3), (5,1,3), (5,1,0)]
   else
    [(2,y,2), (2,y,0), (3,y,0)] ++
      (if w then [(3,19,0)] else []) ++ [(3,19,3), (3,1,3), (3,1,0)]) ++
  [(12,1,0), (12,6,0), (12,6,7), (31,6,7), (31,9,7), (31,9,6),
    (31,7,6), (26,7,6), (26,7,0), (26,1,0), (31,1,0)]

/-- Successive pairs of source waypoints. -/
def probeSegments (p b w : Bool) : List (ProbePoint × ProbePoint) :=
  (probeCorners p b w).zip (probeCorners p b w).tail

def probePosition (q : ProbePoint) : Position 3 := pos q.1 q.2.1 q.2.2

theorem probePosition_injective : Function.Injective probePosition := by
  intro ⟨x,y,z⟩ ⟨x',y',z'⟩ heq
  have hx : x = x' := congrFun heq (0 : Fin 3)
  have hy : y = y' := congrFun heq (1 : Fin 3)
  have hz : z = z' := congrFun heq (2 : Fin 3)
  exact Prod.ext hx (Prod.ext hy hz)

/-- Exact data bridge: source segments interpolate to the unchanged eight lists. -/
theorem pgeom_shape_segments (p b w : Bool) :
    pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) =
      ((probeSegments p b w).flatMap fun ab => axisSegment ab.1 ab.2).map
        probePosition := by
  unfold probeSegments
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;> cases b <;> cases w <;> rfl

/-! ## The station slab -/

/-- The station slab: `x` from the LU column `-1` to the fork column `31`,
`y` from the south branch row `-1` to the store crest `20`, `z` from the floor
`0` to the guide ceiling `7`. -/
def InProbeSlab (q : ProbePoint) : Prop :=
  -1 ≤ q.1 ∧ q.1 ≤ 31 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 20 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 7

instance (q : ProbePoint) : Decidable (InProbeSlab q) := by
  unfold InProbeSlab
  infer_instance

/-- The source waypoints lie in the slab: at most 31 waypoints per flag triple. -/
theorem probeCorners_slab (p b w : Bool) :
    ∀ q ∈ probeCorners p b w, InProbeSlab q := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The slab is a box, so it contains every source segment between two of its
points. -/
theorem InProbeSlab.of_axisSegment {a b q : ProbePoint}
    (ha : InProbeSlab a) (hb : InProbeSlab b) (hq : q ∈ axisSegment a b) :
    InProbeSlab q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

/-- Every geometry index other than the eight station shapes is empty. -/
theorem pgeom_mem_shape {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    ∃ p b w, q ∈ pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) := by
  match g, hq with
  | 0, hq => exact ⟨false, false, false, hq⟩
  | 1, hq => exact ⟨false, true, true, hq⟩
  | 2, hq => exact ⟨false, false, true, hq⟩
  | 3, hq => exact ⟨false, true, false, hq⟩
  | 4, hq => exact ⟨true, false, false, hq⟩
  | 5, hq => exact ⟨true, true, true, hq⟩
  | 6, hq => exact ⟨true, false, true, hq⟩
  | 7, hq => exact ⟨true, true, false, hq⟩
  | _ + 8, hq => simp [pgeom] at hq

/-- Every cell of every station geometry lies in the slab. -/
theorem pgeom_slab {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  have hpair := List.of_mem_zip hac
  have hslab : InProbeSlab r :=
    InProbeSlab.of_axisSegment (probeCorners_slab p b w a hpair.1)
      (probeCorners_slab p b w c (List.mem_of_mem_tail hpair.2)) hr
  exact hslab

end Tile.Construction.Prefix.Q6serGen

#print axioms Tile.Construction.Prefix.Q6serGen.pgeom_shape_segments
#print axioms Tile.Construction.Prefix.Q6serGen.pgeom_slab
