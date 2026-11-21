/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.Shear
public import Tile.Construction.Passes.Delay.PrefixAdjacency

@[expose] public section

/-!
# Source polylines: segment boxes and the shear

The source polylines (`Tile.Construction.Passes.Fan.StructuralGuide.polyline`, used by the DELAY/LIFT/FAN route and guide
geometry) are the polylines of `Tile.Geometry.Segments`, so they are covered by the segment
boxes of their corners (`covers_polyline`).  Through aligned corners they are unit walks
(`Tile.Construction.Passes.Delay.PrefixAdjacency.polyline_chain`), so every crossing of the shear cut is a unit
`y`-step (`step_chain`, `step_chain_append`) and `Tile.Geometry.Shear.covers_shear` applies to
them.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)
open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned polyline_chain polyline_last)

instance : DecidableRel Aligned := fun a b => by
  unfold Aligned
  infer_instance

/-- Consecutive corners aligned, as a test on the corners. -/
def alignedB : List Pt → Bool
  | a :: b :: rest => decide (Aligned a b) && alignedB (b :: rest)
  | _ => true

theorem isChain_of_alignedB : ∀ xs : List Pt, alignedB xs = true → List.IsChain Aligned xs
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_alignedB (b :: rest) h.2)

theorem axisSegment_eq_seg (a b : Pt) :
    axisSegment a b = Tile.Geometry.Segments.axisSegment a b := rfl

/-- **The source polyline is the polyline of `Tile.Geometry.Segments`.** -/
theorem polyline_eq_seg : ∀ xs : List Pt, polyline xs = Tile.Geometry.Segments.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 =
      Tile.Geometry.Segments.polyline (a :: b :: rest)
    rw [polyline_eq_seg (b :: rest)]
    rfl

/-- A source polyline lies in the segment boxes of its corners. -/
theorem covers_polyline (xs : List Pt) :
    Tile.Geometry.Segments.Covers (polyline xs) (Tile.Geometry.Segments.pieceBoxes xs) := by
  rw [polyline_eq_seg]
  exact Tile.Geometry.Segments.covers_polyline xs

/-- Through aligned corners, the crossings of the shear cut are unit `y`-steps. -/
theorem step_chain {xs : List Pt} (h : List.IsChain Aligned xs) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs) :=
  (polyline_chain xs h).imp fun _ _ hab => Tile.Geometry.Shear.step_of_unit hab

/-- The same with one more cell `d` after the last corner `c`. -/
theorem step_chain_append {xs : List Pt} {c d : Pt} (h : List.IsChain Aligned xs)
    (hl : xs.getLast? = some c) (hd : Tile.Geometry.Shear.Step c d) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs ++ [d]) := by
  rw [List.isChain_append]
  refine ⟨step_chain h, .singleton d, ?_⟩
  intro x hx y hy
  rw [polyline_last xs h, hl] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
  subst hx
  subst hy
  exact hd

end Tile.Construction.Passes.Lift.PolylineShear
