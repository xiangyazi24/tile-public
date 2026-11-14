/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.External.Schoenflies.SimpleArc

/-!
# Polygonal arcs in a connected tube

The simple-arc extraction is already supplied by the vendored Schoenflies
development. The only additional observation needed for Hopf's construction is
that an open metric thickening of a connected set is connected. This follows
by writing the tube as the image of the product with an open ball under addition.

This module uses Schoenflies' Euclidean plane, the carrier of its polygonal and
Jordan APIs. The product-plane conversion is the existing `JordanBridge`.
-/

namespace Tile.Geometry.RealPlane.Hopf

open Metric Set

/-- A positive open tube around a connected set is connected. -/
theorem isConnected_thickening {M : Set Schoenflies.Plane} (hM : IsConnected M)
    {r : ℝ} (hr : 0 < r) : IsConnected (thickening r M) := by
  have hb : IsConnected (ball (0 : Schoenflies.Plane) r) :=
    (convex_ball 0 r).isConnected ⟨0, mem_ball_self hr⟩
  let addPair : Schoenflies.Plane × Schoenflies.Plane → Schoenflies.Plane :=
    fun p => p.1 + p.2
  have hconn : IsConnected (addPair '' (M ×ˢ ball 0 r)) :=
    (hM.prod hb).image addPair (by fun_prop)
  have heq : addPair '' (M ×ˢ ball 0 r) = thickening r M := by
    ext z
    constructor
    · rintro ⟨⟨m, d⟩, ⟨hm, hd⟩, rfl⟩
      apply mem_thickening_iff.mpr
      refine ⟨m, hm, ?_⟩
      simpa [addPair, dist_eq_norm] using hd
    · intro hz
      rcases mem_thickening_iff.mp hz with ⟨m, hm, hdist⟩
      refine ⟨(m, z - m), ⟨hm, ?_⟩, ?_⟩
      · simpa [dist_eq_norm] using hdist
      · dsimp [addPair]
        abel
  rwa [heq] at hconn

/-- Distinct points in a connected tube admit a simple polygonal arc in that
same tube. No path-connectedness assumption is imposed on the original set. -/
theorem exists_simple_poly_in_thickening {M : Set Schoenflies.Plane}
    (hM : IsConnected M) {r : ℝ} (hr : 0 < r) {x y : Schoenflies.Plane}
    (hx : x ∈ thickening r M) (hy : y ∈ thickening r M) (hxy : x ≠ y) :
    ∃ vs : List Schoenflies.Plane, ∃ h : vs ≠ [],
      vs.head h = x ∧ vs.getLast h = y ∧
        Schoenflies.poly vs ⊆ thickening r M ∧
          Schoenflies.IsArcBetween (Schoenflies.poly vs) x y :=
  Schoenflies.exists_simple_poly_of_isPreconnected isOpen_thickening
    (isConnected_thickening hM hr).2 hx hy hxy

end Tile.Geometry.RealPlane.Hopf
