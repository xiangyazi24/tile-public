/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

@[expose] public section


/-!
# Constancy along graph walks

These lemmas are independent of lattice dimension and tile semantics.  They
live here so the planar and three-dimensional replay arguments use one graph
fact rather than maintaining private copies.
-/

namespace Tile
namespace Geometry

/-- A value that is constant across every supported edge of a walk equals its
value at the endpoint everywhere on that walk. -/
theorem value_eq_end_of_walk
    {V : Type*} {G : SimpleGraph V} {first last : V}
    (value : V → Bool) (walk : G.Walk first last)
    (hcompatible : ∀ ⦃x y⦄, x ∈ walk.support → y ∈ walk.support →
      G.Adj x y → value x = value y) :
    ∀ p ∈ walk.support, value p = value last := by
  induction walk with
  | nil =>
      intro p hp
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
      subst p
      rfl
  | @cons first second last hedge rest ih =>
      have hrestCompatible : ∀ ⦃x y⦄,
          x ∈ rest.support → y ∈ rest.support →
            G.Adj x y → value x = value y := by
        intro x y hx hy hxy
        exact hcompatible (by simp [hx]) (by simp [hy]) hxy
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hcompatible (by simp) (by simp) hedge).trans
          (ih hrestCompatible second rest.start_mem_support)
      · exact ih hrestCompatible p hp

/-- Tail form of `value_eq_end_of_walk`.  It excludes the start vertex, which
is useful when compatibility is known only for the old portion of a route. -/
theorem value_eq_end_on_walk_tail
    {V : Type*} {G : SimpleGraph V} {first last : V}
    (value : V → Bool) (walk : G.Walk first last)
    (hcompatible : ∀ ⦃x y⦄,
      x ∈ walk.support.tail → y ∈ walk.support.tail →
        G.Adj x y → value x = value y) :
    ∀ p ∈ walk.support.tail, value p = value last := by
  cases walk with
  | nil => simp
  | @cons first second last hedge rest =>
      intro p hp
      exact value_eq_end_of_walk value rest
        (by
          intro x y hx hy hxy
          exact hcompatible hx hy hxy)
        p hp

end Geometry
end Tile
