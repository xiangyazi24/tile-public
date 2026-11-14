/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Assembly.GridConfiguration
public import Tile.Geometry.Reachability

@[expose] public section


/-!
# Raw configurations versus assemblies

Meunier et al., Section 2.2 (paper p. 9), define an assembly as a nonempty
configuration whose occupied support is connected in the full grid graph.
Positive glue connectivity and temperature stability are deliberately absent
from this predicate; they are separate notions in the source model.
-/

namespace Tile
namespace ATAM

/-- A raw grid configuration is a source assembly exactly when its occupied
support is nonempty and grid-connected. -/
def IsAssembly {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) : Prop :=
  c.support.Nonempty ∧
    Geometry.ConnectedWithin Geometry.Adjacent c.support

theorem IsAssembly.nonempty {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (h : IsAssembly c) :
    c.support.Nonempty := h.1

theorem IsAssembly.connected {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (h : IsAssembly c) :
    Geometry.ConnectedWithin Geometry.Adjacent c.support := h.2

/-- Adding a cell adjacent to old occupied support preserves grid
connectedness. -/
theorem IsAssembly.place_of_occupied_neighbor {d : ℕ} {α : Type*}
    {c : Configuration (Geometry.Position d) α} (hc : IsAssembly c)
    (p : Geometry.Position d) (tile : α) (e : Geometry.Direction d)
    (hneighbor : Geometry.Position.translate e.step p ∈ c.support) :
    IsAssembly (c.place p tile) := by
  let q := Geometry.Position.translate e.step p
  have hpNew : p ∈ (c.place p tile).support := by
    rw [Configuration.support_place]
    exact Set.mem_insert p c.support
  have hqNew : q ∈ (c.place p tile).support := by
    rw [Configuration.support_place]
    exact Set.mem_insert_of_mem p hneighbor
  have hadjPQ : Geometry.Adjacent p q := Geometry.Adjacent.of_step p e
  have hadjQP : Geometry.Adjacent q p := hadjPQ.symm
  have hedgePQ : Geometry.RestrictedEdge Geometry.Adjacent
      (c.place p tile).support p q := ⟨hpNew, hqNew, hadjPQ⟩
  have hedgeQP : Geometry.RestrictedEdge Geometry.Adjacent
      (c.place p tile).support q p := ⟨hqNew, hpNew, hadjQP⟩
  have liftOld {x y : Geometry.Position d}
      (hpath : Relation.ReflTransGen
        (Geometry.RestrictedEdge Geometry.Adjacent c.support) x y) :
      Relation.ReflTransGen
        (Geometry.RestrictedEdge Geometry.Adjacent (c.place p tile).support)
        x y := by
    have hmono : Geometry.RestrictedEdge Geometry.Adjacent c.support ≤
        Geometry.RestrictedEdge Geometry.Adjacent (c.place p tile).support := by
      intro a b hab
      refine ⟨?_, ?_, hab.2.2⟩
      · rw [Configuration.support_place]
        exact Set.mem_insert_of_mem p hab.1
      · rw [Configuration.support_place]
        exact Set.mem_insert_of_mem p hab.2.1
    exact Relation.ReflTransGen.mono hmono x y hpath
  constructor
  · exact ⟨p, hpNew⟩
  · intro x hx y hy
    rw [Configuration.support_place] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single hedgePQ).trans
          (liftOld (hc.connected hneighbor hy))
    · rcases hy with rfl | hy
      · exact (liftOld (hc.connected hx hneighbor)).trans
          (Relation.ReflTransGen.single hedgeQP)
      · exact liftOld (hc.connected hx hy)

end ATAM
end Tile
