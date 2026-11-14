/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedChainWalk

@[expose] public section


/-!
# Walking a family of independent blocks

A scaffold is a spine plus one block per station, and the blocks are walked one
after another.  Each block only needs its own foot to have been discovered
already, and the discovery set only grows, so a block that is checkable from
one set is checkable from any larger one.

`walkOKB_flatMap` turns that observation into a single walk over the
concatenation of the blocks, with no induction at the call site.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
/-- Discovering a list of children can only enlarge the discovery set. -/
theorem subset_seenAfter (seen : Finset (Geometry.Position d))
    (children : List (Geometry.Position d)) : seen ⊆ seenAfter seen children := by
  rw [seenAfter_eq_union_toFinset]
  exact Finset.subset_union_left

omit [DecidableEq Label] in
/-- **Blocks walked one after another.**  Each block is checkable from any
discovery set containing the one it started from. -/
theorem walkOKB_flatMap {α : Type*} {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    (f : α → List (Geometry.Position d)) (g : α → List (ParentStep d)) :
    ∀ (l : List α) (seen : Finset (Geometry.Position d)),
      (∀ a ∈ l, ∀ s : Finset (Geometry.Position d), seen ⊆ s →
        walkOKB law seed s (f a) (g a) = true) →
      walkOKB law seed seen (l.flatMap f) (l.flatMap g) = true := by
  intro l
  induction l with
  | nil => intro seen _; rfl
  | cons a rest ih =>
    intro seen h
    rw [List.flatMap_cons, List.flatMap_cons]
    refine walkOKB_append (h a List.mem_cons_self seen (le_refl _)) ?_
    refine ih (seenAfter seen (f a)) ?_
    intro b hb s hs
    exact h b (List.mem_cons_of_mem _ hb) s
      ((subset_seenAfter seen (f a)).trans hs)

#print axioms subset_seenAfter
#print axioms walkOKB_flatMap

end Tile.Checker.FiniteSeed
