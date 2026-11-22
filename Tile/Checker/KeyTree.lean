/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module

@[expose] public section

/-!
# Search trees keyed by natural numbers

A literal binary search tree, used for small layout tables (one entry per block of rows, not per
row) whose lookups are checked where they are used, so no ordering invariant is needed here.
`floor_mem` says only that a floor lookup returns an entry of the tree.
-/

set_option autoImplicit false

namespace Tile.Checker

/-- A binary tree with a natural-number key at each node. -/
inductive KTree (α : Type) where
  | leaf
  | node (l : KTree α) (k : Nat) (v : α) (r : KTree α)

namespace KTree

variable {α : Type}

/-- The value at key `x` (search by key order). -/
def find : KTree α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, x => if x < k then l.find x else if x = k then some v else r.find x

/-- The entry with the largest key `≤ x` (search by key order). -/
def floor : KTree α → Nat → Option (Nat × α)
  | .leaf, _ => none
  | .node l k v r, x =>
      if x < k then l.floor x
      else match r.floor x with
        | some e => some e
        | none => some (k, v)

/-- The entries of the tree, in tree order. -/
def toList : KTree α → List (Nat × α)
  | .leaf => []
  | .node l k v r => l.toList ++ (k, v) :: r.toList

/-- `floor` returns an entry of the tree, with key at most the query (no ordering invariant
needed). -/
theorem floor_mem : ∀ {t : KTree α} {x : Nat} {e : Nat × α},
    t.floor x = some e → e ∈ t.toList ∧ e.1 ≤ x
  | .leaf, _, _, h => by simp [floor] at h
  | .node l k v r, x, e, h => by
    by_cases hx : x < k
    · rw [floor, if_pos hx] at h
      obtain ⟨h1, h2⟩ := floor_mem h
      exact ⟨by simp [toList, h1], h2⟩
    · rw [floor, if_neg hx] at h
      cases hr : r.floor x with
      | some e' =>
        simp only [hr, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := floor_mem hr
        exact ⟨by simp [toList, h1], h2⟩
      | none =>
        simp only [hr, Option.some.injEq] at h
        subst h
        exact ⟨by simp [toList], by show k ≤ x; omega⟩

end KTree

end Tile.Checker
