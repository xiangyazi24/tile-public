/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.Basic

@[expose] public section


/-!
# Fixed-prefix String separation (Lean 4.33)

In Lean 4.33, `simp` over long String spellings times out at `whnf`, typically while generating
the equation lemmas of a large `match` spelling function, or while unfolding `String.toList` of
literals.  These lemmas let a proof compare only a fixed literal prefix: the closed side
conditions (`k ≤ length`, `take k ≠ take k`) are discharged by `decide +kernel`, which evaluates
literals cheaply in the kernel.  Same idea as the accepted 4.33 port of
`Tile.Construction.Passes.Fan.Spelling` (bbc83860e).
-/

set_option autoImplicit false

namespace Tile.Construction.Native.ProbeTailStringPrefix

theorem take_append_of_le (a x : String) (k : ℕ) (ha : k ≤ a.toList.length) :
    (a ++ x).toList.take k = a.toList.take k := by
  rw [String.toList_append, List.take_append_of_le_length ha]

/-- Two strings whose first `k` characters differ stay different after any suffixes. -/
theorem append_ne_of_take (a b x y : String) (k : ℕ)
    (ha : k ≤ a.toList.length) (hb : k ≤ b.toList.length)
    (hne : a.toList.take k ≠ b.toList.take k) : a ++ x ≠ b ++ y := by
  intro h
  have ht := congrArg (fun s : String => s.toList.take k) h
  rw [take_append_of_le a x k ha, take_append_of_le b y k hb] at ht
  exact hne ht

/-- Variant with a closed right-hand side. -/
theorem append_ne_of_take_closed (a b x : String) (k : ℕ)
    (ha : k ≤ a.toList.length) (hb : k ≤ b.toList.length)
    (hne : a.toList.take k ≠ b.toList.take k) : a ++ x ≠ b := by
  intro h
  have := append_ne_of_take a b x "" k ha hb hne
  rw [String.append_empty] at this
  exact this h

end Tile.Construction.Native.ProbeTailStringPrefix

#print axioms Tile.Construction.Native.ProbeTailStringPrefix.append_ne_of_take
