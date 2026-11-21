/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Transfer

@[expose] public section


/-!
# The difference states of the side tables

The machine table of the side-`d` table (`d = 1, 2, 3`) differs from the side-`0`
table `BF` only at the rows of a few states (`961`, `2836` for the sides `1` and
`3`; `428` for side `2`), and both stock parities of one side have the same machine
table.  The list `diffStates` of a side table holds the states from which a table
run can reach such a row (`PassDriverBF<d><π>Instance`, `tables_agree`).  The two
lists are

* `oddSides` (sides `1` and `3`, 18 states), and
* `sideTwo` (side `2`, 6 states), each of which is a state of `oddSides`
  (`sideTwo_sub`).

The ALIGN, PACE and SELECT code tables are the `BF` code tables on every side, so
"no code lies in `diffStates`" is checked once, on the side-`1` table against
`oddSides`; the other sides take it over unchanged (same list) or through
`Data.all_out_mono` (smaller list).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

namespace BFDiffStates

/-- The states from which the side-`1` (or side-`3`) table can reach a row where
it differs from the `BF` table (the rows of states `961`, `2836`), those states
included. -/
def oddSides : List ℕ :=
  [1, 89, 428, 652, 653, 673, 961, 997, 1516, 1976, 1977, 2000, 2021, 2475, 2477, 2642, 2643,
    2836]

/-- The states from which the side-`2` table can reach a row where it differs from
the `BF` table (the rows of state `428`), those states included. -/
def sideTwo : List ℕ := [1, 89, 428, 673, 1516, 2021]

/-- Every side-`2` difference state is a side-`1` difference state. -/
theorem sideTwo_sub : ∀ s ∈ sideTwo, s ∈ oddSides := by decide

end BFDiffStates

namespace Data

/-- A code table outside `R'` is outside every `R` contained in `R'`. -/
theorem all_out_mono {α : Type} {R R' : List ℕ} (hR : ∀ s ∈ R, s ∈ R')
    {ct : List (α × ℕ)} (hc : ct.all (fun x => !R'.contains x.2) = true) :
    ct.all (fun x => !R.contains x.2) = true := by
  rw [List.all_eq_true]
  intro x hx
  have h' := out_of_all hc hx
  cases hx2 : R.contains x.2
  · rfl
  · have hm' : R'.contains x.2 = true :=
      List.contains_iff_mem.mpr (hR _ (List.contains_iff_mem.mp hx2))
    rw [hm'] at h'
    exact absurd h' (by decide)

end Data

end Tile.Construction.Select.Select
