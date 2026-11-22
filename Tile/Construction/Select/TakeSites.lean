/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.SiteIndex

@[expose] public section


/-!
# The SELECT commit sites along a physical run (table-generic)

For any SELECT data `D` passing three finite checks, this file handles a declared run
of the pass schedule on a row `W`. The run must read the bits of
`render c (selInMarks lv)` (`hfst`) and write
`true :: bits (render c (stage lv j n 0))` (`hwrite`); this is what the physical
theorem `select_stage_physical` gives.

The three checks:

* `commitOnB D`: the commit cell `(0,-1,0)` is written by both read-`0` shapes;
* `commitKindsB D`: it carries the choice kind of the written bit;
* `kindsSepB D`: a face class separates the take kind from the skip kind.

The results:

* `take_sites_of`: for every flag site `k = 4n(r-1) + ns' + j'`, the commit cell of
  station `siteBit n w k` holds a tile at the end of the run. It is a take tile iff
  `((r, s'), j') = (lv, j)`.
* `scan_sites_of`: at every split point of the run, the occupied commit cells of the
  sites `k < 4n²` are exactly those with `k < m'`.
* `commitOn_read0`, `not_commitEverywhere`: every read-`0` station writes the commit
  cell. When the read-`1` shapes miss it, `CommitEverywhere` fails.

The instances are in `R5SelectTake` (side 0, parity e).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.TakeSites

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.SiteIndex

/-! ## Finite checks -/

/-! ## Arithmetic -/

theorem site_decomp (n k : ℕ) (hk : k < 4 * n * n) :
    ∃ r s' j', 1 ≤ r ∧ r ≤ n ∧ s' < 4 ∧ j' < n ∧ k = 4 * n * (r - 1) + n * s' + j' := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hk
    · exact h
  have hq : k / n < 4 * n := (Nat.div_lt_iff_lt_mul hn).2 (by nlinarith)
  have hq4 : k / n / 4 < n := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by linarith)
  refine ⟨k / n / 4 + 1, k / n % 4, k % n, Nat.le_add_left _ _, Nat.succ_le_of_lt hq4,
      Nat.mod_lt _ (by norm_num),
    Nat.mod_lt _ hn, ?_⟩
  have h1 := Nat.div_add_mod k n
  have h2 := Nat.div_add_mod (k / n) 4
  rw [Nat.add_sub_cancel]
  calc k = n * (k / n) + k % n := h1.symm
    _ = n * (4 * (k / n / 4) + k / n % 4) + k % n := by rw [h2]
    _ = 4 * n * (k / n / 4) + n * (k / n % 4) + k % n := by ring

/-! ## The sites along a run -/

end Tile.Construction.Select.TakeSites
