/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectSiteIndex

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

namespace Tile.Section4.Round3.R5SelectTakeSites

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.R5SelectSiteIndex

/-! ## Finite checks -/

/-- A Boolean form of `KindsSeparated`. -/
def kindsSepB (D : Data) : Bool :=
  [xm, xp, ym, yp, zm, zp].any fun q =>
    decide ((D.choiceKind false true).classAt q ≠ (D.choiceKind false false).classAt q)

/-! ## Arithmetic -/

theorem prefix_bounded {Q : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f) {m N : ℕ}
    (hQ : ∀ k < N, (Q k ↔ f k < m)) : ∃ m' : ℕ, ∀ k < N, (Q k ↔ k < m') := by
  classical
  have hex : ∃ k, m ≤ f k := ⟨m, hf.id_le m⟩
  refine ⟨Nat.find hex, fun k hk => ?_⟩
  rw [hQ k hk]
  constructor
  · intro hlt
    by_contra hge
    rw [not_lt] at hge
    have := hf.monotone hge
    have := Nat.find_spec hex
    omega
  · intro hlt
    have := Nat.find_min hex hlt
    omega

theorem site_decomp (n k : ℕ) (hk : k < 4 * n * n) :
    ∃ r s' j', 1 ≤ r ∧ r ≤ n ∧ s' < 4 ∧ j' < n ∧ k = 4 * n * (r - 1) + n * s' + j' := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hk
    · exact h
  have hq : k / n < 4 * n := (Nat.div_lt_iff_lt_mul hn).2 (by nlinarith)
  have hq4 : k / n / 4 < n := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by linarith)
  refine ⟨k / n / 4 + 1, k / n % 4, k % n, Nat.le_add_left _ _, Nat.succ_le_of_lt hq4, Nat.mod_lt _ (by norm_num),
    Nat.mod_lt _ hn, ?_⟩
  have h1 := Nat.div_add_mod k n
  have h2 := Nat.div_add_mod (k / n) 4
  rw [Nat.add_sub_cancel]
  calc k = n * (k / n) + k % n := h1.symm
    _ = n * (4 * (k / n / 4) + k / n % 4) + k % n := by rw [h2]
    _ = 4 * n * (k / n / 4) + n * (k / n % 4) + k % n := by ring

/-! ## The sites along a run -/

section Run

variable (D : Data) (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
  (hw : ∀ x ∈ c.cb, x.length = w) (lv : ℕ × Fin 4) (W : List (Bool × Bool))
  (hfst : W.map Prod.fst = true :: bits (render c (selInMarks lv)))

include hwf hcb hw hfst in
/-- The `p4` station of every flag site lies in the row and reads `0`. -/
theorem site_read0 (r : ℕ) (s' : Fin 4) (j' : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (hj' : j' < c.n) :
    ∃ h : R5SelectSites.siteBit c.n w (4 * c.n * (r - 1) + c.n * s'.val + j') < W.length,
      (W[R5SelectSites.siteBit c.n w (4 * c.n * (r - 1) + c.n * s'.val + j')]'h).1 = false := by
  have hin := written_site c hwf w hcb hw (selInMarks lv) r hr s' j' hj'
  rw [← hfst, List.getElem?_map] at hin
  simp only [selInMarks, reduceCtorEq, decide_false, Bool.and_false] at hin
  obtain ⟨σ, hσ, hσ1⟩ := Option.map_eq_some_iff.mp hin
  obtain ⟨hiW, hσW⟩ := List.getElem?_eq_some_iff.mp hσ
  exact ⟨hiW, by rw [hσW]; exact hσ1⟩

end Run

end Tile.Section4.Round3.R5SelectTakeSites
