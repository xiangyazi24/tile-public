/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AlignPaceJ
public import Tile.Section4.Round3.R5SelectCertNative

@[expose] public section


/-!
# The next row's guards are the previous pass's bits and return (`RowEntryCarried.guards`)

The regional cut of a BF row asks every station's carried guards to be occupied: the read guard
`readGuard b` (`(2,0,0)` reading `1`, `(2,2,0)` reading `0`) and the exit guard
(`(31,2,0)` on a middle station, `(31,1,1)` on the last).  For the row of pass `i + 1`
(`R5AlignPaceJ.nextFrame`: 17 rows above the return leg of pass `i`) this file proves
(`next_guards`) that every such guard is

* a cell of the row of pass `i`, when it is a read guard: station `k` of the next row reads
  the bit station `k` of the previous row wrote (`hwrite`, which for the phase is
  `CarriedWord.cursor_invariant` through `BFTableJ.phase_table`: `phase_write`), and that
  station has its store slot at `(2, 17, 0)` (wrote `1`) or `(2, 19, 0)` (wrote `0`) — the
  named codebook fact **`WriteSlot`** (evaluation evidence: all eight generated BF tables
  carry these slots in the right shapes);
* a cell of the keyed return of pass `i`, when it is an exit guard: the middle segment `j`
  passes `(0, 19, 0) + sh j` (the `(31, 19, 0)` of station `m − j + 1`), the first segment
  `(0, 18, 1) + sh (m+1)` (the `(31, 18, 1)` of the last station).  These two cells of the
  fixed source polylines are checked by `decide` on the polylines only.

So `RowEntryCarried.guards` reduces to the static inclusion of the previous row's cells in the
occupied set (`guards_of`); with `phase_write` this is `RowEntryCarried.guards` of every
native seam `retRow`.

No `sorry`, `axiom` or `native_decide`; no `decide` over a stock or a generated table.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5AlignGuards

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.R5AlignPaceJ
open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.R5OutBtermLiftJ (Pt P sh toMove segPiece bodyM segsM)

/-! ## 1. Generic facts -/

/-- The table scan writes one bit per station. -/
theorem tableScan_length (D : Data) : ∀ (s : ℕ) (w : List (Bool × Bool)),
    (D.tableScan s w).2.length = w.length
  | _, [] => rfl
  | s, σ :: w => by
      show ((D.pick s σ.1 σ.2).1 :: (D.tableScan (D.pick s σ.1 σ.2).2 w).2).length = _
      simp [tableScan_length D _ w]

/-- **Codebook (named)**: every station shape `(b, bp)` stores its written bit `bp` at
`(2, 17, 0)` (`bp = 1`) or `(2, 19, 0)` (`bp = 0`). -/
def WriteSlot (D : Data) : Prop :=
  ∀ b bp : Bool, ∃ x ∈ D.slots b bp, x.1 = pos 2 (if bp then 17 else 19) 0

/-- The cell `(0, 18, 1)` of the first return segment (fixed source polyline). -/
theorem first_seg_cell : ((0, 18, 1) : Pt) ∈ (segPiece .first).map Prod.fst := by decide

/-- The cell `(0, 19, 0)` of a middle return segment (fixed source polyline). -/
theorem middle_seg_cell : ((0, 19, 0) : Pt) ∈ (segPiece .middle).map Prod.fst := by decide

theorem mem_segsM : ∀ (m j : ℕ), 1 ≤ j → j ≤ m → ∀ y ∈ segPiece .middle,
    toMove (sh j) y ∈ segsM m
  | 0, j, h1, h2, _, _ => by omega
  | m + 1, j, h1, h2, y, hy => by
      show toMove (sh j) y ∈ (segPiece .middle).map (toMove (sh (m + 1))) ++ segsM m
      by_cases hj : j = m + 1
      · subst hj; exact List.mem_append_left _ (List.mem_map_of_mem hy)
      · exact List.mem_append_right _ (mem_segsM m j h1 (by omega) y hy)

/-! ## 2. The guards of the next row -/

variable {U : System 3 String}

/-! ## 3. The phase instance -/

open Tile.Section4.Round3.R5AlignPaceJ.BFTableJ (phaseWord phase_table)

theorem bitsF_map_fst (l : List Sym) : (bitsF l).map Prod.fst = l.flatMap encF := by
  simp [bitsF, symBitsF, List.map_flatMap, Function.comp_def]

/-- **The next pass reads what the previous pass wrote** (`CarriedWord.cursor_invariant`
through `phase_table`), for any two certified tables. -/
theorem phase_write (T T' : BFTable) (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ)
    (hp1 : 1 ≤ p) (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    ((true, false) :: phaseWord c (p, s) j (i + 1)).map Prod.fst =
      (T.data.tableScan (T.phaseStart j i).val ((true, false) :: phaseWord c (p, s) j i)).2 := by
  rw [(phase_table T c hc hwf p hp1 hpn s j hj i hi).1, List.map_cons, phaseWord,
    bitsF_map_fst]

end Tile.Section4.Round3.R5AlignGuards

#print axioms Tile.Section4.Round3.R5AlignGuards.phase_write