/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupSeamTables
public import Tile.Section4.Round3.PassDriverFUPStockFast
public import Tile.Section4.Round3.PassDriverFupReturnCheckE
public import Tile.Section4.Round3.PassDriverFupReturnCheckO
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Cast
import all Init.Data.Array.DecidableEq
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core

@[expose] public section


/-!
# FUP.9 → FAN handoff tables (BOARD P11)

`FUP.9`'s head ends at `(-1,18,7)`; its last tile's `zp` face carries FAN
side 0's launch label (`fup_stock.fup_route`: `fan_launch(side, nxt)` after
`FUP.9`).  Its receiver is FAN's launch tile `R1_LU`, frame cell
`(-1,1,1)` of FAN's first station, taken by the generator from
`fan.fan_station` and checked there to be the unique receiver of that label in
FAN's own stock (`gen_round5_fup_lean.py`, `fan_launch_receiver`); it is
`PassDriverFUPPieceGenerated.fanLaunchE`/`fanLaunchO`.  FAN's first station
frame is therefore placed exactly where a tenth FUP pass would be,
`(0,17,7)` above `FUP.9`, and FAN's launch sits at `(-1,18,8)` in `FUP.9`'s
westmost station frame.

* `fanLU p`: FAN's launch at parity `!p`, in the frame of `FUP.9` at parity `p`;
* `fan_handoff_check`: the whole head of `FUP.9` followed by `fanLU` passes
  the whole-inventory route check (the last head tile's `zp` has exactly the
  FAN launch tile as receiver);
* `fan_cell_free`: no cell of any `FUP.9` piece is FAN's launch cell
  `(-1,18,8)`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupFanTables

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteTables
open Tile.Section4.Round3.PassDriverFupPassTables
open Tile.Section4.Round3.PassDriverFupSeamTables
open Tile.Section4.Round3.PassDriverFupRouteShift
open Tile.Section4.Round3.PassDriverFupGen (lastStepB rawRouteCheckG_two rawRouteCheckG_snoc)
open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-- The stock row of FAN's launch tile at parity `q` (`false` = `e`). -/
def fanRow (q : Bool) : ℕ := if q then 7885 else 7884

theorem fanLaunchE_eq : fanLaunchE = [((-1 : ℤ), (1 : ℤ), (1 : ℤ), fanRow false)] := (rfl)
theorem fanLaunchO_eq : fanLaunchO = [((-1 : ℤ), (1 : ℤ), (1 : ℤ), fanRow true)] := (rfl)

/-- FAN's launch, handed off by `FUP.9` at parity `p`: FAN runs at parity `!p`,
its launch at `(-1,1,1) + (0,17,7)` in `FUP.9`'s westmost station frame. -/
def fanLU (p : Bool) : Entry := (-1, 18, 8, fanRow (!p))

theorem fanLU_cell (p : Bool) : (fanLU p).cell = (nextLU 8 p).cell := (rfl)

/-! ## The handoff to FAN, from the pass relabelling

The head of `FUP.9` is the head of `FUP.1` with rows shifted (`ReturnCheck*.head_*`). Its last
tile's `zp` face is the one face the relabelling does not carry to a tenth pass: it carries the
code `w = psi^8 c`, `c` the pass-`0` code. A pass row carrying `w` on `zm` would, `k` passes back
(`shift_back_iter`), be a pass-`0` row carrying `tau^k w`, and no `tau^k w` (`k <= 8`) is a pass-`0`
`zm` code; of the two FAN rows exactly FAN's launch at the next parity carries it. So the
receivers of that face are FAN's launch alone, without a bucket or route lookup. -/

/-- The closed facts of the FAN handoff: the last step's cells (as for every pass), the code
`w` and its `tau` iterates against the pass-`0` `zm` codes, and the two FAN codes. -/
noncomputable def fanHandoffB (p : Bool) : Bool :=
  let r := (headLast 0 p).row
  let w := psiIter 8 (fcodeF r zp)
  lastStepB (((headBody 8 p).map Entry.cell).reverse ++ [((-1 : ℤ), (8 : ℤ), (5 : ℤ))])
      (headLast 8 p) (fanLU p) &&
    cellDir (headLast 8 p).cell (fanLU p).cell == zp && decide (r < 876) &&
    (headLast 8 p).row == r + 876 * 8 && w != 0 &&
    (List.range 9).all (fun k => !(pass0Mask zm).testBit (tauIter k w)) &&
    (if !p then fanCodeB zm == w && fanCodeA zm != w else fanCodeA zm == w && fanCodeB zm != w)

private theorem fanHandoffFacts : ∀ p : Bool, fanHandoffB p = true := by
  decide +kernel

/-- **The last head tile of `FUP.9` has FAN's launch as its only `zp` receiver.** -/
theorem stockR_fan (p : Bool) : stockR (headLast 8 p).row zp = #[(fanLU p).row] := by
  have h := fanHandoffFacts p
  simp only [fanHandoffB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', fcodeF_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hr⟩, hrow⟩, hw0⟩, htau⟩, hfan⟩ := h
  set r := (headLast 0 p).row
  set w := psiIter 8 (fcode r zp)
  have hcode : fcode (headLast 8 p).row zp = w := by
    rw [hrow]; exact shift_iter r zp 8 (by omega)
  rw [stockR_fcode, hcode, if_neg hw0]
  have hzp : zp.opposite = zm := by decide
  rw [hzp]
  apply Array.toList_inj.mp
  apply eq_of_mem_iff (bucket_inc zm w) (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucket]
  show _ ↔ s ∈ [(fanLU p).row]
  rw [List.mem_singleton]
  have hfr : (fanLU p).row = fanRow (!p) := rfl
  rw [hfr]
  constructor
  · rintro ⟨hs, hsc⟩
    by_cases h84 : s < 7884
    · exfalso
      have hk : s / 876 < 9 := by omega
      have hb := shift_back_iter s zm (s / 876) (by omega) h84
      have hm := in_pass0Mask (s - 876 * (s / 876)) (by omega) zm
      rw [hb, hsc, htau (s / 876) hk] at hm
      cases hm
    · have hs' : s = 7884 ∨ s = 7885 := by
        have : s < 7886 := hs
        omega
      rcases hs' with rfl | rfl <;> cases p <;>
        simp_all [fanRow, (fan_eq zm).1, (fan_eq zm).2]
  · intro hs
    rw [hs]
    refine ⟨by cases p <;> decide, ?_⟩
    cases p <;> simp_all [fanRow, (fan_eq zm).1, (fan_eq zm).2]

/-- **`FUP.9`'s head followed by FAN's launch passes the route check.** -/
theorem fan_handoff_check (p : Bool) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable (8 : Fin 9) p ++ [fanLU p]) = true := by
  have hhead : rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable (8 : Fin 9) p) = true := by
    cases p
    · exact PassDriverFupReturnCheckE.head_e 8
    · exact PassDriverFupReturnCheckO.head_o 8
  have h := fanHandoffFacts p
  simp only [fanHandoffB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hstep, hdir⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [rawRouteCheck_eq, ← headBody_append, List.append_assoc, List.singleton_append]
  apply rawRouteCheckG_snoc
  · rw [headBody_append, ← rawRouteCheck_eq]
    exact hhead
  · apply rawRouteCheckG_two _ _ _ hstep
    rw [hdir]
    exact stockR_fan p

theorem head_fanLU_nodup (p : Bool) :
    ((headTable (8 : Fin 9) p ++ [fanLU p]).map Entry.cell).Nodup := by
  have h := head_nextLU_nodup 8 p
  simp only [List.map_append, List.map_cons, List.map_nil] at h ⊢
  rwa [fanLU_cell]

/-- No cell of a piece of `FUP.9` is FAN's launch cell. -/
private theorem fan_cell_free_one : ∀ (p : Bool) (a : PieceId),
    ∀ e ∈ pieceOf (0 : Fin 9) p a, e.cell ≠ ((-1 : ℤ), (18 : ℤ), (8 : ℤ)) := by
  intro p a
  cases a <;> revert p <;> decide +kernel

theorem fan_cell_free : ∀ (p : Bool) (a : PieceId),
    ∀ e ∈ pieceOf (8 : Fin 9) p a, e.cell ≠ ((-1 : ℤ), (18 : ℤ), (8 : ℤ)) := by
  intro p a
  rw [pieceOf_shift 8 p a]
  exact forall_shiftEntries (P := fun c => c ≠ ((-1 : ℤ), (18 : ℤ), (8 : ℤ)))
    (fan_cell_free_one p a)

end Tile.Section4.Round3.PassDriverFupFanTables
