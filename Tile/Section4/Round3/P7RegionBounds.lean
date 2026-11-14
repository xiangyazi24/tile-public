/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5LaneExtra
public import Tile.Section4.Round3.ProbeRowHistorySeparation
public import Tile.Section4.Round3.Q6serRetMiss
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Init.Prelude
import all Init.Core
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
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Classical
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Data.Finset.Image
import all Mathlib.Order.Lattice
import all Mathlib.Order.ConditionallyCompleteLattice.Defs

@[expose] public section


/-!
# Coordinate boxes of the P7 initial vacancies and of the RET route

All coordinates are in the Q6SER chain frame (first LU at `(-1, 1, 1)`,
station column `c` at `x = 32 c`).  Two finite sets used by P7 are boxed by
closed forms affine in `C`, `M` and `K = val ds`:

* `initialVacNeed_bounds`: every initial vacancy
  (`chainVacantPos C M ∪ initialVacantReserve S C M ds`) has
  `x ∈ [-3, 32C+65]`, `y ∈ [2, 17K+47]`, `z ∈ [-34, 20]`,
  under `M ≤ C` and the word-length coupling.
* `retCells_bounds`: every RET route cell and its `C'` entry has
  `x ∈ [32(C-M)-3, 32C+81]` (so `x ≥ -3` under `M ≤ C`),
  `y ∈ [13, 17K+56]`, `z ∈ [-15, -2]`.  This box is exact (attained).

Both boxes lie inside the P7 lane box `x ∈ [-100, 32C+119]`,
`y ∈ [-2, 17K+94]`, `z ∈ [-35, 21]`; no cell of either set leaves it, for any
`C`, `M`, `ds` with `M ≤ C` (and the coupling for the vacancy set).

## Proof architecture

The vacancy set is split along its route-level enumeration
`P5DiagnosticReserveIdx.initialVacantList`:

1. chain route cells: the `chainRoute_bridge` identifies them with
   `chainIdx C M` keys, boxed by `chainIdx_bound` and `chainRouteIdx_box`;
2. the chain exit `exitMove C M`: the single cell `(32(C-M)-1, 18, -13)`;
3. probe-cut vacancies of row `j ≤ K`: the pass placements (via
   `cutVacant_cases` and `probePass_bridge`, boxed by `probeRow_bound` and
   `probePassIdx_yz`) and the final handoff `rowOffset + (31, 2, 0)`;
4. reset routes of row `j < K`: index keys `rowOffsetKey + resetIdx`, boxed
   by `resetIdx_bound` and `resetIdx_yz`, and the reset exit
   `(32(C-M)-1, 17(j+1)+18, -13)`.

The RET cells are `retBase C M + c` with `c` a template cell at an A anchor
`(32 a, 17 K, 0)` or a B anchor `(0, 17 g, 0)`; seven kernel checks box the
seven templates.

Measured (`#eval` over `val ds ∈ {1, 2, 3, 5, 7}`, `C - M ∈ {0, 1, 4}`): the
vacancy set spans `x ∈ [-3, 32C+65]`, `y ∈ [2, 17K+36 or 17K+37]`,
`z ∈ [-17, 11]`; the proved `y`/`z` ends are the template boxes of the
existing schedule lemmas, not the attained values.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P7RegionBounds

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbe (probeDriver)
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame
open Tile.Section4.Round3.ProbeRowLedger
open Tile.Section4.Round3.ProbeRowsAllCuts
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.P5DiagnosticInitialMaterial

/-! ## 0. Keys and decoded entries -/

theorem key_eq {p : Position 3} {k : Key} (h : keyPos p = k) :
    p 0 = k.1 ∧ p 1 = k.2.1 ∧ p 2 = k.2.2 := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- A decoded template entry sits at its cell. -/
theorem dec_key (e : Entry) : keyPos (dec e).1 = e.cell :=
  congrArg Prod.fst (decode_entry e)

/-! ## 1. The chain route and its exit -/

/-- Every chain route move sits at the key of a `chainIdx` entry. -/
theorem walk_key {C M : ℕ} {mv : PhysicalMove 3 Label} (h : mv ∈ walkMoves C M) :
    ∃ e ∈ chainIdx C M, keyPos mv.1 = e.1 := by
  have hb := congrArg (List.map Prod.fst) (chainRoute_bridge ((.P, (C : ℤ) + 2) ::
    (.F, (C : ℤ) + 1) :: (mtail C ++ (qtail 2 C ++ wtail C M))))
  simp only [List.map_map] at hb
  have hmem : keyPos mv.1 ∈ (route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Prod.fst ∘ moveKey) :=
    List.mem_map.mpr ⟨mv, h, rfl⟩
  rw [hb] at hmem
  obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
  exact ⟨e, he, hk.symm⟩

theorem headE_X_cell : (headE .X).cell = (-1, 18, -13) := by decide +kernel

/-- **Chain vacancies**: route and exit, `x ∈ [-3, 32C+65]`, `y ∈ [2, 30]`,
`z ∈ [-20, 20]`. -/
theorem chainVacant_bounds {C M : ℕ} (hCM : M ≤ C) {q : Position 3}
    (hq : q ∈ chainVacantPos C M) :
    -3 ≤ q 0 ∧ q 0 ≤ 32 * (C : ℤ) + 65 ∧ 2 ≤ q 1 ∧ q 1 ≤ 30 ∧ -20 ≤ q 2 ∧ q 2 ≤ 20 := by
  have hCM' : (M : ℤ) ≤ C := by exact_mod_cast hCM
  unfold chainVacantPos at hq
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  rcases List.mem_append.mp hmv with h | h
  · obtain ⟨e, he, hk⟩ := walk_key h
    obtain ⟨h0, h1, h2⟩ := key_eq hk
    obtain ⟨-, hx0, hx1⟩ := chainIdx_bound C M hCM e he
    have hb := R5LaneExtra.chainRouteIdx_box _ e he
    rw [h0, h1, h2]
    omega
  · rw [List.mem_singleton] at h
    subst h
    have hk := dec_key (atE (col ((C : ℤ) - M)) (headE .X))
    have hX := headE_X_cell
    simp only [Entry.cell, Prod.mk.injEq] at hX
    obtain ⟨x0, x1, x2⟩ := hX
    obtain ⟨h0, h1, h2⟩ := key_eq hk
    unfold exitMove
    rw [h0, h1, h2]
    simp only [Entry.cell, atE, col]
    omega

/-! ## 2. Probe-cut vacancies -/

/-- The key of the row frame, from the coupling. -/
theorem rowOffsetKey_vals (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) :
    (rowOffsetKey C M ds k).1 = 32 * ((C : ℤ) + 1) ∧
      (rowOffsetKey C M ds k).2.1 = 17 * ((k : ℤ) + 1) ∧
      (rowOffsetKey C M ds k).2.2 = -14 :=
  ⟨rowOffsetKey_x C M ds hlen k, by simp [rowOffsetKey], by simp [rowOffsetKey]⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Probe-cut vacancies of row `j`**: pass cells and the final handoff. -/
theorem cutVacant_bounds (S : System 3 Label) {C M : ℕ} (hCM : M ≤ C) {ds : List Bool}
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (j : ℕ) {q : Position 3}
    (hq : q ∈ (rowDriver C M ds j).cutVacant pInitial true (probeTail ds j)) :
    -1 ≤ q 0 ∧ q 0 ≤ 32 * (C : ℤ) + 63 ∧ 17 * ((j : ℤ) + 1) - 1 ≤ q 1 ∧
      q 1 ≤ 17 * ((j : ℤ) + 1) + 30 ∧ -34 ≤ q 2 ∧ q 2 ≤ 6 := by
  have hCM' : (M : ℤ) ≤ C := by exact_mod_cast hCM
  rcases ProbeRowHistorySeparation.cutVacant_cases (rowDriver C M ds j) S pInitial true
      (probeTail ds j) q hq with ⟨pl, hpl, rfl⟩ | hq
  · have hb := congrArg (List.map Prod.fst)
      (probePass_bridge S C M ds j (true :: probeTail ds j))
    simp only [List.map_map] at hb
    have hmem : keyPos pl.position ∈
        ((rowDriver C M ds j).passSchedule S pInitial (true :: probeTail ds j)).map
          (Prod.fst ∘ placementKey S) :=
      List.mem_map.mpr ⟨pl, hpl, rfl⟩
    rw [hb] at hmem
    obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
    obtain ⟨h0, h1, h2⟩ := key_eq hk.symm
    obtain ⟨-, hx0, hx1⟩ := probeRow_bound C M ds hlen j e he
    have hyz := R5LaneExtra.probePassIdx_yz _ _ _ _ e he
    obtain ⟨-, hv1, hv2⟩ := rowOffsetKey_vals C M ds hlen j
    rw [hv1, hv2] at hyz
    simp only [Function.comp, decodeIdx] at h0 h1 h2
    rw [h0, h1, h2]
    omega
  · have hfinal : ((rowDriver C M ds j).finalExit pInitial true (probeTail ds j)).1 =
        Position.translate (rowOffset C M ds j) (pos 31 2 0) := by
      change (((probeDriver (rowParity j)).offset (rowOffset C M ds j)).finalExit
        pInitial true (probeTail ds j)).1 = _
      rw [ProbeRowTransport.offset_finalExit]
      rfl
    rw [hq, hfinal, rowOffset_of_coupling C M ds hlen j]
    simp only [Position.translate_apply, pos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    omega

/-! ## 3. Reset vacancies -/

theorem nextLu_cell (p : Parity) : (nextLu p).cell = (-1, 18, 1) := by
  cases p <;> rfl

/-! ## 4. The whole initial vacancy set -/

/-! ## 5. The RET route -/

section Ret

open Tile.Section4.Round3.PassDriverReturn

/-- A cell list inside a box. -/
def boxB (xl xh yl yh zl zh : ℤ) (L : List Cell) : Bool :=
  L.all fun c => decide (xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh)

theorem boxB_mem {xl xh yl yh zl zh : ℤ} {L : List Cell} (h : boxB xl xh yl yh zl zh L = true)
    {c : Cell} (hc : c ∈ L) :
    xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh :=
  of_decide_eq_true (List.all_eq_true.mp h c hc)

theorem box_h : boxB (-2) 49 8 39 1 12 hCells = true := by decide +kernel
theorem box_aP : boxB (-2) 31 8 8 4 12 aPCells = true := by decide +kernel
theorem box_astop : boxB (-2) (-1) 3 8 6 12 astopCells = true := by decide +kernel
theorem box_bin : boxB (-2) 1 2 4 (-1) 12 binCells = true := by decide +kernel
theorem box_bP : boxB (-2) 1 2 20 (-1) 12 bPCells = true := by decide +kernel
theorem box_bstop : boxB (-2) 1 (-4) 5 (-1) 12 bstopCells = true := by decide +kernel
theorem box_cprime : boxB (-3) (-3) (-4) (-4) 12 12 [PassDriverReturnGenerated.cprimeIn.cell] =
    true := by decide +kernel

/-- Every RET template cell (walk and `C'` entry), with horizontal parameter
`n` and vertical parameter `m`, lies in `[-3, 32n+49] × [-4, 17m+39] × [-1, 12]`. -/
theorem retTemplate_bounds {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m ++ cellsWB m) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) + 49 ∧ -4 ≤ c.2.1 ∧ c.2.1 ≤ 17 * (m : ℤ) + 39 ∧
      -1 ≤ c.2.2 ∧ c.2.2 ≤ 12 := by
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp h with h | h
  · rcases mem_cellsWA h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_h hx
      simp only [PassDriverReturn.addCell, aAnchor]
      omega
    · have := boxB_mem box_aP hx
      simp only [PassDriverReturn.addCell, aAnchor]
      omega
    · have := boxB_mem box_astop hx
      simp only [PassDriverReturn.addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_bin hx
      simp only [PassDriverReturn.addCell, bAnchor]
      omega
    · have := boxB_mem box_bP hx
      simp only [PassDriverReturn.addCell, bAnchor]
      omega
    · have := boxB_mem box_bstop hx
      simp only [PassDriverReturn.addCell, bAnchor]
      omega
    · have := boxB_mem box_cprime hx
      simp only [PassDriverReturn.addCell, bAnchor]
      omega

end Ret

/-! ## 6. The shallow initial vacancies are chain walk cells -/

end Tile.Section4.Round3.P7RegionBounds

#print axioms Tile.Section4.Round3.P7RegionBounds.chainVacant_bounds
#print axioms Tile.Section4.Round3.P7RegionBounds.cutVacant_bounds
#print axioms Tile.Section4.Round3.P7RegionBounds.retTemplate_bounds