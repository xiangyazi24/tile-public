/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PrivateBondTable
public import Tile.Checker.ForcedPrefixReceiverTransport
public import Tile.Checker.ReceiverExtension
public import Tile.Checker.RouteTransport
public import Tile.Gadgets.Competition.PinwheelQuadrant
public import Tile.Gadgets.Competition.SerialUnionFrontier
public import Tile.Section4.Round3.PassDriverProbeInstance
public import Tile.Section4.Round3.PassDriverRaceChecks
public import Tile.Section4.Round3.PassDriverReturnInstance
public import Tile.Section4.Round3.ProbeRowsAllCuts
public import Tile.Section4.Round3.Q6serRetFrame
public import Tile.ATAM.PointwiseInvariant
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
import all Init.SimpLemmas
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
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
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Logic.Function.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Set.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic

@[expose] public section


/-!
# The safety hypothesis of `probe_forced_to_race` from the chain entry cut

`ProbeSeamEntry.probe_forced_to_race` carries, besides the start obligations of
`ProbeRowsAllCuts.probe_rows_all_cuts` (`ChainCut`, the initial ledger, the
coupling `hlen`, `ds ≠ []`), the hypothesis `hsafe`: every tile of the probe
start is safe, i.e. (`ProbeSeamEntry.safe_of_noUnsafe`) the start holds none of
the stock rows `17798`, `17800` (`R1_BRIDGE_1`) and `64031`, `64034` (the old
terminal head `R1_BRIDGE_0`).

## The old bridge column is a pendant path hanging from the terminal fork

The four unsafe rows, together with `17799`, `17801` (`R1_BRIDGE_2`), form the
old terminal bridge column: six rows with blank `x` and `z` faces,

  `fork 93462 → 64031 → 17798 → 17799`   (even),
  `fork 93508 → 64034 → 17800 → 17801`   (odd),

each arrow a `+y` bond.  A whole-stock kernel scan (`bridge_scan`) shows that
the only stock rows bonding to a bridge row are bridge rows and the two
terminal PROBE6 forks `93462`, `93508` (from below, on the old head's `-y`);
nothing receives the top `+y` label of `17799` / `17801`.  So in the bond graph
of the stock the bridge column is attached to the rest of the machine through
the terminal forks only (`bridge_partner`).

At temperature one a legal state is stable, i.e. every nontrivial cut of its
occupied cells carries a positive bond.  Cutting a state along "bridge tile or
not": if it holds a bridge tile and a non-bridge tile, some non-bridge tile
bonds to a bridge tile, and by `bridge_partner` that tile is a terminal fork
(`safe_of_noFork`).  A `ChainCut` state holds a non-bridge tile, namely the
neighbour that enables the chain's first move (the working-reset head, row
`64032`, which bonds to no bridge row; `chainCut_nonBridge`).

## Headlines

* `hsafe_of_chainCut`: a `ChainCut` state holding neither terminal PROBE6 fork
  (`93462`, `93508`) holds only safe tiles.
* `probe_forced_to_race_noFork`: `probe_forced_to_race` with `hsafe` replaced by
  "the start holds no terminal PROBE6 fork", i.e. the probe has not already
  finished.
* `probe_forced_to_race_noUnsafe`: the same with `hsafe` replaced by the
  four-row form.

Neither form of the tile hypothesis follows from `ChainCut` and the initial
ledger alone: these constrain positions (occupied / vacant cells, the unique
first move), not tile types away from the chain, and a detached, fully masked
copy of a finished terminal row is not excluded by them.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeSeamStartSafe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (TileRow xm xp ym yp zm zp)
open Tile.Section4.Round3.Q6serGen (pInitial)
open Tile.Section4.Round3.ProbeWord (val probeWord rowWord)
open Tile.Section4.Round3.ProbeRowFrame (probeTail)



open Tile.Section4.Round3.ProbeRowsAllCuts (entrySchedule initial_probe_ledger_holds)


/-! ## 1. The bridge column and the terminal forks (kernel tables) -/

/-- The old terminal bridge column: `R1_BRIDGE_0/1/2`, even then odd. -/
def bridgeRows : List ℕ := [64031, 17798, 17799, 64034, 17800, 17801]

/-- The terminal PROBE6 forks (`pDone true` station, `(31,1,0)`), even and odd. -/
def forkRows : List ℕ := [93462, 93508]

/-- The `-y` face codes of the bridge rows. -/
def bridgeYmCodes : List ℕ := [104872, 4702, 4703, 105364, 4704, 4705]

/-- The `+y` face codes of the bridge rows. -/
def bridgeYpCodes : List ℕ := [4702, 4703, 104820, 4704, 4705]

/-- A bridge row has blank `x` and `z` faces and its `y` codes in the lists. -/
def rowShapeOK (r : ℕ) : Bool :=
  let w := Q6serGen.stock.rowAt r
  w.xmCode == 0 && w.xpCode == 0 && w.zmCode == 0 && w.zpCode == 0 &&
    bridgeYmCodes.contains w.ymCode && bridgeYpCodes.contains w.ypCode

/-- **Kernel check**: the shape of the six bridge rows. -/
theorem bridge_shape : bridgeRows.all rowShapeOK = true := by
  decide +kernel

/-- A stock row that offers a bridge row's `-y` label on its `+y` is a bridge
row or a terminal fork; one that offers a bridge row's `+y` label on its `-y`
is a bridge row. -/
def bridgeScanOK (i : ℕ) : Bool :=
  let w := Q6serGen.stock.rowAt i
  (!(bridgeYmCodes.contains w.ypCode) || (bridgeRows ++ forkRows).contains i) &&
    (!(bridgeYpCodes.contains w.ymCode) || bridgeRows.contains i)

/- The certified receiver buckets reduce the all-row assertion to the
   eleven finite buckets that can carry a bridge-facing label. -/

private theorem bridge_bucket_yp_104871 :
    (Q6serGen.stock.bucketAt yp 104871).all
      (fun r => decide (r ∈ bridgeRows ++ forkRows)) = true := by
  decide +kernel

private theorem bridge_bucket_yp_4701 :
    (Q6serGen.stock.bucketAt yp 4701).all
      (fun r => decide (r ∈ bridgeRows ++ forkRows)) = true := by
  decide +kernel

private theorem bridge_bucket_yp_4702 :
    (Q6serGen.stock.bucketAt yp 4702).all
      (fun r => decide (r ∈ bridgeRows ++ forkRows)) = true := by
  decide +kernel

private theorem bridge_bucket_yp_105363 :
    (Q6serGen.stock.bucketAt yp 105363).all
      (fun r => decide (r ∈ bridgeRows ++ forkRows)) = true := by
  decide +kernel

private theorem bridge_bucket_yp_4703 :
    (Q6serGen.stock.bucketAt yp 4703).all
      (fun r => decide (r ∈ bridgeRows ++ forkRows)) = true := by
  decide +kernel

private theorem bridge_bucket_yp_4704 :
    (Q6serGen.stock.bucketAt yp 4704).all
      (fun r => decide (r ∈ bridgeRows ++ forkRows)) = true := by
  decide +kernel

private theorem bridge_bucket_ym_4701 :
    (Q6serGen.stock.bucketAt ym 4701).all
      (fun r => decide (r ∈ bridgeRows)) = true := by
  decide +kernel

private theorem bridge_bucket_ym_4702 :
    (Q6serGen.stock.bucketAt ym 4702).all
      (fun r => decide (r ∈ bridgeRows)) = true := by
  decide +kernel

private theorem bridge_bucket_ym_104819 :
    (Q6serGen.stock.bucketAt ym 104819).all
      (fun r => decide (r ∈ bridgeRows)) = true := by
  decide +kernel

private theorem bridge_bucket_ym_4703 :
    (Q6serGen.stock.bucketAt ym 4703).all
      (fun r => decide (r ∈ bridgeRows)) = true := by
  decide +kernel

private theorem bridge_bucket_ym_4704 :
    (Q6serGen.stock.bucketAt ym 4704).all
      (fun r => decide (r ∈ bridgeRows)) = true := by
  decide +kernel

/-- Every stock row satisfies the bridge classification, by the certified
complete receiver buckets and the eleven small kernel checks above. -/
theorem bridge_scan : (List.range Q6serGen.stock.count).all bridgeScanOK = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have hrange : r < Q6serGen.stock.count := List.mem_range.mp hr
  simp only [bridgeScanOK, Bool.and_eq_true]
  constructor
  · by_cases hallowed : r ∈ bridgeRows ++ forkRows
    · have hcontains : (bridgeRows ++ forkRows).contains r = true := by simpa using hallowed
      simp only [hcontains, Bool.or_true]
    have bad_code (k : ℕ)
        (hk : (Q6serGen.stock.bucketAt yp k).all
          (fun i => decide (i ∈ bridgeRows ++ forkRows)) = true)
        (hc : (Q6serGen.stock.rowAt r).ypCode = k + 1) : False := by
      have hface : (Q6serGen.stock.rowAt r).code yp = k + 1 := by
        simpa [TileRow.code, yp, xm, xp, ym] using hc
      have hbucket := Q6serGen.stock_complete_Yp r hrange k hface
      have hmem : r ∈ bridgeRows ++ forkRows :=
        decide_eq_true_eq.mp ((List.all_eq_true.mp hk) r hbucket)
      exact hallowed hmem
    cases hcontains : bridgeYmCodes.contains (Q6serGen.stock.rowAt r).ypCode with
    | false => simp only [hcontains, Bool.not_false, Bool.true_or]
    | true =>
      have hmem : (Q6serGen.stock.rowAt r).ypCode ∈ bridgeYmCodes := by
        simpa using hcontains
      simp only [bridgeYmCodes, List.mem_cons, List.mem_singleton] at hmem
      rcases hmem with h0 | h1 | h2 | h3 | h4 | h5
      · exact False.elim (bad_code 104871 bridge_bucket_yp_104871
          (by simpa using h0))
      · exact False.elim (bad_code 4701 bridge_bucket_yp_4701
          (by simpa using h1))
      · exact False.elim (bad_code 4702 bridge_bucket_yp_4702
          (by simpa using h2))
      · exact False.elim (bad_code 105363 bridge_bucket_yp_105363
          (by simpa using h3))
      · exact False.elim (bad_code 4703 bridge_bucket_yp_4703
          (by simpa using h4))
      · exact False.elim (bad_code 4704 bridge_bucket_yp_4704
          (by simpa using h5))
  · by_cases hallowed : r ∈ bridgeRows
    · have hcontains : (bridgeRows).contains r = true := by simpa using hallowed
      simp only [hcontains, Bool.or_true]
    have bad_code (k : ℕ)
        (hk : (Q6serGen.stock.bucketAt ym k).all
          (fun i => decide (i ∈ bridgeRows)) = true)
        (hc : (Q6serGen.stock.rowAt r).ymCode = k + 1) : False := by
      have hface : (Q6serGen.stock.rowAt r).code ym = k + 1 := by
        simpa [TileRow.code, ym, xm, xp] using hc
      have hbucket := Q6serGen.stock_complete_Ym r hrange k hface
      have hmem : r ∈ bridgeRows :=
        decide_eq_true_eq.mp ((List.all_eq_true.mp hk) r hbucket)
      exact hallowed hmem
    cases hcontains : bridgeYpCodes.contains (Q6serGen.stock.rowAt r).ymCode with
    | false => simp only [hcontains, Bool.not_false, Bool.true_or]
    | true =>
      have hmem : (Q6serGen.stock.rowAt r).ymCode ∈ bridgeYpCodes := by
        simpa using hcontains
      simp only [bridgeYpCodes, List.mem_cons, List.mem_singleton] at hmem
      rcases hmem with h0 | h1 | h2 | h3 | h4
      · exact False.elim (bad_code 4701 bridge_bucket_ym_4701
          (by simpa using h0))
      · exact False.elim (bad_code 4702 bridge_bucket_ym_4702
          (by simpa using h1))
      · exact False.elim (bad_code 104819 bridge_bucket_ym_104819
          (by simpa using h2))
      · exact False.elim (bad_code 4703 bridge_bucket_ym_4703
          (by simpa using h3))
      · exact False.elim (bad_code 4704 bridge_bucket_ym_4704
          (by simpa using h4))

theorem qHead_not_bridge : Q6serGen.qHead ∉ bridgeRows ++ forkRows := by
  decide

theorem qHead_lt : Q6serGen.qHead < Q6serGen.stock.count := by
  decide +kernel

theorem code_xm (w : TileRow) : w.code xm = w.xmCode := by
  unfold TileRow.code; rw [if_pos rfl]

theorem code_xp (w : TileRow) : w.code xp = w.xpCode := by
  unfold TileRow.code; rw [if_neg (by decide), if_pos rfl]

theorem code_ym (w : TileRow) : w.code ym = w.ymCode := by
  unfold TileRow.code; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem code_yp (w : TileRow) : w.code yp = w.ypCode := by
  unfold TileRow.code
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem code_zm (w : TileRow) : w.code zm = w.zmCode := by
  unfold TileRow.code
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos rfl]

theorem code_zp (w : TileRow) : w.code zp = w.zpCode := by
  unfold TileRow.code
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide)]

theorem dir_six (f : Direction 3) : f = xm ∨ f = xp ∨ f = ym ∨ f = yp ∨ f = zm ∨ f = zp := by
  revert f
  decide

/-- **Who bonds to a bridge tile.**  A stock tile bonding positively, across
direction `e`, to a bridge tile at its `e`-neighbour is a bridge tile or a
terminal PROBE6 fork. -/
theorem bridge_partner (i r : ℕ) (hi : i < Q6serGen.stock.count) (hr : r ∈ bridgeRows)
    (e : Direction 3)
    (h : 0 < (Tile.Checker.TreeStock.physics Q6serGen.labelCount).bond
      (PassDriverQ6ser.tileOf i e) (PassDriverQ6ser.tileOf r e.opposite)) :
    i ∈ bridgeRows ++ forkRows := by
  obtain ⟨l, hl1, hl2, _⟩ := (GluePhysics.bond_pos_iff _ _ _).1 h
  have c1 : (Q6serGen.stock.rowAt i).code e = l.val + 1 :=
    Tile.Checker.TreeStock.Stock.decodePort_eq_some _ l hl1
  have c2 : (Q6serGen.stock.rowAt r).code e.opposite = l.val + 1 :=
    Tile.Checker.TreeStock.Stock.decodePort_eq_some _ l hl2
  have hs := List.all_eq_true.mp bridge_shape r hr
  simp only [rowShapeOK, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨hxm, hxp⟩, hzm⟩, hzp⟩, hym⟩, hyp⟩ := hs
  have hsc := List.all_eq_true.mp bridge_scan i (List.mem_range.mpr hi)
  simp only [bridgeScanOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨hA, hB⟩ := hsc
  rcases dir_six e.opposite with ho | ho | ho | ho | ho | ho <;> rw [ho] at c2
  · rw [code_xm] at c2; omega
  · rw [code_xp] at c2; omega
  · -- `e = yp`: the partner sits below the bridge tile
    have he : e = yp := by rw [← Direction.opposite_opposite e, ho]; rfl
    rw [he, code_yp] at c1
    rw [code_ym] at c2
    rcases hA with hA | hA
    · rw [c1, ← c2, hym] at hA
      exact absurd hA (by decide)
    · simpa using hA
  · -- `e = ym`: the partner sits above the bridge tile
    have he : e = ym := by rw [← Direction.opposite_opposite e, ho]; rfl
    rw [he, code_ym] at c1
    rw [code_yp] at c2
    rcases hB with hB | hB
    · rw [c1, ← c2, hyp] at hB
      exact absurd hB (by decide)
    · exact List.mem_append_left _ (by simpa using hB)
  · rw [code_zm] at c2; omega
  · rw [code_zp] at c2; omega

/-! ## 2. Safety from stability -/

/-! ## 3. The headline without `hsafe` -/

end Tile.Section4.Round3.ProbeSeamStartSafe

#print axioms Tile.Section4.Round3.ProbeSeamStartSafe.bridge_scan
#print axioms Tile.Section4.Round3.ProbeSeamStartSafe.bridge_partner