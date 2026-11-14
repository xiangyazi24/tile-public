/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTdnChain
public import Tile.Section4.Round3.Q6serChainMaterial
public import Tile.Section4.Round3.Q6serGenEven.Templates
public import Tile.Section4.Round3.R5ServiceInstallLayout
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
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
import all Tile.Section4.Round3.Q6serGenEven.Templates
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
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Nat.Bits
import all Mathlib.Order.CompleteBooleanAlgebra
import all Init.Data.Int.DivMod.Basic
import all Mathlib.Order.Disjoint
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Order.SetNotation
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Order.BoundedOrder.Basic
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Set.Operations
import all Init.Classical
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Order.Heyting.Basic
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Mathlib.Order.BooleanAlgebra.Basic
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Order.Notation
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Order.BooleanAlgebra.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Order.BooleanAlgebra.Set
import all Mathlib.Order.CompleteLattice.Defs
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# The TDN_12 / Q6SER seam, per delivery (BOARD I2, the source analysis §4.1)

All statements are in the **consumer frame** of `PassDriverTdnKPass.cAt_consumer`
(= the normalized Q6SER frame of `Tdn12Q6serJoin`, gate `(-1,1,0)`, first LU
`(-1,1,1)`): the final TDN pass over the row `b :: w` (`n = |w|`) sits at base
`consumerBase n = (32 n, -17, 7)`, its template cell `c` at slot `k` lands on
`(c.x - 32 k + 32 n, c.y - 17, c.z + 7)`; Q6SER column `j` (reading bit `j` of
the same row) places geometry cell `q` at `cp j q = (32 j + q.x, q.y, q.z)`.  So
the TDN station at slot `k` writes the input of Q6SER column `n - k`, and both
read the same bit.  The TDN slots of the pieces are `PassDriverTdnKSep.slotOK`
(stations `0..n`, prefix and east segment `0`, west segments `1..n`, head
`n`); `PassDriverTdnChain.placed_kind` proves every placement of the real pass
is such a cell.

## Results

* `seam_frame` (**all `n`, all words**): a TDN cell of parity `p` never equals
  a cell of the Q6SER of parity `!p` (`qGeo (!p)`, `true` = odd, i.e. TDN `o`
  feeds the even Q6SER and TDN `e` the odd one), when the Q6SER station of the
  column the TDN station writes reads the same bit.  One kernel check
  (`seamOK`) over both parities, six pieces, seven geometries; the column
  difference is `(q.x - c.x) / 32`, so no case split on `n`.
* `static_seam_fails`: without the bit coupling it is false, for both parity
  pairings and every `n`: the TDN station copying bit `1` at slot `n` writes
  `(2,0,0)` of column `0`, which geometry `0` (a Q6SER station reading bit `0`)
  also writes.  So the TDN_12 cells of both bits and the Q6SER cells of both
  bits can not be split into two static owners; the seam is per delivery
  (edge, stamp, word), not per chain or per parity.
* `tdn_e_odd_q6ser_disjoint`: the real schedules.  The placements of the real
  pass `TDN.(j+1)` at parity `e` (`fullSched`, consumer base) and of the real odd
  Q6SER row (`Q6serChainMaterial.qSchedule`) over the same word never share a
  position.  The even Q6SER after TDN `o` is covered at the template level by
  `seam_frame`; its schedule-level link (`PassDriverQ6serEven` geometry) is not
  written here.
* `seam_paired`, `concrete_cert`: the delivery and intake footprints placed at
  one input edge by the receiver placement (`recvCell`, the formula of
  `R5LaneR5.laneCell`) are disjoint when paired; this is the inhabitant of
  `R5DeliverySeam.CrossRecvCert` for the concrete templates at one input edge.
  The footprints are nonempty (`reader_mem_intake`).

## What is not claimed

* Different input edges (`R5DeliverySeam.SeamGeometry.Paired` is vacuous
  there): the strip-to-edge theorem (the source analysis §3.1) is not proved here;
  `concrete_cert` fixes one edge.
* The footprints are the final TDN pass and the Q6SER row only; earlier TDN
  passes are deeper than the Q6SER band by `transit_depth_le`, the shallow
  receiver descendants (R1, DOWN, Q6RET, Q6SEAL) are not included.
* The intake footprint is a superset of the real Q6SER row: every geometry
  whose bit is the read bit, not the one the Q6SER state selects.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ServiceSeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.PassDriverTdnKPass
open Tile.Section4.Round3.PassDriverTdnKSep
open Tile.Section4.Round3.PassDriverTdnChain
open Tile.Section4.Round3.PassDriverChain (cp)
open Tile.Section4.Round3.ProbeRowReset (posCell)
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.ATAM.R5Service (Edge)

/-! ## 1. Q6SER geometries by parity -/

/-- The station geometry `g` of the Q6SER of parity `odd` (`true`: `Q6serGen`,
`false`: `Q6serGenEven`), as lattice triples. -/
def qGeo (odd : Bool) (g : ℕ) : List Cell :=
  (if odd then Q6serGen.qgeom g else Q6serGenEven.qgeom g).map posCell

/-- The bit a geometry reads: `1, 2, 6` read `1`, the others `0`. -/
def geoBit (g : ℕ) : Bool := g == 1 || g == 2 || g == 6

/-- **Odd Q6SER**: a station's geometry is one of the seven and reads its bit. -/
theorem geo_odd (s : Q6serGen.QState) : ∀ b,
    Q6serGen.qgeoOf s b < 7 ∧ geoBit (Q6serGen.qgeoOf s b) = b := by
  cases s <;> intro b <;> cases b <;> decide

/-- **Even Q6SER**: a station's geometry is one of the seven and reads its bit. -/
theorem geo_even (s : Q6serGen.QState) : ∀ b,
    Q6serGenEven.qgeoOf s b < 7 ∧ geoBit (Q6serGenEven.qgeoOf s b) = b := by
  cases s <;> intro b <;> cases b <;> decide

/-- Geometry extents used by the check: `y ≥ -1`. -/
def qLowOK : Bool :=
  [false, true].all fun odd => (List.range 7).all fun g =>
    (qGeo odd g).all fun q => decide (-1 ≤ q.2.1)

theorem qLowOK_true : qLowOK = true := by
  decide +kernel

theorem qGeo_low (odd : Bool) {g : ℕ} (hg : g < 7) {q : Cell} (hq : q ∈ qGeo odd g) :
    -1 ≤ q.2.1 := by
  have h := qLowOK_true
  simp only [qLowOK, List.all_eq_true, decide_eq_true_eq] at h
  exact h odd (by cases odd <;> simp) g (List.mem_range.mpr hg) q hq

/-- Every geometry contains the first LU `(-1,1,1)`. -/
theorem lu_mem (odd : Bool) {g : ℕ} (hg : g < 7) : ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) ∈ qGeo odd g := by
  have h : ([false, true].all fun odd => (List.range 7).all fun g =>
      decide (((-1 : ℤ), (1 : ℤ), (1 : ℤ)) ∈ qGeo odd g)) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h odd (by cases odd <;> simp) g (List.mem_range.mpr hg)

/-! ## 2. The frame check -/

/-- The column differences `Δ = (n - k) - j` a TDN piece at slot `k` and a
Q6SER column `j ≤ n` can have, with the bit coupling at `Δ = 0`. -/
def canMeet (κ : Kind) (g : ℕ) (Δ : ℤ) : Bool :=
  (match κ with
    | .pre => decide (0 ≤ Δ)
    | .segE => decide (0 ≤ Δ)
    | .head => decide (Δ ≤ 0)
    | _ => true) &&
  (match κ with
    | .st b => Δ != 0 || geoBit g == b
    | _ => true)

theorem canMeet_sound (n k j : ℕ) (κ : Kind) (g : ℕ) (hk : slotOK n k κ) (hj : j ≤ n)
    (hbit : ∀ b, κ = .st b → k + j = n → geoBit g = b) :
    canMeet κ g ((n : ℤ) - k - j) = true := by
  cases κ with
  | st b =>
      simp only [canMeet, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      by_cases h : k + j = n
      · right; exact hbit b rfl h
      · left; omega
  | pre => simp only [slotOK] at hk; simp only [canMeet, Bool.and_true, decide_eq_true_eq]; omega
  | segE => simp only [slotOK] at hk; simp only [canMeet, Bool.and_true, decide_eq_true_eq]; omega
  | segW => simp [canMeet]
  | head => simp only [slotOK] at hk; simp only [canMeet, Bool.and_true, decide_eq_true_eq]; omega

/-- A TDN cell `c` (`y ≥ 16`) and a Q6SER cell `q` (`y ≤ 8`) that could meet:
same `y - 17`, `z + 7`, `x` difference a multiple of 32 with an admissible
column difference. -/
def pairHit (κ : Kind) (g : ℕ) (c q : Cell) : Bool :=
  decide (q.2.1 = c.2.1 - 17 ∧ q.2.2 = c.2.2 + 7) &&
    (decide ((q.1 - c.1) % 32 = 0) && canMeet κ g ((q.1 - c.1) / 32))

/-- **The finite check**: for both parities, every piece and every geometry,
no admissible pair of template cells meets. -/
def seamOK : Bool :=
  [false, true].all fun p => kinds.all fun κ => (List.range 7).all fun g =>
    ((kCells p κ).filter fun c => decide (16 ≤ c.2.1)).all fun c =>
      ((qGeo (!p) g).filter fun q => decide (q.2.1 ≤ 8)).all fun q => !pairHit κ g c q

theorem seamOK_true : seamOK = true := by
  decide +kernel

/-- The consumer-frame coordinates of a TDN cell. -/
theorem cAt_consumer_coords (n k : ℕ) (c : Cell) :
    cAt (consumerBase n) (slot c k) 0 = c.1 - 32 * (k : ℤ) + 32 * (n : ℤ) ∧
    cAt (consumerBase n) (slot c k) 1 = c.2.1 - 17 ∧
    cAt (consumerBase n) (slot c k) 2 = c.2.2 + 7 := by
  rw [cAt_consumer]
  simp [pos]

theorem cp_coords (j : ℤ) (q : Cell) :
    cp j q 0 = 32 * j + q.1 ∧ cp j q 1 = q.2.1 ∧ cp j q 2 = q.2.2 := by
  simp [cp, PassDriverChain.cellPos, PassDriverChain.addCell, PassDriverChain.col,
    Tile.Checker.TreeStock.pos]

/-- **The seam in the consumer frame, per delivery** (all `n`, all words): a
TDN cell of parity `p` at slot `k` and a cell of the Q6SER of parity `!p` at
column `j ≤ n` differ, when the station at slot `k` and the station at column
`j = n - k` read the same bit. -/
theorem seam_frame (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) (n k : ℕ)
    (hk : slotOK n k κ) {g : ℕ} (hg : g < 7) {q : Cell} (hq : q ∈ qGeo (!p) g) (j : ℕ)
    (hj : j ≤ n) (hbit : ∀ b, κ = .st b → k + j = n → geoBit g = b)
    (heq : cAt (consumerBase n) (slot c k) = cp j q) : False := by
  obtain ⟨hx0, hy0, hz0⟩ := cAt_consumer_coords n k c
  obtain ⟨hx1, hy1, hz1⟩ := cp_coords j q
  have hx : c.1 - 32 * (k : ℤ) + 32 * (n : ℤ) = 32 * (j : ℤ) + q.1 := by
    rw [← hx0, ← hx1, heq]
  have hy : c.2.1 - 17 = q.2.1 := by rw [← hy0, ← hy1, heq]
  have hz : c.2.2 + 7 = q.2.2 := by rw [← hz0, ← hz1, heq]
  obtain ⟨-, -, -, hcy⟩ := kCells_bounds p κ hc
  have hqy := qGeo_low (!p) hg hq
  have hcan := canMeet_sound n k j κ g hk hj hbit
  have hΔ : (q.1 - c.1) / 32 = (n : ℤ) - k - j := by omega
  have hm : (q.1 - c.1) % 32 = 0 := by omega
  have h := seamOK_true
  simp only [seamOK, List.all_eq_true, List.mem_filter, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  have h1 := h p (by cases p <;> simp) κ (mem_kinds κ) g (List.mem_range.mpr hg) c
    ⟨hc, by omega⟩ q ⟨hq, by omega⟩
  simp only [pairHit, hΔ, hcan, hm, Bool.and_true, decide_true,
    decide_eq_false_iff_not] at h1
  exact h1 ⟨by omega, by omega⟩

/-- **The static seam fails** (both parity pairings, every `n`): the TDN
station copying bit `1` at slot `n` and the Q6SER station reading bit `0` at
column `0` (geometry `0`) both write `(2,0,0)`. -/
theorem static_seam_fails (p : Bool) (n : ℕ) :
    ((2 : ℤ), (17 : ℤ), (-7 : ℤ)) ∈ kCells p (.st true) ∧
    ((2 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ qGeo (!p) 0 ∧ geoBit 0 = false ∧
    cAt (consumerBase n) (slot ((2 : ℤ), (17 : ℤ), (-7 : ℤ)) n) =
      cp 0 ((2 : ℤ), (0 : ℤ), (0 : ℤ)) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · have h : ([false, true].all fun p =>
        decide (((2 : ℤ), (17 : ℤ), (-7 : ℤ)) ∈ kCells p (.st true))) = true := by
      decide +kernel
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h p (by cases p <;> simp)
  · have h : ([false, true].all fun p =>
        decide (((2 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ qGeo (!p) 0)) = true := by
      decide +kernel
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h p (by cases p <;> simp)
  · rw [cAt_consumer]
    funext i
    fin_cases i <;> simp [cp, PassDriverChain.cellPos, PassDriverChain.addCell,
      PassDriverChain.col, pos, Tile.Checker.TreeStock.pos]

/-! ## 2'. The static seam: only the read guards are shared -/

/-- The column differences a TDN piece and a Q6SER column can have, without
the bit coupling. -/
def slotMeet (κ : Kind) (Δ : ℤ) : Bool :=
  match κ with
    | .pre => decide (0 ≤ Δ)
    | .segE => decide (0 ≤ Δ)
    | .head => decide (Δ ≤ 0)
    | _ => true

theorem slotMeet_sound (n k j : ℕ) (κ : Kind) (hk : slotOK n k κ) (hj : j ≤ n) :
    slotMeet κ ((n : ℤ) - k - j) = true := by
  cases κ <;> simp only [slotOK] at hk <;> simp [slotMeet] <;> omega

/-- The two read-guard alternatives of a Q6SER column. -/
def isGuard (q : Cell) : Bool :=
  decide (q = ((2 : ℤ), (0 : ℤ), (0 : ℤ))) || decide (q = ((2 : ℤ), (2 : ℤ), (0 : ℤ)))

/-- **The finite check without the bit**: for both pairings, every admissible
meeting of a TDN cell and a Q6SER cell is at a read guard. -/
def staticOK : Bool :=
  [false, true].all fun p => kinds.all fun κ => (List.range 7).all fun g =>
    ((kCells p κ).filter fun c => decide (16 ≤ c.2.1)).all fun c =>
      ((qGeo (!p) g).filter fun q => decide (q.2.1 ≤ 8)).all fun q =>
        !(decide (q.2.1 = c.2.1 - 17 ∧ q.2.2 = c.2.2 + 7) &&
          (decide ((q.1 - c.1) % 32 = 0) && slotMeet κ ((q.1 - c.1) / 32))) || isGuard q

theorem staticOK_true : staticOK = true := by
  decide +kernel

/-- **Static seam, exact exceptions** (all `n`, all words, both bits): a TDN cell
of parity `p` and a cell of the Q6SER of parity `!p` coincide only at a read
guard `(2,0,0)` or `(2,2,0)` of a Q6SER column.  With `static_seam_fails`, the
read guards are exactly the cells a word-independent partition can not split:
the TDN station copying bit `b` writes guard `b` of its column, the Q6SER
station reading bit `!b` routes through it.  This holds for each parity pairing
separately, so fixing the intake parity does not remove it. -/
theorem seam_static_guards (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) (n k : ℕ)
    (hk : slotOK n k κ) {g : ℕ} (hg : g < 7) {q : Cell} (hq : q ∈ qGeo (!p) g) (j : ℕ)
    (hj : j ≤ n) (heq : cAt (consumerBase n) (slot c k) = cp j q) :
    q = ((2 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ q = ((2 : ℤ), (2 : ℤ), (0 : ℤ)) := by
  obtain ⟨hx0, hy0, hz0⟩ := cAt_consumer_coords n k c
  obtain ⟨hx1, hy1, hz1⟩ := cp_coords j q
  have hx : c.1 - 32 * (k : ℤ) + 32 * (n : ℤ) = 32 * (j : ℤ) + q.1 := by
    rw [← hx0, ← hx1, heq]
  have hy : c.2.1 - 17 = q.2.1 := by rw [← hy0, ← hy1, heq]
  have hz : c.2.2 + 7 = q.2.2 := by rw [← hz0, ← hz1, heq]
  obtain ⟨-, -, -, hcy⟩ := kCells_bounds p κ hc
  have hqy := qGeo_low (!p) hg hq
  have hslot := slotMeet_sound n k j κ hk hj
  have hΔ : (q.1 - c.1) / 32 = (n : ℤ) - k - j := by omega
  have hm : (q.1 - c.1) % 32 = 0 := by omega
  have h := staticOK_true
  simp only [staticOK, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at h
  have h1 := h p (by cases p <;> simp) κ (mem_kinds κ) g (List.mem_range.mpr hg) c
    ⟨hc, by omega⟩ q ⟨hq, by omega⟩
  simp only [hΔ, hslot, hm, decide_true, Bool.and_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, isGuard, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd ⟨by omega, by omega⟩ h1
  · exact h1

/-! ## 3. Stations read the bit at their column -/

/-- A station with unread suffix of length `m` reads bit `|l| - 1 - m` of the row. -/
theorem station_bit {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb) (s : D.State)
    (l : List Bool) (t : D.State × Bool × List Bool) (ht : t ∈ D.stations s l) :
    l.getD (l.length - 1 - t.2.2.length) false = t.2.1 := by
  obtain ⟨pre, hpre⟩ := D.mem_stations s l t ht
  subst hpre
  have : (pre ++ t.2.1 :: t.2.2).length - 1 - t.2.2.length = pre.length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

/-- The bit a TDN piece at slot `k` of row `b :: w` copies (`BitAt`) is bit
`|w| - k` of the row. -/
theorem bitAt_getD {b : Bool} {w : List Bool} {k : ℕ} {c : Bool} (h : BitAt b w k c) :
    (b :: w).getD (w.length - k) false = c := by
  obtain ⟨t, ht, hk, rfl⟩ := h
  have := station_bit _ () (b :: w) t ht
  simp only [List.length_cons, Nat.add_sub_cancel] at this
  rw [← hk]
  exact this

/-! ## 4. The real schedules: `TDN_12` at `e` and the odd Q6SER -/

/-- **The real `TDN.(j+1)` pass at parity `e` in the consumer frame and the real
odd Q6SER row over the same word share no position** (every word, every
length).  `C + 2` is the Q6SER row length (`Tdn12Q6serJoin.entryMove_eq`). -/
theorem tdn_e_odd_q6ser_disjoint {S : System 3 PassDriverTDNPieceGenerated.Label}
    {S' : System 3 Q6serGen.Label} (j : Fin 12) (C : ℕ) (b : Bool) (w : List Bool)
    (hlen : w.length = C + 1) {pl : S.Placement}
    (hpl : pl ∈ fullSched j S false b w (consumerBase w.length)) {pl' : S'.Placement}
    (hpl' : pl' ∈ Q6serChainMaterial.qSchedule S' C (b :: w)) :
    pl.position ≠ pl'.position := by
  intro heq
  obtain ⟨κ, k, c, hc, ⟨hk, hbitAt⟩, hpos⟩ := placed_kind hpl
  obtain ⟨t, ht, q, hq, hpos'⟩ := Q6serChainMaterial.qSchedule_geometry hpl'
  have hlt := PassDriverQ6ser.q6serDriver.stations_length_lt _ _ t ht
  obtain ⟨hg, hgb⟩ := geo_odd t.1 t.2.1
  have hcol : ((C : ℤ) + 1 - t.2.2.length) = ((C + 1 - t.2.2.length : ℕ) : ℤ) := by
    simp only [List.length_cons] at hlt
    omega
  rw [hcol] at hpos'
  refine seam_frame false κ hc w.length k hk hg (q := q) ?_ (C + 1 - t.2.2.length) (by omega)
    ?_ (by rw [← hpos, ← hpos', heq])
  · simpa [qGeo, Q6serChainMaterial.qgCells] using hq
  · intro b' hκ hkj
    have hbit' := bitAt_getD (hbitAt b' hκ)
    have hq6 := station_bit _ _ (b :: w) t ht
    simp only [List.length_cons, Nat.add_sub_cancel] at hq6
    rw [hgb, ← hq6, ← hbit']
    congr 1
    omega

/-! ## 5. The paired footprints at one input edge -/

/-- The receiver placement of a consumer-frame position at the input of edge
`e` (the formula of `R5LaneR5.laneCell`). -/
def recvCell (n : ℕ) (e : Edge) (x : Position 3) : Position 3 :=
  RetentionR5Commit.at_ n (slice.embed (destination e))
    (rotSide e.2 (gX n + x 0 + 1, gY n + x 1 - 1, x 2))

theorem rotSide_injective (s : Tile.ATAM.R5Service.Side) : Function.Injective (rotSide s) := by
  intro a a' h
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := a'
  fin_cases s <;> simp [rotSide] at h <;> ext <;> simp <;> omega

theorem recvCell_injective (n : ℕ) (e : Edge) : Function.Injective (recvCell n e) := by
  intro x x' h
  have h' : ∀ i, RetentionR5Commit.at_ n (slice.embed (destination e))
      (rotSide e.2 (gX n + x 0 + 1, gY n + x 1 - 1, x 2)) i =
      RetentionR5Commit.at_ n (slice.embed (destination e))
      (rotSide e.2 (gX n + x' 0 + 1, gY n + x' 1 - 1, x' 2)) i := fun i => congrFun h i
  have hv : rotSide e.2 (gX n + x 0 + 1, gY n + x 1 - 1, x 2) =
      rotSide e.2 (gX n + x' 0 + 1, gY n + x' 1 - 1, x' 2) := by
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    simp only [RetentionR5Commit.at_, RetentionR5Home.vec, add_right_inj] at h0 h1 h2
    ext
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hv' := rotSide_injective e.2 hv
  simp only [Prod.mk.injEq, add_left_inj, sub_left_inj] at hv'
  obtain ⟨h0, h1, h2⟩ := hv'
  funext i
  fin_cases i
  · exact (add_left_cancel h0)
  · exact (add_left_cancel h1)
  · exact h2

/-- **The landing footprint** of a delivery of word `v` whose final TDN pass has
parity `p`, at the input of `e`. -/
def landCells (n : ℕ) (e : Edge) (p : Bool) (v : List Bool) : Set (Position 3) :=
  {y | ∃ b w, v = b :: w ∧ ∃ κ k c, c ∈ kCells p κ ∧ PieceAt b w κ k ∧
    y = recvCell n e (cAt (consumerBase w.length) (slot c k))}

/-- **The intake footprint** (superset of the real row) of the Q6SER of parity
`odd` reading word `v` at the input of `e`. -/
def intakeCells (n : ℕ) (e : Edge) (odd : Bool) (v : List Bool) : Set (Position 3) :=
  {y | ∃ j < v.length, ∃ g < 7, geoBit g = v.getD j false ∧ ∃ q ∈ qGeo odd g,
    y = recvCell n e (cp j q)}

/-- **Paired footprints are disjoint** (every word, every length, every edge). -/
theorem seam_paired (n : ℕ) (e : Edge) (p : Bool) (v : List Bool) :
    Disjoint (landCells n e p v) (intakeCells n e (!p) v) := by
  rw [Set.disjoint_left]
  rintro y ⟨b, w, rfl, κ, k, c, hc, ⟨hk, hbitAt⟩, rfl⟩ ⟨j, hj, g, hg, hgb, q, hq, hy⟩
  have heq := recvCell_injective n e hy
  simp only [List.length_cons] at hj
  refine seam_frame p κ hc w.length k hk hg hq j (by omega) ?_ heq
  intro b' hκ hkj
  rw [hgb, ← bitAt_getD (hbitAt b' hκ)]
  congr 1
  omega

/-- The first LU of the intake is in its footprint (nonempty footprints). -/
theorem reader_mem_intake (n : ℕ) (e : Edge) (odd : Bool) (b : Bool) (w : List Bool) :
    recvCell n e (cp 0 ((-1 : ℤ), (1 : ℤ), (1 : ℤ))) ∈ intakeCells n e odd (b :: w) := by
  refine ⟨0, by simp, if b then 1 else 0, by cases b <;> decide, by cases b <;> rfl,
    ((-1 : ℤ), (1 : ℤ), (1 : ℤ)), lu_mem odd (by cases b <;> decide), rfl⟩

/-! ## The handoff interface of an edge (the source analysis, option 2')

The static partition that `seam_static_guards` permits: carve the read guards
of every Q6SER column out of both macroblocks and give them to a third static
owner, the handoff interface of the edge (`PassService.SpatialOwner.handoff`).
The delivered bit then chooses the logical actor at a guard, never its owner. -/

/-- **The handoff cells of edge `e`** for words of length `L`: the two read
guards `(2,0,0)`, `(2,2,0)` of every Q6SER column `j < L`, in the receiver's
frame. -/
def guardCells (n : ℕ) (e : Edge) (L : ℕ) : Set (Position 3) :=
  {y | ∃ j < L, ∃ q, isGuard q = true ∧ y = recvCell n e (cp j q)}

/-- **Landing and intake footprints meet only at handoff cells**, for any two
words of the same length and either parity pairing (`seam_static_guards`, no
bit hypothesis).  So the macroblock footprints with `guardCells` removed are
disjoint for every word, statically. -/
theorem land_intake_guard (n : ℕ) (e : Edge) (p : Bool) {v v' : List Bool}
    (hlen : v'.length = v.length) {y : Position 3}
    (h1 : y ∈ landCells n e p v) (h2 : y ∈ intakeCells n e (!p) v') :
    y ∈ guardCells n e v.length := by
  obtain ⟨b, w, rfl, κ, k, c, hc, ⟨hk, -⟩, rfl⟩ := h1
  obtain ⟨j, hj, g, hg, -, q, hq, hy⟩ := h2
  have heq := recvCell_injective n e hy
  simp only [List.length_cons] at hlen
  have hq' := seam_static_guards p κ hc w.length k hk hg hq j (by omega) heq
  refine ⟨j, by simp only [List.length_cons]; omega, q, ?_, hy⟩
  rcases hq' with rfl | rfl <;> decide

end Tile.Section4.Round3.R5ServiceSeam

#print axioms Tile.Section4.Round3.R5ServiceSeam.geo_odd
#print axioms Tile.Section4.Round3.R5ServiceSeam.geo_even
#print axioms Tile.Section4.Round3.R5ServiceSeam.seamOK_true
#print axioms Tile.Section4.Round3.R5ServiceSeam.seam_frame
#print axioms Tile.Section4.Round3.R5ServiceSeam.static_seam_fails
#print axioms Tile.Section4.Round3.R5ServiceSeam.staticOK_true
#print axioms Tile.Section4.Round3.R5ServiceSeam.seam_static_guards
#print axioms Tile.Section4.Round3.R5ServiceSeam.tdn_e_odd_q6ser_disjoint
#print axioms Tile.Section4.Round3.R5ServiceSeam.seam_paired
#print axioms Tile.Section4.Round3.R5ServiceSeam.reader_mem_intake
#print axioms Tile.Section4.Round3.R5ServiceSeam.land_intake_guard
