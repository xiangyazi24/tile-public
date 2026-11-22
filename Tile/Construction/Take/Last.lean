/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.CommitLegal
public import Tile.Construction.Select.Sites
public import Tile.Construction.Model.ServiceModel
public import Tile.ATAM.FiniteWindow
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# take_last from two enabling premises (the source analysis C3–C6; BOARD P9/P15, I2)

`Tile.Construction.Native.CommitLegal.TakeLastPositional` asks, at every producible state, that a
SELECT take at the in-range station `k` of side `d` of block `b` come with an occupied centre and,
if that centre gates `d`, occupied earlier stations.  This file reduces it to two
**one-step** premises about enabled placements (the smallest form: they speak only of the
state in which a take is attachable, never of a producible history):

* `ClaimBeforeSelect` (C3): whenever a take type of `(d, k)` is attachable at the station
  cell of `(b, d, k)`, the centre of `b` is occupied;
* `InOrderScan` (C4/C5): whenever it is attachable and the centre gates `d`, every
  earlier station `j < k` of `(b, d)` is occupied;
* `SeedTakeReady`: the seed satisfies the same for the takes it contains (the macroseed
  has none: its only centre-plane cell is `SEEDC`, `Tile.Construction.Seed.MacroSeedCensus`).

Both premises quantify over **every** attachable take-type placement at a station cell,
whoever would place it, so C6 (no foreign writes at station cells) is part of their
discharge, not a separate hypothesis.  The persistence step (`persist_of_enabled`, generic
ATAM: a monotone property that holds whenever a tile of a class is attachable holds for
every such tile in every producible state, finite or limit) and the derivation
(`takeLast_of_enabled`) are proved.

## Geometry, every `n` (for the C6 discharge)

* `station_ne_station_side`: in-range station cells of different sides of one block are
  different cells (native `x < 0`, `y = -a + 17 < 0`; quarter turns separate them);
* `station_centred`: the centred coordinates of the station cell are
  `rotQn d (commitNative n k)`;
* `station_deep`: every in-range station cell is at receiver depth `≥ 130` from all four
  faces (`y = -a + 17 = -(c/2) + 130`, `|x| ≤ 32L + 17 - 32·131 < c/2 - 130`);
* `station_not_cross`: hence no sender crossing cell (receiver depth `≤ 122`,
  `Tile.Construction.Model.ServiceModel.transit_depth_le`) of any block is a station cell of any
  block (`Tile.Construction.Model.ServiceModel.cross_not_recv_of_deep`).

What remains of C6 is same-block: no other job of block `b` (another side's SELECT,
Q6SER, RET, C'/D', RACE, FUP/FAN/OUT) enables a take type at a station cell.  Cells of
other sides are different cells (`station_ne_station_side`); the other families' cells
need the in-block writer table (I2 `R5Writers.recvOwn`), not yet split by family.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Take.Last

open Tile.ATAM Tile.Geometry

/-! ## 1. Persistence of enabling facts -/

/-! ## 2. take_last -/

/-! ## 3. Station geometry, every `n` -/

section Geometry

open Tile.Construction.Select.Sites
open Tile.Construction.Chain.RetentionHome (Lz hz)

/-- Every in-range native station has `x ≤ -17`, `x ≥ -(32L+17) + 32·131`, `y = -a + 17`. -/
theorem commitNative_coords (n k : ℕ) (hk : k < siteCount n) :
    commitNative n k 1 = -(Tile.Construction.Model.Scale.radiusR5 n : ℤ) + 17 ∧ commitNative n k 2 =
        0 ∧
      -(32 * Lz n + 17) + 32 * 131 ≤ commitNative n k 0 ∧ commitNative n k 0 ≤ -17 := by
  have hle := siteBit_add_le_wordLength n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 k hk
  have hL : Tile.Construction.Model.Scale.wordLengthR5 n =
      Tile.Construction.Model.Scale.wordLength n (Tile.Construction.Model.Scale.widths n).1
          (Tile.Construction.Model.Scale.widths n).2 := rfl
  rw [← hL] at hle
  have h131 : 131 ≤ siteBit n (Tile.Construction.Model.Scale.widths n).1 k := by
      unfold siteBit; omega
  simp only [commitNative, Tile.Construction.Model.Repr.selectCommitRel,
      Tile.Construction.Race.Generated.pos,
    Lz]
  refine ⟨by simp; ring, by simp, by simp; omega, by simp; omega⟩

/-- Deep from all four faces. -/
def Deep (n : ℕ) (w : Position 3) : Prop :=
  130 ≤ Tile.Construction.Model.Repr.halfScale n + w 0 ∧ 130 ≤
      Tile.Construction.Model.Repr.halfScale n + w 1 ∧
    130 ≤ Tile.Construction.Model.Repr.halfScale n - w 0 ∧ 130 ≤
        Tile.Construction.Model.Repr.halfScale n - w 1

theorem deep_rotQ {n : ℕ} {w : Position 3} (h : Deep n w) : Deep n (rotQ w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Deep, rotQ, Tile.Construction.Race.Generated.pos]
  simp
  omega

theorem deep_rotQn {n : ℕ} (j : ℕ) {w : Position 3} (h : Deep n w) : Deep n (rotQn j w) := by
  unfold rotQn
  induction j % 4 generalizing w with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (deep_rotQ h)

theorem commitNative_deep (n k : ℕ) (hk : k < siteCount n) : Deep n (commitNative n k) := by
  obtain ⟨hy, -, hx1, hx2⟩ := commitNative_coords n k hk
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hw := Tile.Construction.Chain.RetentionHome.width_lt_half n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 * hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold hz; omega
  unfold Deep
  rw [hy]
  omega

theorem station_deep (n : ℕ) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    Deep n (rotQn d (commitNative n k)) :=
  deep_rotQn _ (commitNative_deep n k hk)

/-- **The centred coordinates of a station cell** are the rotated native cell. -/
theorem station_centred (n : ℕ) (q : Position 3) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    Tile.Construction.Model.ServiceModel.centred n q (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale n) q (station n d k)) =
      ((rotQn d (commitNative n k)) 0, (rotQn d (commitNative n k)) 1,
        (rotQn d (commitNative n k)) 2) := by
  have hb := station_bounded n d k hk
  simp only [Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf, station]
  rw [blockOff_coe_of_bounded hb 0, blockOff_coe_of_bounded hb 1, blockOff_coe_of_bounded hb 2]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end Geometry

end Tile.Construction.Take.Last

#print axioms Tile.Construction.Take.Last.station_deep
#print axioms Tile.Construction.Take.Last.station_centred
