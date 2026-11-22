/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.WinnerReturnForced
public import Tile.Construction.Probe.Reset
public import Tile.Construction.Prefix.ReaderBackwriteProducer
public import Tile.ATAM.GadgetTransport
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
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Finset.Option
import all Mathlib.Tactic.NormNum.Result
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
# Reader occupancy and producer frames for the RET cut

The ambient reader predicate follows `Tile.Construction.Return.WinnerReturnForced.blockers`
literally: `saNext` at the A anchors, `caCell` at the last A anchor, `sbNext` at the B
anchors, and `cbCell` at the last B anchor. Adding the independently supplied
claim occupancy establishes the translated blocker condition.

The affine lemmas identify the cells written by PROBE6 guides, reset head
marks, and the Q6SER backwrite. The Q6SER trigger frame is an explicit premise;
it does not follow from the ordinary probe row frame. The transport helper
extracts occupancy from the endpoint inclusion returned by `PlacementRun.land`.
These interfaces do not establish a producer invariant, route vacancy, or an
exact enabled frontier, and therefore do not by themselves establish `RetCut`.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetCutProducerJoin

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Driver (Driver)
open Tile.Construction.Prefix.Q6serGen (Parity)
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced

/-! ## The reader portion of the ambient blocker condition -/

/-- Occupancy of RET's four reader families in an ambient state, translated
by `v` from the RET frame. Indices use the source blocker lists: `saNext` at
`a_0, ..., a_(n-1)` and `sbNext` at `b_0, ..., b_(m-1)`. The claim is separate. -/
structure RetReadersAt {L : Type*} [DecidableEq L]
    (U : System 3 L) (X : U.State) (v : Position 3) (n m : ℕ) : Prop where
  /-- Probe guide occupancy at the anchors used by `blockersA`. -/
  saNext : ∀ i : ℕ, i < n →
    ¬ Configuration.Vacant X.1
      (Position.translate v (cellPos (addCell (aAnchor m i)
          Tile.Construction.Return.WinnerReturnForced.saNext)))
  /-- The A corner reader at `a_0`. -/
  ca : ¬ Configuration.Vacant X.1
    (Position.translate v (cellPos (addCell (aAnchor m 0) caCell)))
  /-- Reset mark occupancy at the anchors used by `blockersB`. -/
  sbNext : ∀ g : ℕ, g < m →
    ¬ Configuration.Vacant X.1
      (Position.translate v (cellPos (addCell (bAnchor g)
          Tile.Construction.Return.WinnerReturnForced.sbNext)))
  /-- The B corner reader at `b_0 = 0`. -/
  cb : ¬ Configuration.Vacant X.1 (Position.translate v (cellPos cbCell))

/-! ## Producer frames -/

/-- The probe row translation relative to the RET origin. A station with
index `j` then has x-coordinate `32 * (n - j)` in integer arithmetic; the
head station `n` lies on the y-axis of row `row`. -/
def probeRowV (v : Position 3) (n row : ℕ) : Position 3 :=
  Position.translate v (pos (32 * (n : ℤ)) (17 * (row : ℤ)) 0)

/-- The Q6SER backwrite at local `(-96, 20, -15)` supplies RET's `cbCell`
provided the trigger station lands at RET offset `(96, -17, 14)`. This
explicit cross-stage premise must come from the actual trigger placement. -/
theorem q6_backwrite_eq_ret_cb
    (vRet vQ : Position 3) (r : List Bool)
    (horigin : Position.translate vQ (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin
        r.length) =
      Position.translate vRet (pos 96 (-17) 14)) :
    Position.translate vQ
        (Position.translate (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin r.length)
          Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell) =
      Position.translate vRet (cellPos cbCell) := by
  calc
    _ = Position.translate
        (Position.translate vQ (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin r.length))
        Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell := by
      funext a
      simp only [Position.translate_apply]
      ring
    _ = Position.translate (Position.translate vRet (pos 96 (-17) 14))
        Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell := by rw [horigin]
    _ = _ := by
      funext a
      fin_cases a <;>
        simp
            [Position.translate_apply,
            Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell,
          Tile.Checker.TreeStock.pos, cellPos, cbCell, pos] <;> ring

/-! ## Reading the endpoint inclusion returned by gadget landing -/

end Tile.Construction.Return.RetCutProducerJoin

#print axioms Tile.Construction.Return.RetCutProducerJoin.q6_backwrite_eq_ret_cb
