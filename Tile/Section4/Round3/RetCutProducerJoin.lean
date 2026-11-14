/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverReturn
public import Tile.Section4.Round3.PassDriverProbeReset
public import Tile.Section4.Round3.Q6serBackwriteProducer
public import Tile.ATAM.GadgetTransport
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

The ambient reader predicate follows `PassDriverReturn.blockers` literally:
`saNext` at the A anchors, `caCell` at the last A anchor, `sbNext` at the B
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

namespace Tile.Section4.Round3.RetCutProducerJoin

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriver (Driver)
open Tile.Section4.Round3.Q6serGen (Parity)
open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn

/-! ## The reader portion of the ambient blocker condition -/

/-- Occupancy of RET's four reader families in an ambient state, translated
by `v` from the RET frame. Indices use the source blocker lists: `saNext` at
`a_0, ..., a_(n-1)` and `sbNext` at `b_0, ..., b_(m-1)`. The claim is separate. -/
structure RetReadersAt {L : Type*} [DecidableEq L]
    (U : System 3 L) (X : U.State) (v : Position 3) (n m : ℕ) : Prop where
  /-- Probe guide occupancy at the anchors used by `blockersA`. -/
  saNext : ∀ i : ℕ, i < n →
    ¬ Configuration.Vacant X.1
      (Position.translate v (cellPos (addCell (aAnchor m i) PassDriverReturn.saNext)))
  /-- The A corner reader at `a_0`. -/
  ca : ¬ Configuration.Vacant X.1
    (Position.translate v (cellPos (addCell (aAnchor m 0) caCell)))
  /-- Reset mark occupancy at the anchors used by `blockersB`. -/
  sbNext : ∀ g : ℕ, g < m →
    ¬ Configuration.Vacant X.1
      (Position.translate v (cellPos (addCell (bAnchor g) PassDriverReturn.sbNext)))
  /-- The B corner reader at `b_0 = 0`. -/
  cb : ¬ Configuration.Vacant X.1 (Position.translate v (cellPos cbCell))

/-- A separate claim and the four reader families cover every cell in RET's
own blocker list. This is the translated ambient form of `RetCut.blocked`;
the proof only decomposes `blockersA/B` using `mem_famA/B`. -/
theorem blocked_of_claim_and_readers
    {L : Type*} [DecidableEq L] {U : System 3 L} {X : U.State}
    {v : Position 3} {n m : ℕ}
    (hclaim : ¬ Configuration.Vacant X.1
      (Position.translate v (cellPos (addCell (aAnchor m n) claimEntry.cell))))
    (hr : RetReadersAt U X v n m) :
    ∀ c ∈ blockers n m,
      ¬ Configuration.Vacant X.1 (Position.translate v (cellPos c)) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hclaim
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m [PassDriverReturn.saNext] c n).mp hc
        have ht' : t = PassDriverReturn.saNext := List.mem_singleton.mp ht
        subst t
        exact hr.saNext i hi
      · have hc' : c = addCell (aAnchor m 0) caCell := List.mem_singleton.mp hc
        subst c
        exact hr.ca
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨g, hg, t, ht, rfl⟩ := (mem_famB [PassDriverReturn.sbNext] c m).mp hc
      have ht' : t = PassDriverReturn.sbNext := List.mem_singleton.mp ht
      subst t
      exact hr.sbNext g hg
    · have hc' : c = cbCell := List.mem_singleton.mp hc
      subst c
      exact hr.cb

/-! ## Producer frames -/

/-- The probe row translation relative to the RET origin. A station with
index `j` then has x-coordinate `32 * (n - j)` in integer arithmetic; the
head station `n` lies on the y-axis of row `row`. -/
def probeRowV (v : Position 3) (n row : ℕ) : Position 3 :=
  Position.translate v (pos (32 * (n : ℤ)) (17 * (row : ℤ)) 0)

/-- The probe driver's pitch `(-32, 0, 0)` reverses station indices into RET
A-anchor indices. Integer subtraction makes this valid even when `j > n`. -/
theorem probe_station_origin_eq_aAnchor
    (v : Position 3) (p : Parity) (n row j : ℕ) :
    Position.translate (probeRowV v n row) ((PassDriverProbe.probeDriver p).origin j) =
      Position.translate v (cellPos (aAnchor row ((n : ℤ) - (j : ℤ)))) := by
  funext a
  fin_cases a <;>
    simp [probeRowV, Position.translate_apply, Driver.origin_apply,
      PassDriverProbe.probeDriver, Tile.Checker.TreeStock.pos, aAnchor, cellPos, pos] <;> ring

/-- The guide of station `n - i` is RET's `saNext` blocker at `a_i`.
The bound on `i` is the bound used by `famA m [saNext] n`. -/
theorem probe_guide_eq_ret_saNext
    (v : Position 3) (p : Parity) (n m i : ℕ) (hi : i < n) :
    Position.translate (probeRowV v n m)
        (Position.translate ((PassDriverProbe.probeDriver p).origin (n - i))
          ProbeGuideProducer.guideCell) =
      Position.translate v (cellPos (addCell (aAnchor m i) saNext)) := by
  funext a
  fin_cases a <;>
    simp [probeRowV, Position.translate_apply, Driver.origin_apply,
      PassDriverProbe.probeDriver, ProbeGuideProducer.guideCell, Tile.Checker.TreeStock.pos,
      aAnchor, addCell, saNext, cellPos, pos, Nat.cast_sub (Nat.le_of_lt hi)] <;> ring

/-- The first head mark in `PassDriverProbeReset.ResetWrites.marks`, written
after row `m - 1`, supplies `caCell` at `a_0` of row `m`. The positive-row
premise is necessary: the mark is at local y-coordinate 25, one pitch above 8. -/
theorem reset_markA_eq_ret_ca
    (v : Position 3) (p : Parity) (n m : ℕ) (hm : 1 ≤ m) :
    Position.translate (probeRowV v n (m - 1))
        (Position.translate ((PassDriverProbe.probeDriver p).origin n)
          (Tile.Checker.TreeStock.pos (-1) 25 4)) =
      Position.translate v (cellPos (addCell (aAnchor m 0) caCell)) := by
  funext a
  fin_cases a <;>
    simp [probeRowV, Position.translate_apply, Driver.origin_apply,
      PassDriverProbe.probeDriver, Tile.Checker.TreeStock.pos, aAnchor, addCell, caCell,
      cellPos, pos, Nat.cast_sub hm] <;> ring

/-- The second head mark in `PassDriverProbeReset.ResetWrites.marks`, written
after row `g`, is exactly the `sbNext` blocker at `b_g` in `blockersB`. -/
theorem reset_markB_eq_ret_sbNext
    (v : Position 3) (p : Parity) (n g : ℕ) :
    Position.translate (probeRowV v n g)
        (Position.translate ((PassDriverProbe.probeDriver p).origin n)
          (Tile.Checker.TreeStock.pos (-1) 21 (-1))) =
      Position.translate v (cellPos (addCell (bAnchor g) sbNext)) := by
  funext a
  fin_cases a <;>
    simp [probeRowV, Position.translate_apply, Driver.origin_apply,
      PassDriverProbe.probeDriver, Tile.Checker.TreeStock.pos, bAnchor, addCell, sbNext,
      cellPos, pos] <;> ring

/-- The Q6SER backwrite at local `(-96, 20, -15)` supplies RET's `cbCell`
provided the trigger station lands at RET offset `(96, -17, 14)`. This
explicit cross-stage premise must come from the actual trigger placement. -/
theorem q6_backwrite_eq_ret_cb
    (vRet vQ : Position 3) (r : List Bool)
    (horigin : Position.translate vQ (PassDriverQ6ser.q6serDriver.origin r.length) =
      Position.translate vRet (pos 96 (-17) 14)) :
    Position.translate vQ
        (Position.translate (PassDriverQ6ser.q6serDriver.origin r.length)
          Q6serBackwriteProducer.backwriteCell) =
      Position.translate vRet (cellPos cbCell) := by
  calc
    _ = Position.translate
        (Position.translate vQ (PassDriverQ6ser.q6serDriver.origin r.length))
        Q6serBackwriteProducer.backwriteCell := by
      funext a
      simp only [Position.translate_apply]
      ring
    _ = Position.translate (Position.translate vRet (pos 96 (-17) 14))
        Q6serBackwriteProducer.backwriteCell := by rw [horigin]
    _ = _ := by
      funext a
      fin_cases a <;>
        simp [Position.translate_apply, Q6serBackwriteProducer.backwriteCell,
          Tile.Checker.TreeStock.pos, cellPos, cbCell, pos] <;> ring

/-! ## Reading the endpoint inclusion returned by gadget landing -/

/-- A tile at a gadget endpoint remains present, with its relabeled tile and
translated position, in any ambient endpoint containing the landed endpoint.
`hsub` is exactly the final conjunct returned by `System.PlacementRun.land`;
no relation between the source and ambient inventories is added here. -/
theorem occupied_of_landed_endpoint
    {d : ℕ} {LabelA LabelB : Type*} [DecidableEq LabelA] [DecidableEq LabelB]
    {S : System d LabelA} {T U : System d LabelB}
    (rho : SystemRelabeling S T) (v : Position d)
    {finish : S.State} {ambientFinish : U.State}
    (hsub : Configuration.IsSubconfiguration
      (Configuration.translate v (rho.relabelState finish).1) ambientFinish.1)
    {q : Position d} {t : TileType d (GluePort LabelA)}
    (hq : finish.1 q = some t) :
    ambientFinish.1 (Position.translate v q) = some (rho.relabelTile t) := by
  apply hsub
  rw [Configuration.translate_apply, SystemRelabeling.relabelState_val]
  exact rho.relabelAssembly_apply_some hq

end Tile.Section4.Round3.RetCutProducerJoin

#print axioms Tile.Section4.Round3.RetCutProducerJoin.blocked_of_claim_and_readers
#print axioms Tile.Section4.Round3.RetCutProducerJoin.probe_station_origin_eq_aAnchor
#print axioms Tile.Section4.Round3.RetCutProducerJoin.probe_guide_eq_ret_saNext
#print axioms Tile.Section4.Round3.RetCutProducerJoin.reset_markA_eq_ret_ca
#print axioms Tile.Section4.Round3.RetCutProducerJoin.reset_markB_eq_ret_sbNext
#print axioms Tile.Section4.Round3.RetCutProducerJoin.q6_backwrite_eq_ret_cb
#print axioms Tile.Section4.Round3.RetCutProducerJoin.occupied_of_landed_endpoint
