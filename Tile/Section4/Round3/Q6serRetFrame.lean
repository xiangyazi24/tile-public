/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6serTriggerRead
public import Tile.Section4.Round3.RetCutProducerJoin
public import Tile.Section4.Round3.ProbeRowTransport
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Finset.Image

@[expose] public section


/-!
# Q6SER BACKWRITE in the chain-anchored RET reader frame

The chain's Q6SER handoff fixes qFrame at column C+1. Its first probe station
fixes retBase at (32(C-M),17,-14). The existing word-length coupling makes
these two frames agree at the actual trigger suffix, so BACKWRITE occupies
retBase + cbCell without an assumed trigger-origin equality.

The RET horizontal parameter is the last probe station index M+1. Its vertical
parameter is val ds, the terminal probe row index; the chain width parameter M
must not be reused as that vertical parameter.

This supplies a reader producer in the chain's physical coordinates. The
separate connection to the race-selected RET frame remains open:

  raceOrigin = retBase C M - RaceRetUnion.handoffV (M+1) (val ds)
             = rowOffset C M ds (val ds) + (49,39,14).

No actual P6 race origin or terminal-probe-to-race bridge is constructed here.
The physical theorem in `Q6serBackwriteForced` retains the delivered-word grammar
and the full Q6SER entry PassCut in the stated offset frame. It starts at that same input state
and uses the same pinned stock. No claim about RET route vacancy, whole-machine
producibility, or a complete RetCut follows from this single reader producer.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serRetFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverQ6ser Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.Q6serTriggerWord Tile.Section4.Round3.Q6serTriggerRead
open Tile.Section4.Round3.Q6serBackwriteProducer
open Tile.Section4.Round3.ProbeRowFrame Tile.Section4.Round3.ProbeRowTransport
open Tile.Section4.Round3.RetCutProducerJoin

/-- The Q6SER row's last-station frame, fixed by the chain's first move. -/
def qFrame (C : ℕ) : Position 3 := pos (32 * ((C : ℤ) + 1)) 0 0

/-- The RET reader base supplied by the chain's first probe-station origin. -/
def retBase (C M : ℕ) : Position 3 := pos (32 * ((C : ℤ) - M)) 17 (-14)

/-- The last horizontal anchor index of a probe word, counted from zero. -/
def retN (ds : List Bool) : ℕ := (ProbeRowFrame.probeTail ds 0).length

/-- qFrame is the already certified Q6SER-to-chain handoff translation. -/
theorem qFrame_handoff (C : ℕ) :
    PassDriverChain.firstMove C =
      translateMove (qFrame C) (pos 31 2 0, PassDriverQ6ser.headTile) :=
  PassDriverChain.firstMove_eq_q6ser_exit C

/-- retBase is the actual first station of row zero, not a free RET alignment. -/
theorem retBase_first_probe_origin (C M : ℕ) (ds : List Bool) :
    Position.translate ((rowDriver C M ds 0).origin (ProbeRowFrame.probeTail ds 0).length)
      (rowOffset C M ds 0) = retBase C M := by
  simpa [retBase] using row_first_origin C M ds 0

/-- The row/chain coupling identifies RET's horizontal parameter as M+1. -/
theorem retN_of_coupling (M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) : retN ds = M + 1 :=
  tail_length_of_coupling M ds hlen 0

/-- The delivered trigger leaves two fewer unread bits than the chain width.
The suffix is the separator's remaining 100 plus the delivered probe tail. -/
theorem triggerSuffix_length_add_two (M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    (triggerSuffix ds).length + 2 = M := by
  have hM := (coupling_iff M ds).mp hlen
  rw [triggerSuffix_length]
  omega

/-- The trigger station in the physical Q6SER frame is exactly the offset
required by q6_backwrite_eq_ret_cb. No independent origin premise is used. -/
theorem trigger_origin_eq_ret_offset (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Position.translate (qFrame C) (q6serDriver.origin (triggerSuffix ds).length) =
      Position.translate (retBase C M) (pos 96 (-17) 14) := by
  have hr : ((triggerSuffix ds).length : ℤ) + 2 = (M : ℤ) := by
    exact_mod_cast triggerSuffix_length_add_two M ds hlen
  funext a
  fin_cases a <;>
    simp [qFrame, retBase, Position.translate_apply, Driver.origin_apply,
      q6serDriver, pos] <;> omega

/-- Every probe row uses the RET reader frame with horizontal parameter M+1.
The row number k is the vertical anchor parameter; at the terminal row it is
val ds. This identity consumes the actual rowOffset definition. -/
theorem rowOffset_eq_probeRowV (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) :
    rowOffset C M ds k = probeRowV (retBase C M) (M + 1) k := by
  rw [rowOffset_of_coupling C M ds hlen k]
  funext a
  fin_cases a <;>
    simp [probeRowV, retBase, Position.translate_apply, pos, PassDriverReturnGenerated.pos] <;> ring

/-- BACKWRITE's physical position is the B-corner reader in the chain frame.
This discharges the origin premise of the existing affine producer lemma. -/
theorem backwrite_eq_ret_cb (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Position.translate (qFrame C)
      (Position.translate (q6serDriver.origin (triggerSuffix ds).length) backwriteCell) =
      Position.translate (retBase C M)
        (PassDriverReturnGenerated.cellPos PassDriverReturn.cbCell) :=
  q6_backwrite_eq_ret_cb (retBase C M) (qFrame C) (triggerSuffix ds)
    (trigger_origin_eq_ret_offset C M ds hlen)


#print axioms qFrame_handoff
#print axioms retBase_first_probe_origin
#print axioms retN_of_coupling
#print axioms triggerSuffix_length_add_two
#print axioms trigger_origin_eq_ret_offset
#print axioms rowOffset_eq_probeRowV
#print axioms backwrite_eq_ret_cb

end Tile.Section4.Round3.Q6serRetFrame
