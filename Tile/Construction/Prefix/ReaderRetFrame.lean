/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderTriggerRead
public import Tile.Construction.Return.RetCutProducerJoin
public import Tile.Construction.Probe.RowTransport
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

namespace Tile.Construction.Prefix.ReaderRetFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.PrefixReader Tile.Construction.Probe.Word
open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderTriggerRead
open Tile.Construction.Prefix.ReaderBackwriteProducer
open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowTransport
open Tile.Construction.Return.RetCutProducerJoin

/-- The Q6SER row's last-station frame, fixed by the chain's first move. -/
def qFrame (C : ℕ) : Position 3 := pos (32 * ((C : ℤ) + 1)) 0 0

/-- The RET reader base supplied by the chain's first probe-station origin. -/
def retBase (C M : ℕ) : Position 3 := pos (32 * ((C : ℤ) - M)) 17 (-14)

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
    simp
        [qFrame, retBase, Position.translate_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply,
      q6serDriver, pos] <;> omega

/-- BACKWRITE's physical position is the B-corner reader in the chain frame.
This discharges the origin premise of the existing affine producer lemma. -/
theorem backwrite_eq_ret_cb (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Position.translate (qFrame C)
      (Position.translate (q6serDriver.origin (triggerSuffix ds).length) backwriteCell) =
      Position.translate (retBase C M)
        (Tile.Construction.Return.Generated.cellPos
            Tile.Construction.Return.WinnerReturnForced.cbCell) :=
  q6_backwrite_eq_ret_cb (retBase C M) (qFrame C) (triggerSuffix ds)
    (trigger_origin_eq_ret_offset C M ds hlen)


#print axioms triggerSuffix_length_add_two
#print axioms trigger_origin_eq_ret_offset
#print axioms backwrite_eq_ret_cb

end Tile.Construction.Prefix.ReaderRetFrame
