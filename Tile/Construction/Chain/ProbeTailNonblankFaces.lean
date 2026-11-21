/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Data.Repr
import all Init.Prelude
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
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Logic.Function.Basic
import all Init.Data.Cast
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.Core

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailNonblankFaces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces
open Tile.Construction.Probe.SeamStartSafe (forkRows)

/-- Outside the probe stations, every nonblank source face has a reference
receiver, and no entry is a terminal fork row. -/
def regularB (es : List IdxEntry) : Bool :=
  es.all fun u =>
    decide (u.2 ∉ forkRows) &&
      (directions 3).all fun d =>
        decide ((stock.rowAt u.2).code d = 0) || liveB u.2 d

theorem regular_sound {es : List IdxEntry}
    (h : regularB es = true) {u : IdxEntry} (hu : u ∈ es)
    (d : Direction 3) (hn : (stock.rowAt u.2).code d ≠ 0) :
    u.2 ∉ forkRows ∧
      ∃ r, r ∈ stock.receiversIdx (stock.rowAt u.2) d := by
  have hrow := List.all_eq_true.mp h u hu
  rw [Bool.and_eq_true] at hrow
  refine ⟨of_decide_eq_true hrow.1, ?_⟩
  have hf := List.all_eq_true.mp hrow.2 d (mem_directions d)
  have hl : liveB u.2 d = true := by
    simpa only [decide_eq_false hn, Bool.false_or] using hf
  cases hs : stock.receiversIdx (stock.rowAt u.2) d with
  | nil => simp [liveB, hs] at hl
  | cons r rs =>
      exact ⟨r, List.mem_cons_self⟩

theorem chain_regular (k : CKind) : regularB (chainEs k) = true := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.ProbeTailNonblankFaces

#print axioms Tile.Construction.Chain.ProbeTailNonblankFaces.regular_sound
#print axioms Tile.Construction.Chain.ProbeTailNonblankFaces.chain_regular
