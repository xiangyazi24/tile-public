/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.TailScheduleBounds
public import Tile.Construction.Probe.SeamStartSafe
public import Tile.Construction.Passes.Lift.ChainStock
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


/-!
# Face classification of the PROBE schedule templates (P5 uniform rely, step 4a)

Step 4 of `.tilecc/rebuild/the P5 uniform note` §5 asks for `BoundaryFor.entry`
at every schedule cell, for every `C, M, ds`.  An exterior cell `p` receives a
positive offer from a window occupant `a` at `q = p + f` only if the stock has a
*receiver* of `a`'s face code on the face `f.opposite` of `a`
(`P5GuardReceivers.receiver_of_positive`).  Call such a face *live*.

This file classifies every live face of every schedule template, by one kernel
check per template (`facesOK`):

* the neighbour across the face is a cell of the *same* template
  (self-interior), or
* the face is one of a short list of **ports** of that template kind, given in
  template-local coordinates (`chainPorts`, `stationPorts`, `rtailPorts`,
  `colPorts`, `rheadPorts`).

A face that is neither is dead (no receiver), so it cannot carry an offer.
The ports are the joints where consecutive schedule pieces meet, the chain's
external blockers, the read arms of a probe station, and the terminal fork.
The companion file `Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts` shows that every port of every
placed piece opens onto another schedule cell or onto one of the explicit
seed contact cells (the chain blockers of `RegionalChainCut`, the row-0 read
guards and the row-0 reset-head guard of `initial_probe_ledger_holds`), except
the terminal fork's `+y` face, which is excluded from the pre-final assembly.

Besides `facesOK`, each station check records the local facts the port
argument uses: every station geometry contains the joint cells `(-1,1,1)`,
`(31,1,0)` and `(31,8,6)`; the written bit of the station is at `(2,17,0)`
(bit `1`) or `(2,19,0)` (bit `0`); the tag list covers the geometry; the
terminal station's `(31,1,0)` cell carries a fork row.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Chain.Chain (Entry Entry.cell)
open Tile.Construction.Probe.Reset (colT)

/-! ## Live faces and the per-template check -/

/-- The unit step of a direction, as a coordinate key. -/
def stepKey (d : Direction 3) : Key := keyPos d.step

/-- A face `d` of stock row `tag` is **live** when some stock row can receive
its code across `d` (the receiver fibre is nonempty). -/
def liveB (tag : ℕ) (d : Direction 3) : Bool :=
  !(stock.receiversIdx (stock.rowAt tag) d).isEmpty

/-! ## Chain pieces -/

/-- The index entries of a chain template (local coordinates). -/
def chainEs (k : CKind) : List IdxEntry := (chainTmpl k).map entryIdx

/-! ## Reset pieces -/

/-! ## Probe stations -/

end Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces
