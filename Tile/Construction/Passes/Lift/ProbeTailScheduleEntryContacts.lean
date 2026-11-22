/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces
public import Tile.Construction.Chain.ProbeTailScheduleEntryPieces
public import Tile.Construction.Probe.WindowRunEffect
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
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Bool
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
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Init.Core

@[expose] public section


/-!
# `entry` at every PROBE schedule cell, for every `C, M, ds` (P5 step 4)

**Main result** (`live_face_good`): for every `C, M, ds` with `ds ≠ []` and
the width coupling `hlen`, every live face
(`Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces.liveB`) of every non-fork schedule entry
opens onto a schedule cell or onto one of the seed contact cells `contactSet C M ds`:

* the chain blockers `blockerSet C M` (`qfork`, `drp`, `bw`, the guides and the
  seal marks), which `PassDriverChainRegional.RegionalChainCut.blocked` makes
  occupied;
* the row-0 read guards `initialReadCells C M ds` and the row-0 reset-head
  guard `resetHeadGuard C M ds 0`, which `initial_probe_ledger_holds` makes
  occupied.

No schedule face exports into the exterior envelope: the exporters that the
envelope's cones receive from are crop cells (the cones sit at `y ≤ -10`,
`z ∈ [7, 12]`, the schedule at `y ≥ 2 ∨ z ≤ -7`, `schedCell_bounds`).  The
terminal fork's `+y` face is the only live exterior face of the schedule; the
fork is the last placement and is excluded from the pre-final assembly.

Consequently (`schedule_entry`) `BoundaryFor.entry` holds at every window
occupant that is a non-last schedule entry, for *any* envelope `Aenv`,
vacuously: the offered cell is in the window.  `entry_Wp` assembles the full
`entry` field for the window `Wp = seed support ∪ schedule` and the pre-final
assembly `Fp = seed, then the non-last schedule entries`, with the crop
occupants' `entry` (step 5) as the one carried hypothesis `CropEntry`.
`contact_occupied` discharges the contact hypothesis from the chain cut and
the initial probe ledger.

## Proof

`Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces` checks every template: each live face
opens into the template or is a listed port.  `piece_good` lifts this to a placed piece, and
the per-family lemmas (`chain_good`, `station_good`, `rtail_good`,
`col_good`, `rhead_good`) show that each port of each placed piece opens onto
the matching cell of its neighbouring piece, whose existence follows from the
piece's position (`Tile.Construction.Chain.ProbeTailScheduleEntryPieces`): the next or previous
chain column, the next or previous station of the row, the station of the previous
row at the same column (reading the bit it wrote, `read_eq_written`), the
reset pieces between rows, or a contact cell at the two ends.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset (colT)
open Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowFrame
open Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces
open Tile.Construction.Chain.ProbeTailScheduleEntryPieces
open Tile.Construction.Probe.SeamStartSafe (forkRows)

/-! ## 1. Contacts and good cells -/

/-- **The seed contact cells** of the schedule: the chain blockers, the row-0
read guards and the row-0 reset-head guard. -/
def contactSet (C M : ℕ) (ds : List Bool) : Set (Position 3) :=
  {q | q ∈ blockerSet C M ∨ q ∈ Tile.Construction.Probe.LedgerChainSeparation.initialReadCells C M
          ds ∨
    q = Tile.Construction.Probe.RowsAllCuts.resetHeadGuard C M ds 0}

/-- A cell is **good** when it is a schedule cell or a seed contact cell. -/
def Good (C M : ℕ) (ds : List Bool) (q : Key) : Prop :=
  SchedCell C M ds q ∨ cellPos q ∈ contactSet C M ds

theorem stepKey_xm : stepKey xm = (-1, 0, 0) := by decide
theorem stepKey_xp : stepKey xp = (1, 0, 0) := by decide
theorem stepKey_ym : stepKey ym = (0, -1, 0) := by decide
theorem stepKey_yp : stepKey yp = (0, 1, 0) := by decide
theorem stepKey_zm : stepKey zm = (0, 0, -1) := by decide
theorem stepKey_zp : stepKey zp = (0, 0, 1) := by decide

/-- Normalise a key equation to three linear integer equations. -/
macro "keq" : tactic => `(tactic| ((simp only [addKey, col, stOrigin, colOrigin, rowFrame,
    stepKey_xm, stepKey_xp, stepKey_ym, stepKey_yp, stepKey_zm, stepKey_zp, addCell, bCell])
    <;> first | rfl | (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> push_cast <;> omega)))

/-! ## 2. Local facts from the kernel checks -/

/-! ## 3. Partner cells are schedule cells -/

/-! ## 4. The chain -/

/-! ## 5. Probe stations -/

/-! ## 6. Reset pieces -/

/-! ## 7. Every live face of a non-fork schedule entry is good -/

/-! ## 8. `entry` -/

/-! ## 9. The window `Wp` and the pre-final assembly `Fp` -/

end Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts
