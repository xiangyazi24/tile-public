/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5ScheduleBounds
public import Tile.Section4.Round3.ProbeSeamStartSafe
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
The companion file `P5ScheduleEntryContacts` shows that every port of every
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

namespace Tile.Section4.Round3.P5ScheduleEntryFaces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.PassDriverChain (Entry Entry.cell)
open Tile.Section4.Round3.PassDriverProbeReset (colT)

/-! ## Live faces and the per-template check -/

/-- The unit step of a direction, as a coordinate key. -/
def stepKey (d : Direction 3) : Key := keyPos d.step

/-- A face `d` of stock row `tag` is **live** when some stock row can receive
its code across `d` (the receiver fibre is nonempty). -/
def liveB (tag : ℕ) (d : Direction 3) : Bool :=
  !(stock.receiversIdx (stock.rowAt tag) d).isEmpty

/-- **Face check of one template.**  Every live face of an entry of `es` either
opens onto a cell of `cells` (the template's own cells) or is listed in
`ports`. -/
def facesOK (cells : List Key) (ports : List (Key × Direction 3))
    (es : List IdxEntry) : Bool :=
  es.all fun e => (directions 3).all fun d =>
    !liveB e.2 d || decide (addKey e.1 (stepKey d) ∈ cells) || decide ((e.1, d) ∈ ports)

/-- Soundness of `facesOK`: a receiver across a face of a checked entry forces
the neighbour into the template or the face into the port list. -/
theorem facesOK_sound {cells : List Key} {ports : List (Key × Direction 3)}
    {es : List IdxEntry} (h : facesOK cells ports es = true)
    {e : IdxEntry} (he : e ∈ es) {d : Direction 3} {r : ℕ}
    (hr : r ∈ stock.receiversIdx (stock.rowAt e.2) d) :
    addKey e.1 (stepKey d) ∈ cells ∨ (e.1, d) ∈ ports := by
  have h1 := List.all_eq_true.mp h e he
  have h2 := List.all_eq_true.mp h1 d (mem_directions d)
  have hlive : liveB e.2 d = true := by
    unfold liveB
    cases hl : stock.receiversIdx (stock.rowAt e.2) d with
    | nil => rw [hl] at hr; simp at hr
    | cons _ _ => rfl
  simp only [hlive, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h2
  exact h2

/-! ## Chain pieces -/

/-- The index entries of a chain template (local coordinates). -/
def chainEs (k : CKind) : List IdxEntry := (chainTmpl k).map entryIdx

/-- The ports of each chain piece, in the frame of its column.  `P`: the
`qfork` blocker `(-1,1,0)`, the joint to `F` and the `guide` `(-1,8,6)`;
`F`, `M`: the joints west and east along the reset walk and the guide;
`HE`: the joints to `M@0` and `Q@2`; `Q`: the joints to the previous and
next `Q` (or `HE`, `TC`, `F`) and to `M`; `TC`: the seal mark, the joint to
`W@C` and to `Q@C+2`; `W`: the seal mark (or `HS`), the joint to the next
`W` (or the `bw` blocker) and to the previous `W` (or `TC`); `HS`: the joint
to `W` and the launch into the westmost row-0 probe station. -/
def chainPorts : CKind → List (Key × Direction 3)
  | .P => [((-1, 2, 0), ym), ((-1, 8, 5), zm), ((-1, 8, 5), zp)]
  | .F => [((-1, 8, 5), zm), ((-1, 8, 5), zp), ((31, 8, 4), zp)]
  | .M => [((-1, 8, 5), zm), ((-1, 8, 5), zp), ((31, 8, 4), zp)]
  | .HE => [((-33, 8, 6), zm), ((0, 19, -1), xm), ((0, 19, -1), ym)]
  | .Q => [((-32, 18, -1), yp), ((0, 19, -1), xm), ((0, 19, -1), ym)]
  | .TC => [((-2, 18, -16), xm), ((-2, 18, -16), zp), ((31, 19, -1), xp)]
  | .W => [((-2, 18, -16), xm), ((-2, 18, -16), zp), ((30, 18, -15), zm)]
  | .HS => [((-3, 18, -16), xp), ((-1, 18, -14), zp)]
  | .X => []

/-- The chain face check of one kind. -/
def chainOK (k : CKind) : Bool :=
  facesOK ((chainEs k).map Prod.fst) (chainPorts k) (chainEs k)

theorem chainOK_P : chainOK .P = true := by decide +kernel
theorem chainOK_F : chainOK .F = true := by decide +kernel
theorem chainOK_M : chainOK .M = true := by decide +kernel
theorem chainOK_HE : chainOK .HE = true := by decide +kernel
theorem chainOK_Q : chainOK .Q = true := by decide +kernel
theorem chainOK_TC : chainOK .TC = true := by decide +kernel
theorem chainOK_W : chainOK .W = true := by decide +kernel
theorem chainOK_HS : chainOK .HS = true := by decide +kernel

/-- The partner cells the chain ports open onto, where they are chain cells. -/
def chainCellsB : Bool :=
  decide (((31, 8, 4) : Key) ∈ (chainEs .M).map Prod.fst) &&
  decide (((-1, 8, 5) : Key) ∈ (chainEs .M).map Prod.fst) &&
  decide (((31, 19, -1) : Key) ∈ (chainEs .M).map Prod.fst) &&
  decide (((31, 8, 4) : Key) ∈ (chainEs .F).map Prod.fst) &&
  decide (((-1, 8, 5) : Key) ∈ (chainEs .F).map Prod.fst) &&
  decide (((32, 18, -1) : Key) ∈ (chainEs .F).map Prod.fst) &&
  decide (((-1, 8, 5) : Key) ∈ (chainEs .P).map Prod.fst) &&
  decide (((-33, 8, 6) : Key) ∈ (chainEs .HE).map Prod.fst) &&
  decide (((0, 19, -1) : Key) ∈ (chainEs .HE).map Prod.fst) &&
  decide (((-32, 18, -1) : Key) ∈ (chainEs .Q).map Prod.fst) &&
  decide (((0, 19, -1) : Key) ∈ (chainEs .Q).map Prod.fst) &&
  decide (((31, 19, -1) : Key) ∈ (chainEs .TC).map Prod.fst) &&
  decide (((-2, 18, -16) : Key) ∈ (chainEs .TC).map Prod.fst) &&
  decide (((31, 18, -13) : Key) ∈ (chainEs .TC).map Prod.fst) &&
  decide (((30, 18, -15) : Key) ∈ (chainEs .W).map Prod.fst) &&
  decide (((-2, 18, -16) : Key) ∈ (chainEs .W).map Prod.fst) &&
  decide (((-3, 18, -16) : Key) ∈ (chainEs .HS).map Prod.fst)

theorem chain_cells : chainCellsB = true := by
  decide +kernel

/-! ## Reset pieces -/

/-- Ports of the reset tail (frame of the row): the joint to the easternmost
station `(31,1,0)`, to the first column piece `(31,8,4)` and to the easternmost
station's `(31,8,6)`. -/
def rtailPorts : List (Key × Direction 3) :=
  [((31, 2, 0), ym), ((31, 8, 5), zm), ((31, 8, 5), zp)]

/-- Ports of a column piece (frame of its column): west to the next column
(or the reset head, or the row-0 guard), up into the station of the same row,
east to the previous column (or the reset tail). -/
def colPorts : List (Key × Direction 3) :=
  [((-1, 8, 5), zm), ((-1, 8, 5), zp), ((31, 8, 4), zp)]

/-- Ports of the reset head (frame of the westmost column): the joint to the
last column piece and the launch into the next row's westmost station. -/
def rheadPorts : List (Key × Direction 3) :=
  [((-1, 8, 6), zm), ((-1, 18, 0), zp)]

def rtailEs (p : Parity) : List IdxEntry := (resetTail p).map entryIdx
def colEs (p : Parity) (s : Bool) : List IdxEntry := (colT p s).map entryIdx
def rheadEs (p : Parity) : List IdxEntry := (resetHead p).map entryIdx

/-- The reset face checks together with the partner cells. -/
def resetOK (p : Parity) : Bool :=
  facesOK ((rtailEs p).map Prod.fst) rtailPorts (rtailEs p) &&
  facesOK ((colEs p true).map Prod.fst) colPorts (colEs p true) &&
  facesOK ((colEs p false).map Prod.fst) colPorts (colEs p false) &&
  facesOK ((rheadEs p).map Prod.fst) rheadPorts (rheadEs p) &&
  decide (((31, 8, 5) : Key) ∈ (rtailEs p).map Prod.fst) &&
  decide (((31, 2, 0) : Key) ∈ (rtailEs p).map Prod.fst) &&
  decide (((31, 8, 4) : Key) ∈ (colEs p true).map Prod.fst) &&
  decide (((-1, 8, 5) : Key) ∈ (colEs p true).map Prod.fst) &&
  decide (((31, 18, 1) : Key) ∈ (colEs p true).map Prod.fst) &&
  decide (((31, 8, 4) : Key) ∈ (colEs p false).map Prod.fst) &&
  decide (((-1, 8, 5) : Key) ∈ (colEs p false).map Prod.fst) &&
  decide (((-1, 8, 6) : Key) ∈ (rheadEs p).map Prod.fst) &&
  decide (((-1, 18, 0) : Key) ∈ (rheadEs p).map Prod.fst) &&
  decide (((-1, 25, 4) : Key) ∈ (rheadEs p).map Prod.fst)

theorem resetOK_even : resetOK .even = true := by decide +kernel
theorem resetOK_odd : resetOK .odd = true := by decide +kernel

theorem resetOK_all (p : Parity) : resetOK p = true := by
  cases p
  · exact resetOK_even
  · exact resetOK_odd

/-! ## Probe stations -/

/-- The continuing-row final station: it leaves the automaton in
`pDone false`. -/
def contPair : PState × Bool := (.p_E_b0_seen1_p00100, false)

/-- The entries of one station template. -/
def stationEs (p : Parity) (s : PState) (b : Bool) : List IdxEntry :=
  (pgeomK (pgeoOf p s b)).zip (pidx p s b)

end Tile.Section4.Round3.P5ScheduleEntryFaces

#print axioms Tile.Section4.Round3.P5ScheduleEntryFaces.facesOK_sound
#print axioms Tile.Section4.Round3.P5ScheduleEntryFaces.chain_cells
#print axioms Tile.Section4.Round3.P5ScheduleEntryFaces.resetOK_all