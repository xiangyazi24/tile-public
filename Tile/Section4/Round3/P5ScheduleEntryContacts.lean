/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5ScheduleEntryFaces
public import Tile.Section4.Round3.P5ScheduleEntryPieces
public import Tile.Section4.Round3.WindowRunEffect
import all Tile.Section4.Round3.Q6serGen.Templates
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
the width coupling `hlen`, every live face (`P5ScheduleEntryFaces.liveB`) of
every non-fork schedule entry opens onto a schedule cell or onto one of the
seed contact cells `contactSet C M ds`:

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

`P5ScheduleEntryFaces` checks every template: each live face opens into the
template or is a listed port.  `piece_good` lifts this to a placed piece, and
the per-family lemmas (`chain_good`, `station_good`, `rtail_good`,
`col_good`, `rhead_good`) show that each port of each placed piece opens onto
the matching cell of its neighbouring piece, whose existence follows from the
piece's position (`P5ScheduleEntryPieces`): the next or previous chain
column, the next or previous station of the row, the station of the previous
row at the same column (reading the bit it wrote, `read_eq_written`), the
reset pieces between rows, or a contact cell at the two ends.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5ScheduleEntryContacts

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset (colT)
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame
open Tile.Section4.Round3.P5ScheduleEntryFaces
open Tile.Section4.Round3.P5ScheduleEntryPieces
open Tile.Section4.Round3.ProbeSeamStartSafe (forkRows)

/-! ## 1. Contacts and good cells -/

/-- **The seed contact cells** of the schedule: the chain blockers, the row-0
read guards and the row-0 reset-head guard. -/
def contactSet (C M : ℕ) (ds : List Bool) : Set (Position 3) :=
  {q | q ∈ blockerSet C M ∨ q ∈ ProbeLedgerChainSeparation.initialReadCells C M ds ∨
    q = ProbeRowsAllCuts.resetHeadGuard C M ds 0}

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

theorem addKey_assoc' (u v w : Key) : addKey (addKey u v) w = addKey u (addKey v w) :=
  addKey_assoc u v w

theorem exists_of_mem_fst {es : List IdxEntry} {x : Key} (h : x ∈ es.map Prod.fst) :
    ∃ u ∈ es, u.1 = x := by
  obtain ⟨u, hu, he⟩ := List.mem_map.mp h
  exact ⟨u, hu, he⟩

/-- **A checked, placed piece has good live faces.**  If every entry of the
local template `es` is placed at `o + u`, the template passes `facesOK`, and
every port of a non-fork entry opens onto a good cell, then every live face of
every non-fork entry opens onto a good cell. -/
theorem piece_good {C M : ℕ} {ds : List Bool} (o : Key) (es : List IdxEntry)
    (P : List (Key × Direction 3)) (hOK : facesOK (es.map Prod.fst) P es = true)
    (hplaced : ∀ u ∈ es, SchedCell C M ds (addKey o u.1))
    (hports : ∀ u ∈ es, ∀ d, (u.1, d) ∈ P → u.2 ∉ forkRows →
      Good C M ds (addKey o (addKey u.1 (stepKey d))))
    (u : IdxEntry) (hu : u ∈ es) (d : Direction 3) (r : ℕ)
    (hr : r ∈ stock.receiversIdx (stock.rowAt u.2) d) (hnf : u.2 ∉ forkRows) :
    Good C M ds (addKey (addKey o u.1) (stepKey d)) := by
  rw [addKey_assoc']
  rcases facesOK_sound hOK hu hr with hin | hport
  · obtain ⟨u', hu', he⟩ := exists_of_mem_fst hin
    left
    rw [← he]
    exact hplaced u' hu'
  · exact hports u hu d hport hnf

/-! ## 2. Local facts from the kernel checks -/

theorem resetOK_facts (p : Parity) :
    facesOK ((rtailEs p).map Prod.fst) rtailPorts (rtailEs p) = true ∧
    facesOK ((colEs p true).map Prod.fst) colPorts (colEs p true) = true ∧
    facesOK ((colEs p false).map Prod.fst) colPorts (colEs p false) = true ∧
    facesOK ((rheadEs p).map Prod.fst) rheadPorts (rheadEs p) = true ∧
    ((31, 8, 5) : Key) ∈ (rtailEs p).map Prod.fst ∧
    ((31, 2, 0) : Key) ∈ (rtailEs p).map Prod.fst ∧
    ((31, 8, 4) : Key) ∈ (colEs p true).map Prod.fst ∧
    ((-1, 8, 5) : Key) ∈ (colEs p true).map Prod.fst ∧
    ((31, 18, 1) : Key) ∈ (colEs p true).map Prod.fst ∧
    ((31, 8, 4) : Key) ∈ (colEs p false).map Prod.fst ∧
    ((-1, 8, 5) : Key) ∈ (colEs p false).map Prod.fst ∧
    ((-1, 8, 6) : Key) ∈ (rheadEs p).map Prod.fst ∧
    ((-1, 18, 0) : Key) ∈ (rheadEs p).map Prod.fst ∧
    ((-1, 25, 4) : Key) ∈ (rheadEs p).map Prod.fst := by
  have h := resetOK_all p
  unfold resetOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem colEs_joint (p : Parity) (s : Bool) :
    ((31, 8, 4) : Key) ∈ (colEs p s).map Prod.fst ∧ ((-1, 8, 5) : Key) ∈ (colEs p s).map Prod.fst := by
  have h := resetOK_facts p
  cases s
  · exact ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem chainOK_all (k : CKind) (hk : k ≠ .X) : chainOK k = true := by
  cases k
  · exact chainOK_P
  · exact chainOK_F
  · exact chainOK_M
  · exact chainOK_HE
  · exact chainOK_Q
  · exact chainOK_TC
  · exact chainOK_W
  · exact chainOK_HS
  · exact absurd rfl hk

theorem cM1 : ((31, 8, 4) : Key) ∈ (chainEs .M).map Prod.fst := by decide +kernel
theorem cM2 : ((-1, 8, 5) : Key) ∈ (chainEs .M).map Prod.fst := by decide +kernel
theorem cM3 : ((31, 19, -1) : Key) ∈ (chainEs .M).map Prod.fst := by decide +kernel
theorem cF1 : ((31, 8, 4) : Key) ∈ (chainEs .F).map Prod.fst := by decide +kernel
theorem cF2 : ((-1, 8, 5) : Key) ∈ (chainEs .F).map Prod.fst := by decide +kernel
theorem cF3 : ((32, 18, -1) : Key) ∈ (chainEs .F).map Prod.fst := by decide +kernel
theorem cP1 : ((-1, 8, 5) : Key) ∈ (chainEs .P).map Prod.fst := by decide +kernel
theorem cHE1 : ((-33, 8, 6) : Key) ∈ (chainEs .HE).map Prod.fst := by decide +kernel
theorem cHE2 : ((0, 19, -1) : Key) ∈ (chainEs .HE).map Prod.fst := by decide +kernel
theorem cQ1 : ((-32, 18, -1) : Key) ∈ (chainEs .Q).map Prod.fst := by decide +kernel
theorem cQ2 : ((0, 19, -1) : Key) ∈ (chainEs .Q).map Prod.fst := by decide +kernel
theorem cTC1 : ((31, 19, -1) : Key) ∈ (chainEs .TC).map Prod.fst := by decide +kernel
theorem cTC2 : ((-2, 18, -16) : Key) ∈ (chainEs .TC).map Prod.fst := by decide +kernel
theorem cTC3 : ((31, 18, -13) : Key) ∈ (chainEs .TC).map Prod.fst := by decide +kernel
theorem cW1 : ((30, 18, -15) : Key) ∈ (chainEs .W).map Prod.fst := by decide +kernel
theorem cW2 : ((-2, 18, -16) : Key) ∈ (chainEs .W).map Prod.fst := by decide +kernel
theorem cHS1 : ((-3, 18, -16) : Key) ∈ (chainEs .HS).map Prod.fst := by decide +kernel
theorem cHS2 : ((-1, 18, -14) : Key) ∈ (chainEs .HS).map Prod.fst := by decide +kernel

/-! ## 3. Partner cells are schedule cells -/

section Partners

variable {C M : ℕ} {ds : List Bool}

theorem chain_cell (k : CKind) (c : ℤ) (hkc : (k, c) ∈ P5ScheduleEntryPieces.chainParts C M)
    (x : Key) (hx : x ∈ (chainEs k).map Prod.fst) : SchedCell C M ds (addKey (col c) x) := by
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_fst hx
  exact chain_sched C M ds k c hkc u hu

theorem rtail_cell (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k < val ds)
    (x : Key) (hx : x ∈ (rtailEs (rowParity k)).map Prod.fst) :
    SchedCell C M ds (addKey (rowFrame C k) x) := by
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_fst hx
  exact rtail_sched C M ds hlen k hk u hu

theorem col_cell (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k < val ds)
    (j : ℕ) (hj : j ≤ M + 1) (x : Key)
    (hx : x ∈ (colEs (rowParity k) (decide (j = M + 1))).map Prod.fst) :
    SchedCell C M ds (addKey (colOrigin C M k j) x) := by
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_fst hx
  exact col_sched C M ds hlen k hk j hj u hu

theorem rhead_cell (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k < val ds)
    (x : Key) (hx : x ∈ (rheadEs (rowParity k)).map Prod.fst) :
    SchedCell C M ds (addKey (colOrigin C M k 0) x) := by
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_fst hx
  exact rhead_sched C M ds hlen k hk u hu

theorem blocker_good {q : Key} (c : Cell) (hc : c ∈ blockers C M) (hq : q = c) :
    Good C M ds q := by
  right
  left
  subst hq
  exact mem_blockerSet hc

end Partners

/-! ## 4. The chain -/

/-! ## 5. Probe stations -/

set_option backward.isDefEq.respectTransparency false in
/-- The station list of a row driver is `stns`. -/
theorem stations_eq (C M : ℕ) (ds : List Bool) (k : ℕ) :
    ∀ (s : PState) (w : List Bool),
      (ProbeRowFrame.rowDriver C M ds k).stations s w = stns pstep s w
  | _, [] => rfl
  | s, b :: w => by
      rw [PassDriver.Driver.stations_cons]
      show _ = (s, b, w) :: stns pstep (pstep s b) w
      exact congrArg _ (stations_eq C M ds k _ w)

/-- The row-0 read guard of a station, as a contact cell. -/
theorem readGuard_contact (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (t : PState × Bool × List Bool) (ht : t ∈ stns pstep pInitial (probeWord (rowWord ds 0))) :
    cellPos (addKey (stOrigin C 0 t.2.2.length)
      (addKey (2, 1, 0) (stepKey (if t.2.1 then ym else yp)))) ∈ contactSet C M ds := by
  right; left
  have hn := tail_length_of_coupling M ds hlen 0
  unfold ProbeLedgerChainSeparation.initialReadCells
  rw [PassDriverDeclared.mem_listUnion]
  refine ⟨t, ?_, ?_⟩
  · rw [stations_eq]
    exact ht
  · rw [Finset.mem_singleton]
    funext i
    fin_cases i <;> cases hb : t.2.1 <;>
      simp [cellPos, Position.translate_apply, rowOffset, PassDriver.Driver.origin_apply,
        PassDriverProbe.probeDriver, Q6serGen.readGuard, stOrigin, addKey, stepKey_ym,
        stepKey_yp, hn, Tile.Checker.TreeStock.pos] <;> push_cast <;> ring

/-- The row-0 reset-head guard is the west contact of the westmost column
piece of the first reset. -/
theorem resetHeadGuard_eq (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    cellPos (addKey (colOrigin C M 0 0) (addKey (-1, 8, 5) (stepKey zm))) =
      ProbeRowsAllCuts.resetHeadGuard C M ds 0 := by
  have hn := tail_length_of_coupling M ds hlen 0
  unfold ProbeRowsAllCuts.resetHeadGuard
  funext i
  fin_cases i <;>
    simp [cellPos, Position.translate_apply, rowOffset, PassDriver.Driver.origin_apply,
      PassDriverProbe.probeDriver, colOrigin, addKey, stepKey_zm, hn, Tile.Checker.TreeStock.pos] <;>
    push_cast <;> ring

/-! ## 6. Reset pieces -/

/-! ## 7. Every live face of a non-fork schedule entry is good -/

/-! ## 8. `entry` -/

theorem cellPos_keyPos' (q : Position 3) : cellPos (keyPos q) = q := by
  funext i
  fin_cases i <;> rfl

theorem addKey_comm (u v : Key) : addKey u v = addKey v u := by
  rcases u with ⟨a, b, c⟩
  rcases v with ⟨a', b', c'⟩
  simp only [addKey, add_comm]

/-! ## 9. The window `Wp` and the pre-final assembly `Fp` -/

/-- The occupant of `q` among the non-last schedule entries. -/
def schedPre (C M : ℕ) (ds : List Bool) (q : Position 3) : Option (PhysicalTile 3 Label) :=
  ((completeScheduleIdx C M ds).dropLast.find? (fun e => decide (e.1 = keyPos q))).map
    (fun e => PassDriverQ6ser.tileOf e.2)

/-- The window: the seed support and the schedule cells. -/
def Wp (S : System 3 Label) (C M : ℕ) (ds : List Bool) (st : S.State) : Set (Position 3) :=
  {q | st.1 q ≠ none ∨ SchedCell C M ds (keyPos q)}

/-- The pre-final assembly: the seed, then every schedule entry but the last. -/
def Fp (S : System 3 Label) (C M : ℕ) (ds : List Bool) (st : S.State) :
    RawAssembly 3 (GluePort Label) := fun q =>
  match st.1 q with
  | some a => some a
  | none => schedPre C M ds q

/-- **The carried crop hypothesis** (P5 step 5): offers from seed (crop)
occupants to cells outside the window are listed in the envelope. -/
def CropEntry (S : System 3 Label) (C M : ℕ) (ds : List Bool) (st : S.State)
    (Aenv : Position 3 → Set (PhysicalTile 3 Label × Direction 3)) : Prop :=
  ∀ (p : Position 3) (f : Direction 3) (a t : PhysicalTile 3 Label),
    p ∉ Wp S C M ds st → st.1 (Position.translate f.step p) = some a → t ∈ S.tileSet →
    0 < bondStrength S.glue.interactionLaw t a f → (t, f) ∈ Aenv p

end Tile.Section4.Round3.P5ScheduleEntryContacts
