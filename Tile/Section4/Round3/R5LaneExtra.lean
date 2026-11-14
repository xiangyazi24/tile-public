/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedLaneVacant
public import Tile.Section4.Round3.P5ScheduleBounds
public import Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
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
import all Tile.Section4.Round3.Q6serGenEven.Templates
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
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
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
import all Mathlib.Data.Int.SuccPred
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Int.Init
import all Mathlib.Data.Nat.Basic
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
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The probe and race-bridge part of the R5 intake lane

The intake lane template (`R5LaneR5.tableTemplate`) is the Q6SER pass followed
by `extra`, the moves after it up to the claim, stopping before SELECT.  This
file places them from their Lean definitions, in the Q6SER chain frame (the
frame of `Q6serRetFrame.qFrame`, station column `c` at `x = 32 c`):

* `probeExtra`: the canonical PROBE6 chronology `completeScheduleIdx C M ds`
  (P5): the chain (working reset, Q6RET, Q6SEAL), every probe/reset round
  below the terminal row `val ds`, and the terminal probe pass;
* `raceExtra`: the race bridge of thread `j` and its claim
  (`PassDriverRaceGenerated.bridge j b ++ [claim j b]`), placed at the race
  origin `(32(C+1)+49, 17(val ds+1)+39, 0)` (`RaceFrameBridge.raceOrigin_eq`).

`laneExtra = probeExtra ++ raceExtra`, with the probe field `dsOf v` of the
word, the terminal parity `par v`, and relabellings of the stock rows.

Results, for every `n`:

* `extra_bounds`: every extra cell has `x ∈ [-3, 32C+118]`,
  `y ∈ [-1, 17·val ds + 93]`, `z ∈ [-34, 20]`, and is a chain cell or has
  `y ≥ 16` (depth `≥ 130` in the receiver);
* `laneInCube_extra`: the in-cube bound (`hextra` of `laneInCube_table`),
  from `M ≤ C`, `C ≤ L`, the width coupling and `val ds ≤ h`;
* `chain_not_resCell`: no chain cell is a residue cell of a word of length
  `C + 2` (per-piece checks: the chain meets the residue's depth/height only
  at the `P` piece, east of every residue column, and the `F`/`M` pieces,
  east of the first column, the only one with residue cells at depth `≥ 117`);
* `seedLanesVacantOn_extra`: `SeedLanesVacantOn` for `laneExtra`, from
  `NeighbourResidue`;
* `laneInCube_odd_full`, `seedLanesVacantOn_odd_full`: the odd-table lane
  with `extra := laneExtra`, with no `extra` premise left.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5LaneExtra

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5LaneR5
open Tile.Section4.Round3.R5SeedLaneVacant
open Tile.Section4.Round3.ScaleR5 (Pt)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_ dirOf)
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec)
open Tile.Section4.Round3.RetentionR5SeedLayout
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.Q6serGen (CKind chainTmpl)
open Tile.Section4.Round3.PassDriverChain (mtail qtail wtail)
open Tile.Section4.Round3.ProbeWord (val probeWord rowWord)

/-! ## 1. The extra moves -/

/-- A coordinate key as a lattice position. -/
def keyPos (q : Key) : Position 3 := ![q.1, q.2.1, q.2.2]

@[simp] theorem keyPos_0 (q : Key) : keyPos q 0 = q.1 := rfl
@[simp] theorem keyPos_1 (q : Key) : keyPos q 1 = q.2.1 := rfl
@[simp] theorem keyPos_2 (q : Key) : keyPos q 2 = q.2.2 := rfl

/-- A race-frame entry in the chain frame, at terminal row `k`. -/
def raceKey (C k : ℕ) (e : PassDriverRaceGenerated.Entry) : Key :=
  (32 * ((C : ℤ) + 1) + 49 + e.1, 17 * ((k : ℤ) + 1) + 39 + e.2.1, e.2.2.1)

variable {SL : Type}

/-- The PROBE6 chronology of the word's probe field. -/
def probeExtra (C M : ℕ) (dsOf : List Bool → List Bool) (relP : ℕ → Tile3 SL) :
    List Bool → List (Position 3 × Tile3 SL) :=
  fun v => (completeScheduleIdx C M (dsOf v)).map fun e => (keyPos e.1, relP e.2)

/-- The race bridge of thread `j` and its claim, at the terminal row. -/
def raceExtra (C : ℕ) (dsOf : List Bool → List Bool) (j : Fin 4) (par : List Bool → Bool)
    (relR : ℕ → Tile3 SL) : List Bool → List (Position 3 × Tile3 SL) :=
  fun v => (PassDriverRaceGenerated.bridge j (par v) ++ [PassDriverRaceGenerated.claim j (par v)]).map
    fun e => (keyPos (raceKey C (val (dsOf v)) e), relR e.2.2.2)

/-- **The extra moves of the intake lane**: probe chronology, then race bridge
and claim. -/
def laneExtra (C M : ℕ) (dsOf : List Bool → List Bool) (j : Fin 4) (par : List Bool → Bool)
    (relP relR : ℕ → Tile3 SL) : List Bool → List (Position 3 × Tile3 SL) :=
  fun v => probeExtra C M dsOf relP v ++ raceExtra C dsOf j par relR v

/-! ## 2. Template boxes (kernel checks) -/

/-- A template entry's `y ∈ [lo, 30]` and `z ∈ [-20, 20]`. -/
def yzBox (lo : ℤ) (e : ℤ × ℤ × ℤ × ℕ) : Bool :=
  decide (lo ≤ e.2.1 ∧ e.2.1 ≤ 30 ∧ -20 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 20)

theorem chainTmpl_box (K : CKind) : (chainTmpl K).all (yzBox 2) = true := by
  cases K <;> decide +kernel

theorem resetTail_box (p : Q6serGen.Parity) : (Q6serGen.resetTail p).all (yzBox 2) = true := by
  cases p <;> decide +kernel

theorem resetHead_box (p : Q6serGen.Parity) : (Q6serGen.resetHead p).all (yzBox 2) = true := by
  cases p <;> decide +kernel

theorem colT_box (p : Q6serGen.Parity) (s : Bool) :
    (PassDriverProbeReset.colT p s).all (yzBox 2) = true := by
  cases p <;> cases s <;> decide +kernel

theorem pgeomK_box : ∀ g : ℕ,
    (pgeomK g).all (fun q => decide (-1 ≤ q.2.1 ∧ q.2.1 ≤ 30 ∧ -20 ≤ q.2.2 ∧ q.2.2 ≤ 20)) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | n + 8 => by simp [pgeomK]

theorem race_box (j : Fin 4) (b : Bool) :
    (PassDriverRaceGenerated.bridge j b ++ [PassDriverRaceGenerated.claim j b]).all
      (fun e => decide (-37 ≤ e.1 ∧ e.1 ≤ 37 ∧ -37 ≤ e.2.1 ∧ e.2.1 ≤ 37 ∧ e.2.2.1 = -14)) =
      true := by
  fin_cases j <;> cases b <;> decide +kernel

/-! ## 3. The schedule's height and depth -/

theorem chainRouteIdx_box : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · have hb := List.all_eq_true.mp (chainTmpl_box part.1) t ht
        simp only [yzBox, decide_eq_true_eq] at hb
        simp only [addKey, PassDriverChain.Entry.cell, PassDriverChain.col]
        omega
      · exact chainRouteIdx_box L e h

theorem probePassIdx_yz (p : Q6serGen.Parity) (v : Key) (s0 : Q6serGen.PState)
    (word : List Bool) (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 30 ∧ v.2.2 - 20 ≤ e.1.2.2 ∧
      e.1.2.2 ≤ v.2.2 + 20 := by
  have he' : e ∈ passKeys (fun s b => (Q6serGen.pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (Q6serGen.pgeoOf p s b)).zip (Q6serGen.pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_box (Q6serGen.pgeoOf p s' b')) u.1 hg
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  omega

theorem resetIdx_yz (p : Q6serGen.Parity) (n : ℕ) (e : IdxEntry) (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [entryIdx, PassDriverChain.Entry.cell]
    omega
  · have he' : e ∈ passKeys (fun _ _ => false)
        (fun s _ => shiftEntries (PassDriverChain.col (-(n:ℤ)))
          ((PassDriverProbeReset.colT p s).map entryIdx))
        (fun k => PassDriverChain.col k) true (List.replicate (n + 1) false) := hCols
    obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
      mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
    simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    have hb := List.all_eq_true.mp (colT_box p s') w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, PassDriverChain.col, entryIdx, PassDriverChain.Entry.cell]
    omega
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, PassDriverChain.col, entryIdx, PassDriverChain.Entry.cell]
    omega

theorem roundIdx_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    17 * ((k : ℤ) + 1) - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * ((k : ℤ) + 1) + 30 ∧
      -34 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 6 := by
  have hy : (rowOffsetKey C M ds k).2.1 = 17 * ((k:ℤ) + 1) := by simp [rowOffsetKey]
  have hz : (rowOffsetKey C M ds k).2.2 = -14 := by simp [rowOffsetKey]
  simp only [roundIdx, List.mem_append] at he
  rcases he with h | h
  · have hb := probePassIdx_yz _ _ _ _ e h
    rw [hy, hz] at hb
    omega
  · simp only [shiftEntries, List.mem_map] at h
    obtain ⟨u, hu, rfl⟩ := h
    have hb := resetIdx_yz _ _ u hu
    simp only [addKey, hy, hz]
    omega

theorem mem_entryScheduleIdx (C M : ℕ) (ds : List Bool) :
    ∀ (kk : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds kk →
      e ∈ chainIdx C M ∨ ∃ k < kk, e ∈ roundIdx C M ds k
  | 0, e, he => Or.inl he
  | kk + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · rcases mem_entryScheduleIdx C M ds kk e h with h' | ⟨k, hk, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨k, by omega, h'⟩
      · exact Or.inr ⟨kk, by omega, h⟩

/-- **Every cell of the PROBE6 chronology** is a chain cell, or sits at a probe
row `k ≤ val ds`: `y ∈ [17(k+1)-1, 17(k+1)+30]`, `z ∈ [-34, 6]`. -/
theorem completeSchedule_cases (C M : ℕ) (ds : List Bool) (e : IdxEntry)
    (he : e ∈ completeScheduleIdx C M ds) :
    e ∈ chainIdx C M ∨ ∃ k ≤ val ds, 17 * ((k : ℤ) + 1) - 1 ≤ e.1.2.1 ∧
      e.1.2.1 ≤ 17 * ((k : ℤ) + 1) + 30 ∧ -34 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 6 := by
  simp only [completeScheduleIdx, List.mem_append] at he
  rcases he with h | h
  · rcases mem_entryScheduleIdx C M ds _ e h with h' | ⟨k, hk, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨k, by omega, roundIdx_yz C M ds k e h'⟩
  · have hy : (rowOffsetKey C M ds (val ds)).2.1 = 17 * (((val ds : ℕ) : ℤ) + 1) := by
      simp [rowOffsetKey]
    have hz : (rowOffsetKey C M ds (val ds)).2.2 = -14 := by simp [rowOffsetKey]
    have hb := probePassIdx_yz _ _ _ _ e h
    rw [hy, hz] at hb
    exact Or.inr ⟨val ds, le_rfl, by omega⟩

/-- **The box of an extra cell** in the chain frame, with `K = val (dsOf v)`. -/
theorem extra_bounds {C M : ℕ} {dsOf : List Bool → List Bool} {j : Fin 4}
    {par : List Bool → Bool} {relP relR : ℕ → Tile3 SL} (hCM : M ≤ C) {v : List Bool}
    (hlen : (probeWord (rowWord (dsOf v) 0)).length = M + 2)
    {m : Position 3 × Tile3 SL} (hm : m ∈ laneExtra C M dsOf j par relP relR v) :
    -3 ≤ m.1 0 ∧ m.1 0 ≤ 32 * (C : ℤ) + 118 ∧ -1 ≤ m.1 1 ∧
      m.1 1 ≤ 17 * (val (dsOf v) : ℤ) + 93 ∧ -34 ≤ m.1 2 ∧ m.1 2 ≤ 20 ∧
      ((∃ e ∈ chainIdx C M, m.1 = keyPos e.1) ∨ 16 ≤ m.1 1) := by
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨-, hx0, hx1⟩ := schedCell_bounds C M (dsOf v) hCM hlen e.1
      (List.mem_map.mpr ⟨e, he, rfl⟩)
    simp only [keyPos_0, keyPos_1, keyPos_2]
    rcases completeSchedule_cases C M (dsOf v) e he with hc | ⟨k, hk, hy0, hy1, hz0, hz1⟩
    · have hb := chainRouteIdx_box _ e hc
      have hK : (0 : ℤ) ≤ val (dsOf v) := by positivity
      exact ⟨hx0, by omega, by omega, by omega, by omega, by omega, Or.inl ⟨e, hc, rfl⟩⟩
    · have hk' : (k : ℤ) ≤ val (dsOf v) := by exact_mod_cast hk
      exact ⟨hx0, by omega, by omega, by omega, hz0, by omega, Or.inr (by omega)⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    have hb := List.all_eq_true.mp (race_box j (par v)) e he
    simp only [decide_eq_true_eq] at hb
    simp only [keyPos_0, keyPos_1, keyPos_2, raceKey]
    have hK : (0 : ℤ) ≤ val (dsOf v) := by positivity
    omega

/-! ## 4. The chain meets no residue cell -/

/-- All residue template cells. -/
def allRes : List (ℤ × ℤ × ℤ) :=
  resCol false false ++ resCol true false ++ resCol false true ++ resCol true true ++ resEnd

/-- A chain template cell at the depth and height of a residue cell. -/
def yzHit (t : ℤ × ℤ × ℤ × ℕ) (ρ : ℤ × ℤ × ℤ) : Bool :=
  t.2.1 + 114 == ρ.2.1 && t.2.2.1 == ρ.2.2

/-- A piece that meets no residue cell's depth and height. -/
def quietK (K : CKind) : Bool := (chainTmpl K).all fun t => allRes.all fun ρ => !yzHit t ρ

/-- A piece that meets only first-column residue cells, and only west of it. -/
def fmK (K : CKind) : Bool :=
  (chainTmpl K).all fun t =>
    ((resCol false false ++ resCol true false ++ resEnd).all fun ρ => !yzHit t ρ) &&
      ((resCol false true ++ resCol true true).all fun ρ => !yzHit t ρ || decide (ρ.1 < t.1))

/-- The `P` piece: `x ≥ -1` and no end residue cell. -/
def pK : Bool := (chainTmpl .P).all fun t => decide (-1 ≤ t.1) && resEnd.all fun ρ => !yzHit t ρ

theorem quiet_HE : quietK .HE = true := by decide +kernel
theorem quiet_Q : quietK .Q = true := by decide +kernel
theorem quiet_TC : quietK .TC = true := by decide +kernel
theorem quiet_W : quietK .W = true := by decide +kernel
theorem quiet_HS : quietK .HS = true := by decide +kernel
theorem fm_F : fmK .F = true := by decide +kernel
theorem fm_M : fmK .M = true := by decide +kernel
theorem p_P : pK = true := by decide +kernel

theorem resCol_x (b f : Bool) : (resCol b f).all (fun ρ => decide (ρ.1 ≤ 3)) = true := by
  cases b <;> cases f <;> decide +kernel

theorem mem_allRes_of_col {ρ : ℤ × ℤ × ℤ} {b f : Bool} (h : ρ ∈ resCol b f) : ρ ∈ allRes := by
  cases b <;> cases f <;> simp [allRes, h]

theorem quiet_cell {t : ℤ × ℤ × ℤ × ℕ} (h : allRes.all (fun ρ => !yzHit t ρ) = true)
    (w : List Bool) (u : ℤ) : ¬ ResCell w u (t.2.1 + 114) t.2.2.1 := by
  rintro (⟨j, hj, hmem⟩ | hend)
  · have := List.all_eq_true.mp h _ (mem_allRes_of_col hmem)
    simp [yzHit] at this
  · have := List.all_eq_true.mp h (u - 32 * (w.length : ℤ), t.2.1 + 114, t.2.2.1)
      (by simp [allRes, hend])
    simp [yzHit] at this

theorem fm_cell {t : ℤ × ℤ × ℤ × ℕ}
    (h : (((resCol false false ++ resCol true false ++ resEnd).all fun ρ => !yzHit t ρ) &&
      ((resCol false true ++ resCol true true).all fun ρ => !yzHit t ρ || decide (ρ.1 < t.1))) =
        true)
    (w : List Bool) {c : ℤ} (hc : 0 ≤ c) : ¬ ResCell w (32 * c + t.1) (t.2.1 + 114) t.2.2.1 := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rintro (⟨j, hj, hmem⟩ | hend)
  · by_cases hj0 : j = 0
    · subst hj0
      have hmem' : (32 * c + t.1 - 32 * ((0 : ℕ) : ℤ), t.2.1 + 114, t.2.2.1) ∈
          resCol false true ++ resCol true true := by
        generalize w[0] = b at hmem
        cases b <;> simp_all
      have := List.all_eq_true.mp h2 _ hmem'
      simp [yzHit] at this
      omega
    · have hmem' : (32 * c + t.1 - 32 * (j : ℤ), t.2.1 + 114, t.2.2.1) ∈
          resCol false false ++ resCol true false ++ resEnd := by
        rw [show decide (j = 0) = false by simp [hj0]] at hmem
        generalize w[j] = b at hmem
        cases b <;> simp_all
      have := List.all_eq_true.mp h1 _ hmem'
      simp [yzHit] at this
  · have := List.all_eq_true.mp h1 (32 * c + t.1 - 32 * (w.length : ℤ), t.2.1 + 114, t.2.2.1)
      (by simp [hend])
    simp [yzHit] at this

theorem p_cell {t : ℤ × ℤ × ℤ × ℕ}
    (h : (decide (-1 ≤ t.1) && resEnd.all fun ρ => !yzHit t ρ) = true) (w : List Bool) :
    ¬ ResCell w (32 * (w.length : ℤ) + t.1) (t.2.1 + 114) t.2.2.1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hx, h1⟩ := h
  rintro (⟨j, hj, hmem⟩ | hend)
  · have := List.all_eq_true.mp (resCol_x w[j] (decide (j = 0))) _ hmem
    simp only [decide_eq_true_eq] at this
    have : (j : ℤ) + 1 ≤ w.length := by exact_mod_cast hj
    omega
  · have := List.all_eq_true.mp h1 _ hend
    simp [yzHit] at this

theorem mem_chainRouteIdx : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    ∃ part ∈ L, ∃ t ∈ chainTmpl part.1, e.1 = (32 * part.2 + t.1, t.2.1, t.2.2.1)
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · refine ⟨part, List.mem_cons_self, t, ht, ?_⟩
        simp [addKey, PassDriverChain.Entry.cell, PassDriverChain.col]
      · obtain ⟨p, hp, t, ht, he⟩ := mem_chainRouteIdx L e h
        exact ⟨p, List.mem_cons_of_mem _ hp, t, ht, he⟩

theorem mtail_parts : ∀ (C : ℕ) (part : CKind × ℤ), part ∈ mtail C →
    (part.1 = .M ∧ 0 ≤ part.2) ∨ part.1 = .HE
  | 0, part, h => by
      simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl⟩
      · exact Or.inr rfl
  | i + 1, part, h => by
      simp only [mtail, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl ⟨rfl, by positivity⟩
      · exact mtail_parts i part h

theorem qtail_parts : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ qtail c k →
    part.1 = .Q ∨ part.1 = .TC
  | 0, c, part, h => by
      simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  | k + 1, c, part, h => by
      simp only [qtail, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact qtail_parts k (c + 1) part h

theorem wtail_parts : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ wtail c k →
    part.1 = .W ∨ part.1 = .HS
  | 0, c, part, h => by
      simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  | k + 1, c, part, h => by
      simp only [wtail, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact wtail_parts k (c - 1) part h

theorem quiet_of (K : CKind) (hK : quietK K = true) {t : ℤ × ℤ × ℤ × ℕ} (ht : t ∈ chainTmpl K)
    (w : List Bool) (u : ℤ) : ¬ ResCell w u (t.2.1 + 114) t.2.2.1 :=
  quiet_cell (List.all_eq_true.mp hK t ht) w u

/-- **No chain cell is a residue cell** of a word of length `C + 2`. -/
theorem chain_not_resCell (C M : ℕ) {w : List Bool} (hw : w.length = C + 2) (e : IdxEntry)
    (he : e ∈ chainIdx C M) : ¬ ResCell w e.1.1 (e.1.2.1 + 114) e.1.2.2 := by
  obtain ⟨part, hp, t, ht, he1⟩ := mem_chainRouteIdx _ e he
  rw [he1]
  simp only
  simp only [List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | rfl | hM | hQ | hW
  · have h := p_cell (List.all_eq_true.mp p_P t ht) w
    rw [hw] at h
    push_cast at h ⊢
    exact h
  · exact fm_cell (List.all_eq_true.mp fm_F t ht) w (by positivity)
  · rcases mtail_parts C part hM with ⟨hk, hc⟩ | hk
    · rw [hk] at ht
      exact fm_cell (List.all_eq_true.mp fm_M t ht) w hc
    · rw [hk] at ht
      exact quiet_of _ quiet_HE ht w _
  · rcases qtail_parts C 2 part hQ with hk | hk <;> rw [hk] at ht
    · exact quiet_of _ quiet_Q ht w _
    · exact quiet_of _ quiet_TC ht w _
  · rcases wtail_parts M C part hW with hk | hk <;> rw [hk] at ht
    · exact quiet_of _ quiet_W ht w _
    · exact quiet_of _ quiet_HS ht w _

/-! ## 5. In-cube bound and seed-lane vacancy -/

section Lane

variable {n C M : ℕ} {dsOf : List Bool → List Bool} {j : Fin 4} {par : List Bool → Bool}
  {relP relR : ℕ → Tile3 SL}

/-- **The in-cube bound of the extra moves** (`hextra` of `laneInCube_table`). -/
theorem laneInCube_extra (hCM : M ≤ C) (hCL : (C : ℤ) ≤ Lz n)
    (hlen : ∀ v : List Bool, v.length = C + 2 → (probeWord (rowWord (dsOf v) 0)).length = M + 2)
    (hK : ∀ v : List Bool, v.length = C + 2 → (val (dsOf v) : ℤ) ≤ hz n) :
    ∀ v : List Bool, v.length = C + 2 → ∀ m ∈ laneExtra C M dsOf j par relP relR v,
      ∀ s : Side, InCube (ReprR5.halfScale n) (lanePt n s m.1) := by
  intro v hv m hm s
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := extra_bounds hCM (hlen v hv) hm
  have hk := hK v hv
  have hH := RetentionR5Home.halfScale_eq n
  have hW := RetentionR5SeedLayout.half_ge_width n
  have hh := hz_nonneg n
  have hL := Lz_nonneg n
  unfold lanePt
  apply inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega

variable [DecidableEq SL]

/-- **Seed-lane vacancy of the extra moves** (`hextra` of `seedLanesVacantOn_table`). -/
theorem seedLanesVacantOn_extra {U : System 3 SL} {ws : Side → List Bool} {y₀ : Macro}
    (hres : NeighbourResidue n (slice.embed y₀) U ws) (hCM : M ≤ C) (hCL : (C : ℤ) ≤ Lz n)
    (hlen : ∀ v : List Bool, v.length = C + 2 → (probeWord (rowWord (dsOf v) 0)).length = M + 2)
    (hK : ∀ v : List Bool, v.length = C + 2 → (val (dsOf v) : ℤ) ≤ hz n) :
    SeedLanesVacantOn n C (laneExtra C M dsOf j par relP relR) U ws y₀ := by
  intro e v hv hw m hm hKB
  obtain ⟨B, hB, hB0, hdest⟩ := hKB
  obtain ⟨s, hs⟩ : ∃ s : Side, B.K = dirOf s := by
    simp only [seedBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hB0 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  rw [hs] at hdest
  obtain ⟨h0, h1, h2, h3, h4, h5, hcase⟩ := extra_bounds hCM (hlen v hv) hm
  have hk := hK v hv
  have hH := RetentionR5Home.halfScale_eq n
  have hW := RetentionR5SeedLayout.half_ge_width n
  have hh := hz_nonneg n
  have hL := Lz_nonneg n
  by_contra hocc
  simp only [laneCell] at hocc
  rw [hdest] at hocc
  by_cases hes : e.2 = s
  · have he1 : e.1 = y₀ := by
      have h' := embed_destination e
      rw [hdest, hes] at h'
      exact embed_injective (add_right_cancel h').symm
    have hvw := hw he1
    rw [hes] at hocc hvw
    have hin : InCube (ReprR5.halfScale n) (gX n + m.1 0 + 1, gY n + m.1 1 - 1, m.1 2) := by
      simp only [InCube, gX, gY]; omega
    obtain ⟨-, -, hD, hr⟩ := hres s _ hin hocc
    simp only [gY] at hD
    rcases hcase with ⟨c, hc, hmc⟩ | hy
    · rcases hr with hlt | hcell
      · simp only [gY] at hlt; omega
      · have e1 : gX n + m.1 0 + 1 + 32 * Lz n + 17 = m.1 0 := by simp only [gX]; ring
        have e2 : gY n + m.1 1 - 1 + ReprR5.halfScale n = m.1 1 + 114 := by
          rw [hH]; simp only [gY]; ring
        rw [e1, e2] at hcell
        simp only at hcell
        rw [hmc] at hcell
        exact chain_not_resCell C M (by rw [← hvw]; exact hv) c hc hcell
    · omega
  · generalize e.2 = s' at hocc hes
    obtain ⟨t, ht⟩ : ∃ t, t = rotInv s (lanePt n s' m.1) := ⟨_, rfl⟩
    have hcube : InCube (ReprR5.halfScale n) t := by
      subst ht
      fin_cases s <;> fin_cases s' <;> simp [rotInv, rotSide, lanePt, InCube, gX, gY] <;> omega
    have hocc' : U.seedState.1 (at_ n (slice.embed y₀ + vec (dirOf s)) (rotSide s t)) ≠ none := by
      rw [ht, rotSide_rotInv]; exact hocc
    obtain ⟨hA, hA', hD, -⟩ := hres s t hcube hocc'
    subst ht
    fin_cases s <;> fin_cases s' <;> simp [rotInv, rotSide, lanePt, gX, gY] at hA hA' hD hes ⊢ <;>
      omega

end Lane

end Tile.Section4.Round3.R5LaneExtra

#print axioms Tile.Section4.Round3.R5LaneExtra.extra_bounds
#print axioms Tile.Section4.Round3.R5LaneExtra.chain_not_resCell
#print axioms Tile.Section4.Round3.R5LaneExtra.laneInCube_extra
#print axioms Tile.Section4.Round3.R5LaneExtra.seedLanesVacantOn_extra