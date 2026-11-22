/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.LaneVacant
public import Tile.Construction.Probe.TailScheduleBounds
public import Tile.Construction.Race.Generated
public import Tile.Geometry.SegmentCorners
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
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

The intake lane template (`Tile.Construction.Intake.Lane.tableTemplate`) is the Q6SER pass followed
by `extra`, the moves after it up to the claim, stopping before SELECT.  This
file places them from their Lean definitions, in the Q6SER chain frame (the
frame of `Tile.Construction.Prefix.ReaderRetFrame.qFrame`, station column `c` at `x = 32 c`):

* `probeExtra`: the canonical PROBE6 chronology `completeScheduleIdx C M ds`
  (P5): the chain (working reset, Q6RET, Q6SEAL), every probe/reset round
  below the terminal row `val ds`, and the terminal probe pass;
* `raceExtra`: the race bridge of thread `j` and its claim
  (`Tile.Construction.Race.Generated.bridge j b ++ [claim j b]`), placed at the race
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

namespace Tile.Construction.Intake.LaneExtra

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Intake.Lane
open Tile.Construction.Seed.LaneVacant
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)
open Tile.Construction.Chain.RetentionHome (Lz hz vec)
open Tile.Construction.Chain.RetentionSeedLayout
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Chain.Chain (mtail qtail wtail)
open Tile.Construction.Probe.Word (val probeWord rowWord)

/-! ## 1. The extra moves -/

/-- A coordinate key as a lattice position. -/
def keyPos (q : Key) : Position 3 := ![q.1, q.2.1, q.2.2]

@[simp] theorem keyPos_0 (q : Key) : keyPos q 0 = q.1 := rfl
@[simp] theorem keyPos_1 (q : Key) : keyPos q 1 = q.2.1 := rfl
@[simp] theorem keyPos_2 (q : Key) : keyPos q 2 = q.2.2 := rfl

variable {SL : Type}

/-! ## 2. Template boxes -/

/-- A template entry's `y ∈ [lo, 30]` and `z ∈ [-20, 20]`. -/
def yzBox (lo : ℤ) (e : ℤ × ℤ × ℤ × ℕ) : Bool :=
  decide (lo ≤ e.2.1 ∧ e.2.1 ≤ 30 ∧ -20 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 20)

/-- The cell of a template entry lies on the polyline through the template's turning points
(`Tile.Construction.Chain.Chain.cellsK_poly`). -/
theorem tmpl_cell_mem {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} (ht : t ∈ chainTmpl K) :
    (t.1, t.2.1, t.2.2.1) ∈ Segments.polyline (Tile.Construction.Chain.Chain.chainTurns K) := by
  rw [← Tile.Construction.Chain.Chain.cellsK_poly]
  exact List.mem_map_of_mem ht

/-- The chain templates are polylines through their turning points, so their box is read off
the corners. -/
theorem chainTmpl_box (K : CKind) : (chainTmpl K).all (yzBox 2) = true := by
  have hc : ∀ c ∈ Tile.Construction.Chain.Chain.chainTurns K,
      Segments.InReg (-100) 100 2 30 (-20) 20 c := by
    cases K <;> simp [Tile.Construction.Chain.Chain.chainTurns, Segments.InReg]
  refine List.all_eq_true.mpr fun e he => ?_
  have hr := SegmentCorners.polyline_inReg hc _ (tmpl_cell_mem he)
  unfold Segments.InReg at hr
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hr
  exact decide_eq_true ⟨h3, h4, h5, h6⟩

theorem resetTail_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetTail_cells he
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

theorem resetHead_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetHead_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem colT_box (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Bool) :
    (Tile.Construction.Probe.Reset.colT p s).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := colT_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem pgeomK_box (g : ℕ) :
    (pgeomK g).all (fun q => decide (-1 ≤ q.2.1 ∧ q.2.1 ≤ 30 ∧ -20 ≤ q.2.2 ∧ q.2.2 ≤ 20)) = true :=
  List.all_eq_true.mpr fun q hq => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := pgeomK_slab hq
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

/-! The race bridge is the serial chain along `bridgeCells` (`Native.bridgeTiles`), turned to
side `j` (`sideEntry`); its box is read off the cells of that rule. -/

/-! ## 3. The schedule's height and depth -/

theorem chainRouteIdx_box : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · have hb := List.all_eq_true.mp (chainTmpl_box part.1) t ht
        simp only [yzBox, decide_eq_true_eq] at hb
        simp only [addKey, Tile.Construction.Chain.Chain.Entry.cell,
            Tile.Construction.Chain.Chain.col]
        omega
      · exact chainRouteIdx_box L e h

theorem probePassIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (v : Key)
    (s0 : Tile.Construction.Prefix.Q6serGen.PState)
    (word : List Bool) (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 30 ∧ v.2.2 - 20 ≤ e.1.2.2 ∧
      e.1.2.2 ≤ v.2.2 + 20 := by
  have he' : e ∈ passKeys (fun s b => (Tile.Construction.Prefix.Q6serGen.pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (Tile.Construction.Prefix.Q6serGen.pgeoOf p s b)).zip
          (Tile.Construction.Prefix.Q6serGen.pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_box (Tile.Construction.Prefix.Q6serGen.pgeoOf p s' b')) u.1
      hg
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  omega

theorem resetIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [entryIdx, Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · have he' : e ∈ passKeys (fun _ _ => false)
        (fun s _ => shiftEntries (Tile.Construction.Chain.Chain.col (-(n:ℤ)))
          ((Tile.Construction.Probe.Reset.colT p s).map entryIdx))
        (fun k => Tile.Construction.Chain.Chain.col k) true (List.replicate (n + 1) false) := hCols
    obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
      mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
    simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    have hb := List.all_eq_true.mp (colT_box p s') w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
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

/-! The residue columns are literal tables; their profile (`resCol_profile`) is read off the
corners of their boxes (`Tile.Construction.Seed.LaneVacant.resCol_facts`).
The chain pieces are polylines through their turning points, so where a piece runs against that
profile is read off its consecutive corners (`SegmentCorners.polyline_pairsIn`), with no cell
enumerated. -/

/-- **The residue profile**: every residue cell has `x ≤ 3`, `z ≥ -1`, depth at most `122`
(`z ≤ 4` at depth `122`), and depth at most `116` outside the first column. -/
theorem resCol_profile (b f : Bool) :
    (resCol b f).all (fun ρ => decide (ρ.1 ≤ 3 ∧ -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧
      (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) ∧ (f = true ∨ ρ.2.1 ≤ 116))) = true := by
  refine List.all_eq_true.mpr fun ρ h => decide_eq_true ?_
  obtain ⟨⟨-, h1⟩, h2, h3, h4, h5, -⟩ := Tile.Construction.Seed.LaneVacant.resCol_facts h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem resCol_bounds {b f : Bool} {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ resCol b f) :
    ρ.1 ≤ 3 ∧ -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) ∧
      (f = true ∨ ρ.2.1 ≤ 116) := by
  have h' := List.all_eq_true.mp (resCol_profile b f) ρ h
  exact of_decide_eq_true h'

/-- The end residue cells have depth at most `115` and `z ≥ -1`. -/
theorem resEnd_bounds {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ resEnd) : ρ.2.1 ≤ 115 ∧ -1 ≤ ρ.2.2 := by
  have hall : resEnd.all (fun ρ => decide (ρ.2.1 ≤ 115 ∧ -1 ≤ ρ.2.2)) = true := by
    decide +kernel
  have h' := List.all_eq_true.mp hall ρ h
  exact of_decide_eq_true h'

theorem allRes_bounds {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ allRes) :
    -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) := by
  simp only [allRes, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2⟩ := resEnd_bounds h
    exact ⟨h2, by omega, by omega⟩

theorem not_yzHit {t : ℤ × ℤ × ℤ × ℕ} {ρ : ℤ × ℤ × ℤ}
    (h : t.2.1 + 114 ≠ ρ.2.1 ∨ t.2.2.1 ≠ ρ.2.2) : (!yzHit t ρ) = true := by
  unfold yzHit
  rcases h with h | h <;> rw [beq_false_of_ne h] <;> simp

/-- A template cell at depth `y ≥ 9`, below `z = -1`, or at depth `8` above `z = 4`, meets no
residue cell's depth and height. -/
theorem allRes_quiet {t : ℤ × ℤ × ℤ × ℕ}
    (h : 9 ≤ t.2.1 ∨ t.2.2.1 ≤ -2 ∨ (t.2.1 = 8 ∧ 5 ≤ t.2.2.1)) :
    allRes.all (fun ρ => !yzHit t ρ) = true :=
  List.all_eq_true.mpr fun ρ hρ => by
    obtain ⟨h1, h2, h3⟩ := allRes_bounds hρ
    exact not_yzHit (by omega)

theorem tmpl_regions {K : CKind} {rs : List SegmentCorners.Bounds}
    (hK : SegmentCorners.PairsIn rs (Tile.Construction.Chain.Chain.chainTurns K))
        {t : ℤ × ℤ × ℤ × ℕ}
    (ht : t ∈ chainTmpl K) : ∃ r ∈ rs, SegmentCorners.InBounds r (t.1, t.2.1, t.2.2.1) :=
  SegmentCorners.polyline_pairsIn _ hK _ (tmpl_cell_mem ht)

/-- A piece whose corners run, pair by pair, in regions of quiet cells is quiet. -/
theorem quiet_of_regions {K : CKind} {rs : List SegmentCorners.Bounds}
    (hK : SegmentCorners.PairsIn rs (Tile.Construction.Chain.Chain.chainTurns K))
    (hrs : ∀ q : ℤ × ℤ × ℤ, (∃ r ∈ rs, SegmentCorners.InBounds r q) →
      9 ≤ q.2.1 ∨ q.2.2 ≤ -2 ∨ (q.2.1 = 8 ∧ 5 ≤ q.2.2)) : quietK K = true := by
  unfold quietK
  exact List.all_eq_true.mpr fun t ht => allRes_quiet (hrs _ (tmpl_regions hK ht))

/-- A piece whose cells lie at depth `y ≥ 9`, or at depth `y ≥ 8` east of `x = 29` or above
`z = 4`, meets the first residue column only west of it and no other residue cell. -/
theorem fm_of_regions {K : CKind} {rs : List SegmentCorners.Bounds}
    (hK : SegmentCorners.PairsIn rs (Tile.Construction.Chain.Chain.chainTurns K))
    (hrs : ∀ q : ℤ × ℤ × ℤ, (∃ r ∈ rs, SegmentCorners.InBounds r q) →
      9 ≤ q.2.1 ∨ (8 ≤ q.2.1 ∧ 30 ≤ q.1) ∨ (8 ≤ q.2.1 ∧ 5 ≤ q.2.2)) : fmK K = true := by
  unfold fmK
  refine List.all_eq_true.mpr fun t ht => ?_
  have h : 9 ≤ t.2.1 ∨ (8 ≤ t.2.1 ∧ 30 ≤ t.1) ∨ (8 ≤ t.2.1 ∧ 5 ≤ t.2.2.1) :=
    hrs _ (tmpl_regions hK ht)
  rw [Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun ρ hρ => not_yzHit ?_
    have hy : ρ.2.1 ≤ 116 := by
      rcases List.mem_append.mp hρ with hρ | hρ
      · rcases List.mem_append.mp hρ with hρ | hρ
        · exact (resCol_bounds hρ).2.2.2.2.resolve_left (by simp)
        · exact (resCol_bounds hρ).2.2.2.2.resolve_left (by simp)
      · have := (resEnd_bounds hρ).1
        omega
    omega
  · refine List.all_eq_true.mpr fun ρ hρ => ?_
    have hb : ρ.1 ≤ 3 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) := by
      rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨h1, -, h3, h4, -⟩ := resCol_bounds hρ
        exact ⟨h1, h3, h4⟩
      · obtain ⟨h1, -, h3, h4, -⟩ := resCol_bounds hρ
        exact ⟨h1, h3, h4⟩
    rcases (show (t.2.1 + 114 ≠ ρ.2.1 ∨ t.2.2.1 ≠ ρ.2.2) ∨ ρ.1 < t.1 by omega) with hn | hx
    · rw [not_yzHit hn, Bool.true_or]
    · rw [decide_eq_true hx, Bool.or_true]

theorem quiet_HE : quietK .HE = true :=
  quiet_of_regions (rs := [(-100, 100, 9, 100, -100, 100), (-100, 100, 8, 100, 6, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_Q : quietK .Q = true :=
  quiet_of_regions (rs := [(-100, 100, 17, 100, -100, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_TC : quietK .TC = true :=
  quiet_of_regions (rs := [(-100, 100, 9, 100, -100, 100), (-100, 100, -100, 100, -100, -2)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_W : quietK .W = true :=
  quiet_of_regions (rs := [(-100, 100, 17, 100, -100, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_HS : quietK .HS = true :=
  quiet_of_regions (rs := [(-100, 100, 17, 100, -100, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem fm_F : fmK .F = true :=
  fm_of_regions
    (rs := [(-100, 100, 9, 100, -100, 100), (30, 100, 8, 100, -100, 100),
      (-100, 100, 8, 100, 5, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem fm_M : fmK .M = true :=
  fm_of_regions
    (rs := [(-100, 100, 9, 100, -100, 100), (30, 100, 8, 100, -100, 100),
      (-100, 100, 8, 100, 5, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem p_P : pK = true := by
  unfold pK
  refine List.all_eq_true.mpr fun t ht => ?_
  have h : -1 ≤ t.1 ∧ 2 ≤ t.2.1 := by
    have hq := tmpl_regions (rs := [(-1, 100, 2, 100, -100, 100)])
      (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
        Tile.Construction.Chain.Chain.chainTurns]) ht
    simp [SegmentCorners.InBounds, Segments.InReg] at hq
    omega
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true h.1, List.all_eq_true.mpr fun ρ hρ => not_yzHit ?_⟩
  have := (resEnd_bounds hρ).1
  omega

theorem resCol_x (b f : Bool) : (resCol b f).all (fun ρ => decide (ρ.1 ≤ 3)) = true :=
  List.all_eq_true.mpr fun _ h => decide_eq_true (resCol_bounds h).1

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
        simp [addKey, Tile.Construction.Chain.Chain.Entry.cell, Tile.Construction.Chain.Chain.col]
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

end Tile.Construction.Intake.LaneExtra

#print axioms Tile.Construction.Intake.LaneExtra.chain_not_resCell