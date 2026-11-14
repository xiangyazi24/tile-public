/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6serRetFrame
public import Tile.Section4.Round3.P5DiagnosticInitialMaterial
import all Tile.Section4.Round3.Q6serGen.Templates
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
import all Init.Prelude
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
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Finset.SDiff
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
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
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Finset.Image
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# The delivered Q6SER schedule writes the initial CHAIN/PROBE material

The CHAIN and its row-zero PROBE/reset ledger start from a finite occupied
requirement `initialOccNeed C M ds`.  This module proves that, for every
delivered Q6SER word in the ABI, every such cell except the inherited
DRP/head stop `cp 0 (-1,8,4)` is written by the actual Q6SER schedule in the
chain-anchored frame `qFrame C`, and that the stop itself is not a Q6SER
write.  The BACKWRITE reader `cbPos C M` of RET is also written.

The proof never expands a word.  It uses

* finite checks on the seven fixed Q6SER geometries (`qgeom 0 … qgeom 6`) and
  on the emitted transition table (`qgeoOf`, `qcls`, `qpost`, `qdelta`);
* a station classification for the delivered grammar: stations before the
  trigger are ordinary (class 0), the station with the trigger suffix is the
  BACKWRITE trigger, and every later station is a copying tail station
  (class 1, geometry 5 for `0` and 6 for `1`);
* an affine lift: the station with `j` unread bits sits at column `C+1-j`.

Producer table (columns `a = C-M`, trigger column `T = a+3`):

| requirement | producer |
|---|---|
| qfork `cp (C+2) (-1,1,0)` | last station's fork `(31,1,0)` |
| guides `cp j (-1,8,6)`, `1 ≤ j ≤ C+2` | station `j-1`, local `(31,8,6)` |
| DRP stop `cp 0 (-1,8,4)` | inherited; not a Q6SER write |
| seal west `cp a (-2,18,-15)` | trigger `(-98,18,-15)` |
| seal marks at `a+1 … a+3` | trigger `(-67|-35|-3,18,-16)` |
| seal marks at `a+4 … C+1` | tail marker `(-3,18,-16)` |
| read guards at `a … a+3` (bits `1000`) | trigger `(-94,17,-14)`, `(-62|-30|2,19,-14)` |
| read guards at `a+4 … C+1` | tail double store of the copied bit |
| reset head guard `cp a (-1,25,-10)` | trigger `(-97,25,-10)` |
| RET reader `cbPos` | trigger `(-96,20,-15)` |
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serChainMaterial

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverQ6ser (q6serDriver localMoves localMoves_fst order_parts
  q6ser_writes)
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.Q6serWord (qrun bitSym sepSym)
open Tile.Section4.Round3.Q6serTriggerWord
open Tile.Section4.Round3.Q6serTriggerRead (delivered_trigger_read)
open Tile.Section4.Round3.Q6serBackwriteProducer
  (passSchedule_station_hits backwriteCell backwrite_mem)
open Tile.Section4.Round3.Q6serRetFrame
open Tile.Section4.Round3.ProbeRowTransport (shiftPlacement offset_passSchedule
  mem_offset_stations_iff)
open Tile.Section4.Round3.ProbeRowFrame (rowOffset rowDriver rowParity rowOffset_of_coupling
  tail_length_of_coupling rowDriver_origin)
open Tile.Section4.Round3.ProbeWord (probeWord rowWord)
open Tile.Section4.Round3.ProbeRowReset (posCell pgCells cellPos_posCell)
open Tile.Section4.Round3.ProbeLedgerChainSeparation (initialReadCells frameCell)
open Tile.Section4.Round3.ProbeRowsAllCuts (resetHeadGuard initialVacantReserve)
open Tile.Section4.Round3.P5DiagnosticInitialMaterial

/-! ## The Q6SER schedule in the chain frame -/

/-- The Q6SER driver placed in the chain-anchored frame. -/
abbrev qDriver (C : ℕ) : Driver 3 Label := q6serDriver.offset (qFrame C)

/-- The actual Q6SER placements of a row `w`, in the chain frame. -/
def qSchedule (S : System 3 Label) (C : ℕ) (w : List Bool) : List S.Placement :=
  (qDriver C).passSchedule S qInitial w

/-- The cells written by the Q6SER schedule. -/
def qCells (S : System 3 Label) (C : ℕ) (w : List Bool) : Finset (Position 3) :=
  ((qSchedule S C w).map (fun pl => pl.position)).toFinset

/-- The inherited DRP/head stop of the chain, `cp 0 (-1,8,4)`. -/
def drpStop : Position 3 := pos (-1) 8 4

/-- The B-corner reader of RET in the chain frame. -/
def cbPos (C M : ℕ) : Position 3 :=
  Position.translate (retBase C M)
    (PassDriverReturnGenerated.cellPos PassDriverReturn.cbCell)

/-- The cells of a Q6SER station geometry as lattice triples. -/
def qgCells (g : ℕ) : List Cell := (qgeom g).map posCell

/-- The station template's positions are its shared geometry. -/
theorem qgeom_eq (s : QState) (b : Bool) :
    (localMoves s b).map Prod.fst = qgeom (qgeoOf s b) := by
  have hlen := (PassDriverQ6ser.stationSides_parts s b).2.2.2.2.2.1
  rw [localMoves_fst]
  unfold qtemplate
  rw [List.map_fst_zip (le_of_eq hlen)]

/-- Station `j` of the Q6SER row sits at column `C+1-j` of the chain frame. -/
theorem q_station_frame (C j : ℕ) (p : Position 3) :
    Position.translate (qFrame C) (Position.translate (q6serDriver.origin j) p) =
      cp ((C : ℤ) + 1 - j) (posCell p) := by
  funext i
  fin_cases i <;>
    simp [qFrame, Position.translate_apply, Driver.origin_apply, q6serDriver, cp,
      cellPos, addCell, col, posCell, pos] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- Every Q6SER placement is a geometry cell of one of its stations, at the
station's column. -/
theorem qSchedule_geometry {S : System 3 Label} {C : ℕ} {w : List Bool}
    {pl : S.Placement} (h : pl ∈ qSchedule S C w) :
    ∃ t ∈ q6serDriver.stations qInitial w, ∃ c ∈ qgCells (qgeoOf t.1 t.2.1),
      pl.position = cp ((C : ℤ) + 1 - t.2.2.length) c := by
  unfold qSchedule qDriver at h
  rw [offset_passSchedule] at h
  obtain ⟨pl0, h0, rfl⟩ := List.mem_map.mp h
  obtain ⟨t, ht, q, hq, rfl⟩ := (q6serDriver.mem_passSchedule S qInitial w pl0).mp h0
  refine ⟨t, ht, posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ qgeom (qgeoOf t.1 t.2.1) := by
      rw [← qgeom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · change Position.translate (qFrame C)
      (Position.translate (q6serDriver.origin t.2.2.length) q.1) = _
    exact q_station_frame C _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every geometry cell of every station is written, at the station's column. -/
theorem qSchedule_hit (S : System 3 Label) (C : ℕ) (w : List Bool)
    (t : QState × Bool × List Bool) (ht : t ∈ q6serDriver.stations qInitial w)
    (p : Position 3) (hp : p ∈ qgeom (qgeoOf t.1 t.2.1)) :
    ∃ pl ∈ qSchedule S C w, pl.position = cp ((C : ℤ) + 1 - t.2.2.length) (posCell p) := by
  obtain ⟨pl, hpl, hpos⟩ := passSchedule_station_hits q6serDriver S w qInitial t ht p
    (by change p ∈ (localMoves t.1 t.2.1).map Prod.fst; rw [qgeom_eq]; exact hp)
  refine ⟨shiftPlacement S (qFrame C) pl, ?_, ?_⟩
  · unfold qSchedule qDriver
    rw [offset_passSchedule]
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  · change Position.translate (qFrame C) pl.position = _
    rw [hpos]
    exact q_station_frame C _ _

/-! ## Generic station bookkeeping -/

section Stations

variable {d : ℕ} {L : Type*} [DecidableEq L] (D : Driver d L)

/-- A station's symbol and unread suffix form a suffix of the row. -/
theorem stations_suffix (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : (t.2.1 :: t.2.2) <:+ w := by
  obtain ⟨pre, h⟩ := D.mem_stations s w t ht
  exact ⟨pre, h.symm⟩

/-- Two stations of a row with the same unread length are equal. -/
theorem stations_unique (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlen : t.2.2.length = t'.2.2.length) : t = t' := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
      · rfl
      · have := D.stations_length_lt _ _ _ ht'
        simp only at hlen
        omega
      · have := D.stations_length_lt _ _ _ ht
        simp only at hlen
        omega
      · exact ih _ ht ht'

/-- A station with a shorter unread suffix is read after `t`. -/
theorem stations_later (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlt : t'.2.2.length < t.2.2.length) : t' ∈ D.stations (D.step t.1 t.2.1) t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht
      · rcases ht' with rfl | ht'
        · simp at hlt
        · exact ht'
      · rcases ht' with rfl | ht'
        · have := D.stations_length_lt _ _ _ ht
          simp only at hlt
          omega
        · exact ih _ ht ht'

/-- Every unread length below the row length has its station. -/
theorem stations_exists (s : D.State) (w : List Bool) (j : ℕ) (hj : j < w.length) :
    ∃ t ∈ D.stations s w, t.2.2.length = j := by
  induction w generalizing s with
  | nil => simp at hj
  | cons b w ih =>
      by_cases h : j = w.length
      · exact ⟨(s, b, w), by rw [Driver.stations_cons]; exact List.mem_cons_self, h.symm⟩
      · obtain ⟨t, ht, hl⟩ := ih (D.step s b) (by simp only [List.length_cons] at hj; omega)
        exact ⟨t, by rw [Driver.stations_cons]; exact List.mem_cons_of_mem _ ht, hl⟩

end Stations

/-- Two equally long suffixes of the same list are equal. -/
theorem suffix_eq_of_length {l₁ l₂ l : List Bool} (h₁ : l₁ <:+ l) (h₂ : l₂ <:+ l)
    (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  rw [List.suffix_iff_eq_drop] at h₁ h₂
  rw [h₁, h₂, hlen]

/-! ## Finite facts about the Q6SER table -/

/-- Geometry determines station class: 0–3 ordinary, 4 trigger, 5–6 tail. -/
def qgeoClassB (s : QState) (b : Bool) : Bool :=
  decide (qgeoOf s b < 7) &&
  (!decide (qgeoOf s b ≤ 3) || decide (qcls s b = 0)) &&
  (!decide (qgeoOf s b = 4) || decide (qcls s b = 2)) &&
  (!decide (5 ≤ qgeoOf s b) || decide (qcls s b = 1))

theorem qgeoClassB_all (s : QState) : ∀ b, qgeoClassB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem qgeo_class (s : QState) (b : Bool) :
    qgeoOf s b < 7 ∧ (qgeoOf s b ≤ 3 → qcls s b = 0) ∧
      (qgeoOf s b = 4 → qcls s b = 2) ∧ (5 ≤ qgeoOf s b → qcls s b = 1) := by
  have h := qgeoClassB_all s b
  simp only [qgeoClassB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hg; rcases h2 with h2 | h2
    · exact absurd hg h2
    · exact h2
  · intro hg; rcases h3 with h3 | h3
    · exact absurd hg h3
    · exact h3
  · intro hg; rcases h4 with h4 | h4
    · exact absurd hg h4
    · exact h4

/-- Every `qpost` state other than `BAD` is a copying tail station. -/
def qtailB (s : QState) (b : Bool) : Bool :=
  !qpost s || decide (s = .q_BAD) ||
    (decide (qcls s b = 1) && decide ((qdelta s b).1 = b) &&
      decide (qgeoOf s b = if b then 6 else 5))

theorem qtailB_all (s : QState) : ∀ b, qtailB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem qtail_fact (s : QState) (b : Bool) (hp : qpost s = true) (hbad : s ≠ .q_BAD) :
    qcls s b = 1 ∧ (qdelta s b).1 = b ∧ qgeoOf s b = if b then 6 else 5 := by
  have h := qtailB_all s b
  simp only [qtailB, hp, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hbad
  · exact ⟨h.1.1, h.1.2, h.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- `qpost` persists along a row. -/
theorem qpost_stations (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hs : qpost s = true) (ht : t ∈ q6serDriver.stations s w) : qpost t.1 = true := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hs
      · exact ih (qdelta s b).2 ((order_parts s b).1 hs) ht

set_option backward.isDefEq.respectTransparency false in
/-- The final state of a row is the final state of the run from any station. -/
theorem qrun_station (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations s w) :
    (qrun s w).2 = (qrun t.1 (t.2.1 :: t.2.2)).2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih (qdelta s b).2 ht

/-- `BAD` is absorbing. -/
theorem qrun_bad (w : List Bool) : (qrun .q_BAD w).2 = .q_BAD := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      change (qrun (qdelta .q_BAD b).2 w).2 = _
      cases b <;> exact ih

/-- A row whose run ends in a `DONE` state never enters `BAD`. -/
theorem stations_not_bad (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hdone : qdone (qrun s w).2 = true) (ht : t ∈ q6serDriver.stations s w) :
    t.1 ≠ QState.q_BAD := by
  intro hbad
  rw [qrun_station s w t ht, hbad, qrun_bad] at hdone
  exact absurd hdone (by decide)

/-! ## Station classification on the delivered grammar -/

section Delivered

variable (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- The trigger station. -/
abbrev trig (ds : List Bool) : QState × Bool × List Bool :=
  ((.q_BODY_15_0_p00 : QState), false, triggerSuffix ds)

/-- The trigger suffix is a suffix of the delivered word. -/
theorem triggerSuffix_suffix :
    triggerSuffix ds <:+ deliveredWord d0 d1 mark c fs body ds := by
  refine ⟨wordPrefix d0 d1 mark c fs body ++ [false, false, false], ?_⟩
  rw [deliveredWord_split]
  simp [triggerSuffix, sepSym, List.append_assoc]

/-- **Station classification.** On the delivered grammar, the station with
the trigger suffix is the trigger; every earlier station is ordinary (class
0); every later station is a copying tail station in a non-`BAD` state. -/
theorem station_class (hfs : fs.length = 14) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial (deliveredWord d0 d1 mark c fs body ds)) :
    (t.2.2.length = (triggerSuffix ds).length → t = trig ds) ∧
    (t.2.2.length < (triggerSuffix ds).length →
      qpost t.1 = true ∧ t.1 ≠ QState.q_BAD) ∧
    ((triggerSuffix ds).length < t.2.2.length → qcls t.1 t.2.1 = 0) := by
  have htr := delivered_trigger_read d0 d1 mark c fs hfs body ds
  refine ⟨fun h => stations_unique q6serDriver _ _ t _ ht htr h, ?_, ?_⟩
  · intro hlt
    have hlater := stations_later q6serDriver _ _ _ t htr ht hlt
    have hpost : qpost (qdelta .q_BODY_15_0_p00 false).2 = true := by decide
    refine ⟨qpost_stations _ _ t hpost hlater, ?_⟩
    exact stations_not_bad _ _ t (deliveredWord_done d0 d1 mark c fs hfs body ds) ht
  · intro hlt
    by_contra hcls
    have hlater := stations_later q6serDriver _ _ t _ ht htr hlt
    have hp := qpost_stations _ _ _ ((order_parts t.1 t.2.1).2.1 hcls) hlater
    change qpost QState.q_BODY_15_0_p00 = true at hp
    exact absurd hp (by decide)

/-- Geometry locates the station relative to the trigger. -/
theorem station_geometry_region (hfs : fs.length = 14)
    (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial (deliveredWord d0 d1 mark c fs body ds)) :
    qgeoOf t.1 t.2.1 < 7 ∧
    (qgeoOf t.1 t.2.1 ≤ 3 → (triggerSuffix ds).length < t.2.2.length) ∧
    (qgeoOf t.1 t.2.1 = 4 → t.2.2.length = (triggerSuffix ds).length) ∧
    (5 ≤ qgeoOf t.1 t.2.1 → t.2.2.length < (triggerSuffix ds).length ∧
      (t.2.1 = true ↔ qgeoOf t.1 t.2.1 = 6) ∧ (t.2.1 :: t.2.2) <:+ triggerSuffix ds) := by
  obtain ⟨hlt7, h03, h4, h56⟩ := qgeo_class t.1 t.2.1
  obtain ⟨hEq, hLt, hGt⟩ := station_class d0 d1 mark c fs body ds hfs t ht
  have htrig_cls : qcls (.q_BODY_15_0_p00 : QState) false = 2 := by decide
  have hlt_cls : t.2.2.length < (triggerSuffix ds).length → qcls t.1 t.2.1 = 1 ∧
      qgeoOf t.1 t.2.1 = if t.2.1 then 6 else 5 := by
    intro h
    obtain ⟨hp, hb⟩ := hLt h
    obtain ⟨h1, -, h3⟩ := qtail_fact t.1 t.2.1 hp hb
    exact ⟨h1, h3⟩
  refine ⟨hlt7, ?_, ?_, ?_⟩
  · intro hg
    have h0 := h03 hg
    rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
    · rw [(hlt_cls h).1] at h0; exact absurd h0 (by decide)
    · rw [hEq h] at h0; rw [htrig_cls] at h0; exact absurd h0 (by decide)
    · exact h
  · intro hg
    have h2 := h4 hg
    rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
    · rw [(hlt_cls h).1] at h2; exact absurd h2 (by decide)
    · exact h
    · rw [hGt h] at h2; exact absurd h2 (by decide)
  · intro hg
    have h1 := h56 hg
    have hlt : t.2.2.length < (triggerSuffix ds).length := by
      rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
      · exact h
      · rw [hEq h] at h1; rw [htrig_cls] at h1; exact absurd h1 (by decide)
      · rw [hGt h] at h1; exact absurd h1 (by decide)
    refine ⟨hlt, ?_, ?_⟩
    · have hg' := (hlt_cls hlt).2
      cases hb : t.2.1 <;> simp [hb] at hg' ⊢ <;> omega
    · have hsw := stations_suffix q6serDriver _ _ t ht
      exact List.suffix_of_suffix_length_le hsw
        (triggerSuffix_suffix d0 d1 mark c fs body ds)
        (by simp only [List.length_cons]; omega)

end Delivered

/-! ## Finite template facts -/

/-- Every Q6SER geometry carries the guide cell `(31,8,6)`. -/
theorem guide_checked (g : Fin 7) : pos 31 8 6 ∈ qgeom g := by
  fin_cases g <;> decide +kernel

theorem guide_mem (s : QState) (b : Bool) : pos 31 8 6 ∈ qgeom (qgeoOf s b) :=
  guide_checked ⟨_, (qgeo_class s b).1⟩

/-- Both tail geometries carry the Q6SEAL marker `(-3,18,-16)`. -/
theorem marker_checked : pos (-3) 18 (-16) ∈ qgeom 5 ∧ pos (-3) 18 (-16) ∈ qgeom 6 := by
  constructor <;> decide +kernel

/-- The BACKWRITE material of the trigger geometry, in its station frame. -/
def triggerMaterial : List (Position 3) :=
  [pos (-98) 18 (-15), pos (-97) 25 (-10), pos (-96) 20 (-15),
   pos (-67) 18 (-16), pos (-35) 18 (-16), pos (-3) 18 (-16),
   pos (-94) 17 (-14), pos (-62) 19 (-14), pos (-30) 19 (-14), pos 2 19 (-14)]

/-- Every BACKWRITE material cell belongs to the trigger geometry. -/
theorem triggerMaterial_checked :
    triggerMaterial.all (fun p => decide (p ∈ qgeom 4)) = true := by
  decide +kernel

theorem trigger_geo : qgeoOf .q_BODY_15_0_p00 false = 4 := (rfl)

theorem trigger_mem {p : Position 3} (hp : p ∈ triggerMaterial) :
    p ∈ qgeom (qgeoOf .q_BODY_15_0_p00 false) := by
  rw [trigger_geo]
  simpa using List.all_eq_true.mp triggerMaterial_checked p hp

/-! ## Gate 2: occupancy coverage -/

section Coverage

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- The probe row's input word is `1000` followed by the trigger suffix. -/
theorem probeWord_eq_trigger :
    true :: ProbeRowFrame.probeTail ds 0 =
      [true, false, false, false] ++ triggerSuffix ds := by
  simp [ProbeRowFrame.probeTail, probeWord, rowWord, triggerSuffix,
    Q6serTriggerWord.probeTail, probeBits, sepSym, ProbeWord.endSym,
    Q6serTriggerWord.endSym]

/-- A trigger material cell is written at the trigger column `C+1-|ts|`. -/
theorem trigger_hit (hfs : fs.length = 14) (u : Cell) (hu : cellPos u ∈ triggerMaterial) :
    ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds),
      pl.position = cp ((C : ℤ) + 1 - (triggerSuffix ds).length) u := by
  obtain ⟨pl, hpl, hpos⟩ := qSchedule_hit S C _ (trig ds)
    (delivered_trigger_read d0 d1 mark c fs hfs body ds) _ (trigger_mem hu)
  refine ⟨pl, hpl, ?_⟩
  rw [hpos]
  obtain ⟨x, y, z⟩ := u
  rfl

/-- The probe stations of row zero: bit, and suffix relation to the trigger. -/
theorem probe_station_bit
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (t : (PassDriverProbe.probeDriver .even).State × Bool × List Bool)
    (ht : t ∈ (PassDriverProbe.probeDriver .even).stations pInitial
      (true :: ProbeRowFrame.probeTail ds 0)) :
    t.2.2.length ≤ M + 1 ∧
    (t.2.2.length = M + 1 → t.2.1 = true) ∧
    (M - 2 ≤ t.2.2.length → t.2.2.length ≤ M → t.2.1 = false) ∧
    (t.2.2.length < M - 2 → (t.2.1 :: t.2.2) <:+ triggerSuffix ds) := by
  have hpw := probeWord_eq_trigger ds
  have hts : (triggerSuffix ds).length + 2 = M := triggerSuffix_length_add_two M ds hlen
  have hsuf := stations_suffix (PassDriverProbe.probeDriver .even) _ _ t ht
  rw [hpw] at hsuf
  have hlt := (PassDriverProbe.probeDriver .even).stations_length_lt _ _ t ht
  rw [hpw] at hlt
  simp only [List.length_append, List.length_cons, List.length_nil] at hlt
  have hd := List.suffix_iff_eq_drop.mp hsuf
  have hL : ([true, false, false, false] ++ triggerSuffix ds).length -
      (t.2.1 :: t.2.2).length = M + 1 - t.2.2.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [hL] at hd
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro h
    have hi : M + 1 - t.2.2.length = 0 := by omega
    rw [hi] at hd
    simp only [List.drop_zero, List.cons_append, List.cons.injEq] at hd
    exact hd.1
  · intro h1 h2
    have hi : M + 1 - t.2.2.length = 1 ∨ M + 1 - t.2.2.length = 2 ∨
        M + 1 - t.2.2.length = 3 := by omega
    rcases hi with hi | hi | hi <;> rw [hi] at hd <;>
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.nil_append,
        List.cons.injEq] at hd <;> exact hd.1
  · intro h
    exact List.suffix_of_suffix_length_le hsuf (List.suffix_append _ _)
      (by simp only [List.length_cons]; omega)

/-- A geometry cell of a station, rewritten to any column/offset pair with the
same absolute x coordinate. -/
theorem hit_cp (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial w) (x y z : ℤ)
    (hp : pos x y z ∈ qgeom (qgeoOf t.1 t.2.1)) (a x' : ℤ)
    (h : 32 * ((C : ℤ) + 1 - t.2.2.length) + x = 32 * a + x') :
    ∃ pl ∈ qSchedule S C w, pl.position = cp a (x', y, z) := by
  obtain ⟨pl, hpl, hpos⟩ := qSchedule_hit S C w t ht _ hp
  refine ⟨pl, hpl, ?_⟩
  rw [hpos]
  exact cp_shift _ _ _ _ _ _ h

/-- A BACKWRITE material cell, rewritten to any column/offset pair. -/
theorem trig_cp (hfs : fs.length = 14) (x y z : ℤ) (hp : pos x y z ∈ triggerMaterial)
    (a x' : ℤ) (h : 32 * ((C : ℤ) + 1 - (triggerSuffix ds).length) + x = 32 * a + x') :
    ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds),
      pl.position = cp a (x', y, z) :=
  hit_cp S C _ (trig ds) (delivered_trigger_read d0 d1 mark c fs hfs body ds) x y z
    (trigger_mem hp) a x' h

/-- The row-zero read guard of a probe station, in the chain frame. -/
theorem read_pos (hlen : (probeWord (rowWord ds 0)).length = M + 2) (b : Bool) (j : ℕ) :
    Position.translate (rowOffset C M ds 0)
      (Position.translate ((PassDriverProbe.probeDriver .even).origin j) (readGuard b)) =
      cp ((C : ℤ) + 1 - j) (2, if b then 17 else 19, -14) := by
  rw [rowOffset_of_coupling C M ds hlen 0]
  cases b <;> funext i <;> fin_cases i <;>
    simp [readGuard, Position.translate_apply, Driver.origin_apply,
      PassDriverProbe.probeDriver, cp, cellPos, addCell, col, pos] <;> ring

/-- The first reset head guard, in the chain frame. -/
theorem headGuard_pos (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    resetHeadGuard C M ds 0 = cp ((C : ℤ) - M) (-1, 25, -10) := by
  unfold resetHeadGuard
  rw [rowOffset_of_coupling C M ds hlen 0, tail_length_of_coupling M ds hlen 0]
  funext i
  fin_cases i <;>
    simp [rowParity, Position.translate_apply, Driver.origin_apply,
      PassDriverProbe.probeDriver, cp, cellPos, addCell, col, pos] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- **Gate 2, occupancy.** For every delivered word, every initial occupied
requirement of CHAIN and the row-zero PROBE ledger is the inherited DRP stop or
a cell written by the actual Q6SER schedule. -/
theorem delivered_occ_covered (hfs : fs.length = 14)
    (hC : (deliveredWord d0 d1 mark c fs body ds).length = C + 2)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∀ p ∈ initialOccNeed C M ds, p = drpStop ∨
      ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds), pl.position = p := by
  have hts : (triggerSuffix ds).length + 2 = M := triggerSuffix_length_add_two M ds hlen
  have htsw := (triggerSuffix_suffix d0 d1 mark c fs body ds).length_le
  rw [hC] at htsw
  have station_at : ∀ j : ℕ, j < C + 2 → ∃ t ∈ q6serDriver.stations qInitial
      (deliveredWord d0 d1 mark c fs body ds), t.2.2.length = j := by
    intro j hj
    exact stations_exists q6serDriver _ _ j (by rw [hC]; exact hj)
  intro p hp
  simp only [initialOccNeed, Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with (hb | hr) | hg
  · -- chain blockers
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    obtain ⟨k, a, hR, rfl⟩ := blockers_inv hu
    change cp a (bCell k) = drpStop ∨ ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds),
      pl.position = cp a (bCell k)
    cases k <;> simp only [RB] at hR
    · -- qfork: the last station's fork
      obtain ⟨t, ht, hl⟩ := station_at 0 (by omega)
      have hfork : pos 31 1 0 ∈ qgeom (qgeoOf t.1 t.2.1) := by
        rw [← qgeom_eq, localMoves_fst]
        exact (PassDriverQ6ser.stationSides_parts t.1 t.2.1).2.1
      right
      exact hit_cp S C _ t ht 31 1 0 hfork a (-1) (by rw [hl]; push_cast; omega)
    · -- guides
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = C + 2 - a := ⟨(C + 2 - a).toNat,
        Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨t, ht, hl⟩ := station_at j (by omega)
      right
      exact hit_cp S C _ t ht 31 8 6 (guide_mem _ _) a (-1) (by rw [hl]; omega)
    · -- the inherited DRP stop
      left
      rw [hR]
      simp [cp, cellPos, addCell, col, drpStop, bCell]
    · -- seal marks
      right
      by_cases hlo : a ≤ (C : ℤ) - M + 3
      · have hcase : a = (C : ℤ) - M + 1 ∨ a = (C : ℤ) - M + 2 ∨ a = (C : ℤ) - M + 3 := by
          omega
        rcases hcase with h | h | h
        · exact trig_cp S C d0 d1 mark c fs body ds hfs (-67) 18 (-16)
            (by simp [triggerMaterial]) a (-3) (by omega)
        · exact trig_cp S C d0 d1 mark c fs body ds hfs (-35) 18 (-16)
            (by simp [triggerMaterial]) a (-3) (by omega)
        · exact trig_cp S C d0 d1 mark c fs body ds hfs (-3) 18 (-16)
            (by simp [triggerMaterial]) a (-3) (by omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = C + 1 - a := ⟨(C + 1 - a).toNat,
          Int.toNat_of_nonneg (by omega)⟩
        obtain ⟨t, ht, hl⟩ := station_at j (by omega)
        obtain ⟨hp, hbad⟩ := (station_class d0 d1 mark c fs body ds hfs t ht).2.1
          (by rw [hl]; omega)
        have hg := (qtail_fact t.1 t.2.1 hp hbad).2.2
        have hmark : pos (-3) 18 (-16) ∈ qgeom (qgeoOf t.1 t.2.1) := by
          rw [hg]
          cases t.2.1
          · exact marker_checked.1
          · exact marker_checked.2
        exact hit_cp S C _ t ht (-3) 18 (-16) hmark a (-3) (by rw [hl]; omega)
    · -- seal west blocker
      right
      exact trig_cp S C d0 d1 mark c fs body ds hfs (-98) 18 (-15)
        (by simp [triggerMaterial]) a (-2) (by omega)
  · -- row-zero read guards
    right
    obtain ⟨t', ht', hq⟩ := mem_listUnion.mp hr
    rw [Finset.mem_singleton] at hq
    subst hq
    have ht0 : t' ∈ (PassDriverProbe.probeDriver .even).stations pInitial
        (true :: ProbeRowFrame.probeTail ds 0) :=
      (mem_offset_stations_iff (PassDriverProbe.probeDriver .even) (rowOffset C M ds 0)
        _ _ t').mp ht'
    rw [read_pos C M ds hlen]
    obtain ⟨hmax, hhead, hsep, htail⟩ := probe_station_bit M ds hlen t' ht0
    by_cases h1 : t'.2.2.length = M + 1
    · rw [hhead h1, h1]
      exact trig_cp S C d0 d1 mark c fs body ds hfs (-94) 17 (-14)
        (by simp [triggerMaterial]) _ 2 (by omega)
    by_cases h2 : M - 2 ≤ t'.2.2.length
    · rw [hsep h2 (by omega)]
      have hcase : t'.2.2.length = M ∨ t'.2.2.length = M - 1 ∨ t'.2.2.length = M - 2 := by
        omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hcase with h | h | h <;> rw [h]
      · exact trig_cp S C d0 d1 mark c fs body ds hfs (-62) 19 (-14)
          (by simp [triggerMaterial]) _ 2 (by omega)
      · exact trig_cp S C d0 d1 mark c fs body ds hfs (-30) 19 (-14)
          (by simp [triggerMaterial]) _ 2 (by omega)
      · exact trig_cp S C d0 d1 mark c fs body ds hfs 2 19 (-14)
          (by simp [triggerMaterial]) _ 2 (by omega)
    · have hlt : t'.2.2.length < M - 2 := by omega
      obtain ⟨t, ht, hl⟩ := station_at t'.2.2.length (by omega)
      have hlt' : t.2.2.length < (triggerSuffix ds).length := by omega
      obtain ⟨hp, hbad⟩ := (station_class d0 d1 mark c fs body ds hfs t ht).2.1 hlt'
      obtain ⟨hcls, hcopy, -⟩ := qtail_fact t.1 t.2.1 hp hbad
      have hsq : (t.2.1 :: t.2.2) <:+ triggerSuffix ds :=
        List.suffix_of_suffix_length_le (stations_suffix q6serDriver _ _ t ht)
          (triggerSuffix_suffix d0 d1 mark c fs body ds)
          (by simp only [List.length_cons]; omega)
      have hbit : t.2.1 = t'.2.1 := by
        have := suffix_eq_of_length hsq (htail hlt) (by simp [hl])
        exact (List.cons.inj this).1
      have hstore' : pos 2 (if t.2.1 then 17 else 19) (-14) ∈ qgeom (qgeoOf t.1 t.2.1) := by
        have h := ((q6ser_writes t.1 t.2.1).2.2 hcls).1
        rw [qgeom_eq, hcopy] at h
        generalize t.2.1 = b at h ⊢
        cases b <;> simpa [probeStore] using h
      rw [← hbit]
      exact hit_cp S C _ t ht 2 _ (-14) hstore' _ 2 (by rw [hl])
  · -- the first reset head guard
    right
    rw [hg, headGuard_pos C M ds hlen]
    exact trig_cp S C d0 d1 mark c fs body ds hfs (-97) 25 (-10)
      (by simp [triggerMaterial]) _ (-1) (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- **Gate 2, RET reader.** The BACKWRITE of the delivered trigger writes the
RET B-corner reader `cbPos C M`. -/
theorem delivered_cb_hit (hfs : fs.length = 14)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds), pl.position = cbPos C M := by
  obtain ⟨pl, hpl, hpos⟩ := passSchedule_station_hits q6serDriver S
    (deliveredWord d0 d1 mark c fs body ds) qInitial _
    (delivered_trigger_read d0 d1 mark c fs hfs body ds) backwriteCell backwrite_mem
  refine ⟨shiftPlacement S (qFrame C) pl, ?_, ?_⟩
  · unfold qSchedule qDriver
    rw [offset_passSchedule]
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  · change Position.translate (qFrame C) pl.position = cbPos C M
    rw [hpos]
    exact backwrite_eq_ret_cb C M ds hlen

end Coverage

/-! ## The inherited stop is not a Q6SER write -/

/-- No Q6SER geometry meets the DRP stop cell at any column offset. -/
theorem drp_checked (g : Fin 7) : sepX (fun _ => true) (qgCells g) [(-1, 8, 4)] = true := by
  fin_cases g <;> decide +kernel

theorem drpStop_eq : drpStop = cp 0 (-1, 8, 4) := by
  simp [cp, cellPos, addCell, col, drpStop]

/-- **Gate 2, the stop.** The DRP stop is never written by a Q6SER row, for
any input word: it is an inherited requirement. -/
theorem drpStop_not_mem_qCells (S : System 3 Label) (C : ℕ) (w : List Bool) :
    drpStop ∉ qCells S C w := by
  intro h
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨t, -, u, hu, hpu⟩ := qSchedule_geometry hpl
  have hne := sepX_sound (drp_checked ⟨_, (qgeo_class t.1 t.2.1).1⟩) hu
    (List.mem_singleton_self _) (a := (C : ℤ) + 1 - t.2.2.length) (b := 0) rfl
  exact hne (hpu.symm.trans (hpos.trans drpStop_eq))


/-- The inherited stop is an initial occupied requirement (the CHAIN's DRP blocker). -/
theorem drpStop_mem_initialOccNeed (C M : ℕ) (ds : List Bool) :
    drpStop ∈ initialOccNeed C M ds := by
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨addCell (col 0) (bCell .drp), ?_, ?_⟩
  · simp [blockers]
  · rw [drpStop_eq]
    rfl

/-- **Gate 2, exact partition.** On the delivered-word domain, the initial
occupied requirements not written by Q6SER are exactly the inherited stop. -/
theorem delivered_occ_partition (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool)
    (c : List (Bool × Bool)) (fs : List (Bool × List (Bool × Bool)))
    (body : List BodySymbol) (ds : List Bool) (hfs : fs.length = 14)
    (hC : (deliveredWord d0 d1 mark c fs body ds).length = C + 2)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    initialOccNeed C M ds \ qCells S C (deliveredWord d0 d1 mark c fs body ds) = {drpStop} := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hnq⟩
    rcases delivered_occ_covered S C M d0 d1 mark c fs body ds hfs hC hlen p hp with
      h | ⟨pl, hpl, hpos⟩
    · exact h
    · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pl, hpl, hpos⟩)) hnq
  · rintro rfl
    exact ⟨drpStop_mem_initialOccNeed C M ds, drpStop_not_mem_qCells S C _⟩

#print axioms qSchedule_geometry
#print axioms qSchedule_hit
#print axioms station_class
#print axioms station_geometry_region
#print axioms probe_station_bit
#print axioms delivered_occ_covered
#print axioms delivered_cb_hit
#print axioms drpStop_not_mem_qCells
#print axioms delivered_occ_partition

end

end Tile.Section4.Round3.Q6serChainMaterial
