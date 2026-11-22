/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.StockCodes
import all Tile.Construction.Passes.Fup.PieceGenerated
import Tile.Construction.Passes.Fup.TypedRows
import Tile.Construction.Passes.Fup.StockG
import all Init.Prelude
import all Init.Data.Nat.Lemmas
import all Init.Data.Nat.Bitwise.Basic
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Init.Data.Int.DivMod.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.WF
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Array.DecidableEq
import all Init.Omega.Constraint
import all Init.Data.List.FinRange
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core

@[expose] public section


/-!
# FUP route checks transport from pass `0` to every pass: the assembly

The row condition comes from the generator (`Tile.Construction.Passes.Fup.StockG.rowShift_censusG`,
G4's `rowShiftG_census`); the transport itself is in `Tile.Construction.Passes.Fup.RouteShiftBase`.
The route-check modules decide pass `0` only.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.SeamTables
open Tile.Construction.Passes.Fup.TypedTables (stationT)
open Tile.Construction.Passes.Fup.TypedRows (headT_row_lt stationT_lu_cell segT_row_ne_lu
  firstT_row_ne_lu headT_row_ne_lu)

private theorem headLast_lt (p : Bool) : (headLast 0 p).row < 876 := by
  have hm : headLast 0 p ∈ headTable 0 p := by
    rw [← headBody_append 0 p]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨e', he', h⟩ := List.mem_map.mp hm
  rw [← h]
  cases p
  · exact headT_row_lt .even e' he'
  · exact headT_row_lt .odd e' he'

/-- The launch `zm` exception is harmless at `e` with blockers `occupied`: either `e` is not
a launch tile or its `zm` neighbour is a blocker. -/
def excCoveredB (occupied : List Cell) (e : Entry) : Bool :=
  (e.row != launchRow 0 false && e.row != launchRow 0 true) ||
    decide (cellNbr e.cell zm ∈ occupied)

theorem shiftOK_of_rowShift {n : ℕ} {occupied : List Cell} {e : Entry}
    (hr : ∀ d, launchZmB e.row d = true ∨ RowShiftDir n e.row d)
    (hc : excCoveredB occupied e = true) : ShiftOK n occupied e := by
  intro d
  rcases hr d with hz | h
  · simp only [launchZmB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hz
    obtain ⟨rfl, hl⟩ := hz
    left
    simp only [excCoveredB, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    rcases hc with ⟨h0, h1⟩ | hc
    · rcases hl with hl | hl
      · exact absurd hl h0
      · exact absurd hl h1
    · exact hc
  · exact Or.inr h

theorem shiftOK_body (j : Fin 9) {occupied : List Cell} {e : Entry} (he : e ∈ bodyEntries)
    (hc : excCoveredB occupied e = true) : ShiftOK (876 * j.val) occupied e := by
  have hr : e.row < 876 := bodyEntries_row_lt e he
  have hne := bodyEntries_row_ne e he
  exact shiftOK_of_rowShift
    (Tile.Construction.Passes.Fup.StockG.rowShift_censusG j.val e.row hr
        (Or.inr ⟨by omega, hne.1, hne.2⟩)) hc

theorem shiftOK_headLast (j : Fin 9) (p : Bool) (hj8 : j.val < 8) {occupied : List Cell}
    (hc : excCoveredB occupied (headLast 0 p) = true) :
    ShiftOK (876 * j.val) occupied (headLast 0 p) :=
  shiftOK_of_rowShift
    (Tile.Construction.Passes.Fup.StockG.rowShift_censusG j.val (headLast 0 p).row (headLast_lt p)
        (Or.inl (by omega))) hc

/-! ## The blockers of every route family cover the launch exception -/

/-- Off the LU rows `0`, `433` an entry is covered. -/
theorem excCovered_of_row (occupied : List Cell) {e : Entry} (h0 : e.row ≠ 0) (h433 : e.row ≠ 433) :
    excCoveredB occupied e = true := by
  have a : (e.row != 0) = true := bne_iff_ne.mpr h0
  have b : (e.row != 433) = true := bne_iff_ne.mpr h433
  show ((e.row != 0 && e.row != 433) || decide (cellNbr e.cell zm ∈ occupied)) = true
  rw [a, b]
  rfl

/-- An entry whose `zm` neighbour is a blocker is covered. -/
theorem excCovered_of_nbr {occupied : List Cell} {e : Entry} (h : cellNbr e.cell zm ∈ occupied) :
    excCoveredB occupied e = true := by
  unfold excCoveredB
  rw [decide_eq_true h, Bool.or_true]

/-- A route entry (no LU row) is covered by any blockers. -/
theorem excCovered_route (occupied : List Cell) {l : List Entry}
    (h : ∀ e ∈ l, e.row ≠ 0 ∧ e.row ≠ 433) : l.all (excCoveredB occupied) = true :=
  List.all_eq_true.mpr fun e he => excCovered_of_row occupied (h e he).1 (h e he).2

/-- A station entry at an LU row is the launch `(-1,1,1)`, whose `zm` neighbour `(-1,1,0)` is a
station blocker. -/
theorem excCovered_station (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b final : Bool) :
    (stationT q b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
          true := by
  refine List.all_eq_true.mpr fun (e : Entry) he => ?_
  by_cases hr : e.row = 0 ∨ e.row = 433
  · obtain ⟨h1, h2, h3⟩ := stationT_lu_cell q b e he hr
    apply excCovered_of_nbr
    have hc : e.cell = ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
      show (e.1, e.2.1, e.2.2.1) = _
      rw [h1, h2, h3]
    have hz : cellNbr ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) zm = ((-1 : ℤ), (1 : ℤ), (0 : ℤ)) := by
      first | rfl | decide
    rw [hc, hz]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))
  · exact excCovered_of_row _ (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h))

private theorem covered_fast :
    (∀ p b final : Bool, (stationTable 0 p b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
        true) ∧
    (∀ p east final : Bool, (segTable 0 p east).all
      (excCoveredB [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (prefixTable 0 p).all
      (excCoveredB [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (headTable 0 p).all (excCoveredB [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]) =
      true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p b final
    cases p <;> cases b
    · exact excCovered_station .even false final
    · exact excCovered_station .even true final
    · exact excCovered_station .odd false final
    · exact excCovered_station .odd true final
  · intro p east final
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne_lu .even false e' he'
    · exact segT_row_ne_lu .even true e' he'
    · exact segT_row_ne_lu .odd false e' he'
    · exact segT_row_ne_lu .odd true e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne_lu .even e' he'
    · exact firstT_row_ne_lu .odd e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact headT_row_ne_lu .even e' he'
    · exact headT_row_ne_lu .odd e' he'

theorem shiftOK_station (j : Fin 9) (p b final : Bool) :
    ∀ e ∈ stationTable 0 p b, ShiftOK (876 * j.val)
      [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))] e := by
  intro e he
  apply shiftOK_body j _ (List.all_eq_true.mp (covered_fast.1 p b final) e he)
  cases p <;> cases b <;> simp only [bodyEntries, List.mem_append, he, true_or, or_true]

theorem shiftOK_seg (j : Fin 9) (p east final : Bool) :
    ∀ e ∈ segTable 0 p east, ShiftOK (876 * j.val)
      [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      e := by
  intro e he
  apply shiftOK_body j _ (List.all_eq_true.mp (covered_fast.2.1 p east final) e he)
  cases p <;> cases east <;> simp only [bodyEntries, List.mem_append, he, true_or, or_true]

theorem shiftOK_prefix (j : Fin 9) (p : Bool) :
    ∀ e ∈ prefixTable 0 p, ShiftOK (876 * j.val)
      [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] e := by
  intro e he
  apply shiftOK_body j _ (List.all_eq_true.mp (covered_fast.2.2.1 p) e he)
  cases p <;> simp only [bodyEntries, List.mem_append, he, true_or, or_true]

theorem shiftOK_headBody (j : Fin 9) (p : Bool) :
    ∀ e ∈ (headTable 0 p).dropLast,
      ShiftOK (876 * j.val) [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] e := by
  intro e he
  apply shiftOK_body j _
    (List.all_eq_true.mp (covered_fast.2.2.2 p) e (List.dropLast_subset _ he))
  have he' : e ∈ headBody 0 p := he
  cases p <;> simp only [bodyEntries, List.mem_append, he', true_or, or_true]

theorem shiftOK_head (j : Fin 9) (p : Bool) (hj : j.val < 8) :
    ∀ e ∈ headTable 0 p, ShiftOK (876 * j.val) [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] e := by
  intro e he
  have hc := List.all_eq_true.mp (covered_fast.2.2.2 p) e he
  rw [← headBody_append, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · exact shiftOK_headBody j p e he
  · exact shiftOK_headLast j p hj hc

end Tile.Construction.Passes.Fup.RouteShift
