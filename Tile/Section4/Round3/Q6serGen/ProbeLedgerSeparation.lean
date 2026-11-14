/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED PROBE LEDGER SEPARATION. DO NOT EDIT BY HAND. -/
module
public import Tile.Section4.Round3.ProbeRowChainData

@[expose] public section


set_option autoImplicit false

/-!
# Finite geometry for the PROBE row/reset history

Immediate probe-to-reset and successor-probe checks are imported from
`ProbeRowReset` and `ProbeRowChainData`.  This leaf supplies the missing
probe-to-next-reset and reset-to-next-reset checks.  The Python replica is
`check_probe_ledger_separation.py`; it checks the same finite classes and
column constraints directly against the pinned geometry constructors.

The reset tail and first column sit at column zero, middle columns are
strictly west, and the head is at the westmost column.  The admissibility
predicates retain those distinctions.  Reset exits occur only in required
vacancy, never in the reset's writes.  Read guards and parents belong to
occupied needs and are not added to the vacancy footprint.

Every relevant local y coordinate lies in `[-1,25]`, so a gap of two or
more generations separates all column translates.  These statements concern
row/reset history; the initial Q6SER chain requires its own coupled-domain
separation theorem.
-/

namespace Tile.Section4.Round3.Q6serGen.ProbeLedgerSeparation

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeRowReset (pgCells)
open Tile.Section4.Round3.ProbeRowChain (upCell)

/-- Reset geometry classes: tail, first column, middle column, head, exit.
Only classes `0..3` are writes; class `4` is the unplaced reset handoff.
The natural-number index lets the same list serve both finite domains. -/
def resetClassCells (p : Parity) : ℕ → List Cell
  | 0 => (resetTail p).map Entry.cell
  | 1 => (colT p true).map Entry.cell
  | 2 => (colT p false).map Entry.cell
  | 3 => (resetHead p).map Entry.cell
  | 4 => [(nextLu p).cell]
  | _ => []

/-- Permitted target-column offsets for a probe station followed by a reset.
The tail is east of every station; the head and exit are west of every station. -/
def probeResetColumns (k : ℕ) (d : ℤ) : Bool :=
  if k = 0 then decide (0 ≤ d)
  else if k = 3 ∨ k = 4 then decide (d ≤ 0)
  else true

/-- The only restrictions needed between successive resets: a middle column
cannot share the tail's column, and no column can lie west of the head. -/
def resetResetColumns (k k' : ℕ) (d : ℤ) : Bool :=
  if k = 2 ∧ k' = 0 then decide (d ≠ 0)
  else if k = 3 ∧ (k' = 1 ∨ k' = 2) then decide (0 ≤ d)
  else true

/-- Every probe geometry misses each required-vacant class of the following
generation's reset at all column offsets admitted by the schedule. -/
theorem probe_next_reset_sep (p : Parity) (g : Fin 8) (k : Fin 5) :
    sepX (probeResetColumns k) (pgCells g)
      ((resetClassCells p k).map upCell) = true := by
  cases p <;> revert g k <;> decide +kernel

/-- Every actual reset-write class misses the next reset's required-vacant
classes at the permitted offsets.  The prior reset exit is excluded. -/
theorem reset_next_reset_sep (p p' : Parity) (k : Fin 4) (k' : Fin 5) :
    sepX (resetResetColumns k k') (resetClassCells p k)
      ((resetClassCells p' k').map upCell) = true := by
  cases p <;> cases p' <;> fin_cases k <;> fin_cases k' <;> decide +kernel

/-- The common y interval for all row/reset writes and required-vacant cells. -/
def yBounds (c : Cell) : Bool := decide ((-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25)

/-- All eight probe geometries have the uniform y bounds. -/
theorem probe_y_checked (g : Fin 8) : (pgCells g).all yBounds = true := by
  fin_cases g <;> decide +kernel

/-- The reset pieces and their handoff have the same uniform y bounds. -/
theorem reset_y_checked (p : Parity) (k : Fin 5) :
    (resetClassCells p k).all yBounds = true := by
  cases p <;> fin_cases k <;> decide +kernel

/-- The probe final handoff also lies in the interval. -/
theorem final_y_checked : yBounds (31, 2, 0) = true := by decide +kernel

/-- Read back the kernel certificate as inequalities for a probe cell. -/
theorem probe_y_bounds (g : Fin 8) (c : Cell) (hc : c ∈ pgCells g) :
    (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := List.all_eq_true.mp (probe_y_checked g) c hc
  simpa only [yBounds, decide_eq_true_eq] using h

/-- Read back the kernel certificate as inequalities for a reset need cell. -/
theorem reset_y_bounds (p : Parity) (k : Fin 5) (c : Cell)
    (hc : c ∈ resetClassCells p k) : (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := List.all_eq_true.mp (reset_y_checked p k) c hc
  simpa only [yBounds, decide_eq_true_eq] using h

/-- Move a local cell upward by any number of generations. -/
def raiseCell (h : ℕ) (c : Cell) : Cell := (c.1, c.2.1 + 17 * (h : ℤ), c.2.2)

/-- Uniform separation for every generation gap at least two, independently
of station columns.  The y bounds give `25 < -1 + 17 * h`. -/
theorem distant_cells_ne (a b : ℤ) (c d : Cell) (h : ℕ)
    (hc : c.2.1 ≤ 25) (hd : (-1 : ℤ) ≤ d.2.1) (hh : 2 ≤ h) :
    cp a c ≠ cp b (raiseCell h d) := by
  intro heq
  have hy := congrArg (fun q : Position 3 => q 1) heq
  simp only [cp, cellPos_one, addCell, col, raiseCell, zero_add] at hy
  omega

#print axioms probe_next_reset_sep
#print axioms reset_next_reset_sep
#print axioms probe_y_checked
#print axioms reset_y_checked
#print axioms distant_cells_ne

end Tile.Section4.Round3.Q6serGen.ProbeLedgerSeparation
