/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED PROBE LEDGER SEPARATION. DO NOT EDIT BY HAND. -/
module
public import Tile.Construction.Probe.ResetClassBoxes

@[expose] public section


set_option autoImplicit false

/-!
# Finite geometry for the PROBE row/reset history

Immediate probe-to-reset and successor-probe checks are imported from
`Tile.Construction.Probe.RowReset` and `Tile.Construction.Probe.RowChainData`.  This leaf supplies the missing
probe-to-next-reset and reset-to-next-reset checks.  The Python replica is
`check_probe_ledger_separation.py`; it checks the same finite classes and
column constraints directly against the pinned geometry constructors.

The reset tail and first column sit at column zero, middle columns are
strictly west, and the head is at the westmost column.  The admissibility
predicates retain those distinctions.  Reset exits occur only in required
vacancy, never in the reset's writes.  Read guards and parents belong to
occupied needs and are not added to the vacancy footprint.

Each check is a check on the corner boxes of both sides
(`Tile.Construction.Probe.ResetClassBoxes`, covers from `Tile.Construction.Probe.RowReset` and `Tile.Construction.Probe.ResetBoxes`);
no cell of either side is listed.

Every relevant local y coordinate lies in `[-1,25]`, so a gap of two or
more generations separates all column translates.  These statements concern
row/reset history; the initial Q6SER chain requires its own coupled-domain
separation theorem.
-/

namespace Tile.Construction.Prefix.ReaderProbeLedgerSeparation
open Tile.Construction.Prefix.Q6serGen

open Tile.ATAM Tile.Geometry
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset
open Tile.Construction.Probe.RowReset (pgCells pgCells_covers)
open Tile.Construction.Probe.RowChain (upCell)
open Tile.Construction.Probe.ResetBoxes (tail_covers head_covers)
open Tile.Checker.SegmentBoxes (Cover)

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

/-- Each reset class is covered by the corner boxes of its source path
(`Tile.Construction.Probe.ResetClassBoxes.classBoxes`). -/
theorem resetClass_covers (p : Parity) (k : Fin 5) :
    Cover (resetClassCells p k) (Tile.Construction.Probe.ResetClassBoxes.classBoxes k) := by
  fin_cases k
  · exact tail_covers p
  · exact col_covers p true
  · exact col_covers p false
  · exact head_covers p
  · exact cover_single ((-1, 18, 1) : Cell)

/-- Every probe geometry misses each required-vacant class of the following
generation's reset at all column offsets admitted by the schedule: the station
boxes miss the class boxes (`Tile.Construction.Probe.ResetClassBoxes.probe_class_boxes`). -/
theorem probe_next_reset_sep (p : Parity) (g : Fin 8) (k : Fin 5) :
    sepX (probeResetColumns k) (pgCells g)
      ((resetClassCells p k).map upCell) = true :=
  sepX_of_covers (pgCells_covers g)
    (Tile.Construction.Probe.ResetClassBoxes.up_covers (resetClass_covers p k))
    (Tile.Construction.Probe.ResetClassBoxes.probe_class_boxes k)

/-- Every actual reset-write class misses the next reset's required-vacant
classes at the permitted offsets.  The prior reset exit is excluded.  The class
boxes are apart (`Tile.Construction.Probe.ResetClassBoxes.class_class_boxes`). -/
theorem reset_next_reset_sep (p p' : Parity) (k : Fin 4) (k' : Fin 5) :
    sepX (resetResetColumns k k') (resetClassCells p k)
      ((resetClassCells p' k').map upCell) = true :=
  sepX_of_covers (resetClass_covers p k.castSucc)
    (Tile.Construction.Probe.ResetClassBoxes.up_covers (resetClass_covers p' k'))
    (Tile.Construction.Probe.ResetClassBoxes.class_class_boxes k k')

/-- The common y interval for all row/reset writes and required-vacant cells. -/
def yBounds (c : Cell) : Bool := decide ((-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25)

/-- All eight probe geometries have the uniform y bounds: their boxes do
(`Tile.Construction.Probe.ResetClassBoxes.probeBoxes_y`). -/
theorem probe_y_checked (g : Fin 8) : (pgCells g).all yBounds = true :=
  Tile.Construction.Probe.ResetClassBoxes.all_y_of_cover (pgCells_covers g) Tile.Construction.Probe.ResetClassBoxes.probeBoxes_y

/-- The reset pieces and their handoff have the same uniform y bounds: their
boxes do (`Tile.Construction.Probe.ResetClassBoxes.classBoxes_y`). -/
theorem reset_y_checked (p : Parity) (k : Fin 5) :
    (resetClassCells p k).all yBounds = true :=
  Tile.Construction.Probe.ResetClassBoxes.all_y_of_cover (resetClass_covers p k)
    (Tile.Construction.Probe.ResetClassBoxes.classBoxes_y k)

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

#print axioms probe_next_reset_sep
#print axioms reset_next_reset_sep
#print axioms probe_y_checked
#print axioms reset_y_checked

end Tile.Construction.Prefix.ReaderProbeLedgerSeparation
