/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowFrame
public import Tile.Construction.Passes.Declared
public import Tile.ATAM.ResidueLedger

@[expose] public section


/-!
# Positional effects and reset requirements for the PROBE row ledger

Effects contain the exact scheduled placements, excluding the exposed handoff.
The reset requirement uses the fork, guides, and head guard from `ResetCut`,
together with its scheduled vacancies and exit vacancy. The singleton frontier
is separate: a positional ledger does not certify enabled moves.

These adapters do not assert cross-generation separation or initial support.
Those facts must establish coverage before `CutNeed.holds_of_ledger` can be
used at a later entry.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RowLedger

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset
open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-! ## Exact effects and endpoint transport -/

/-- The exact positional effect of a schedule: every listed cell is written,
and no other cell is assigned to this stage. -/
def scheduleEffect {d : ℕ} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (schedule : List S.Placement) : Effect d where
  mayWrite := (schedule.map (·.position)).toFinset
  mustWrite := (schedule.map (·.position)).toFinset
  must_subset := le_refl _

/-- The exact effect of row `k`, in the physical frame fixed by the chain
endpoint. The final handoff belongs to the following stage. -/
def probeEffect (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) : Effect 3 where
  mayWrite := (rowDriver n m ds k).passCells S pInitial true (probeTail ds k)
  mustWrite := (rowDriver n m ds k).passCells S pInitial true (probeTail ds k)
  must_subset := le_refl _

/-- The reset schedule translated to the physical origin of its current row. -/
def resetScheduleAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) :
    List S.Placement :=
  (resetSchedule S p r).map (fun pl => ⟨Position.translate v pl.position, pl.tile⟩)

/-- The translated reset writes exactly its tail, column pass and head path;
the next row's LU handoff is excluded. -/
def resetEffectAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) : Effect 3 :=
  scheduleEffect S (resetScheduleAt S v p r)

/-! ## Reset entry needs -/

/-- The finite positional part of the translated reset cut. Guides range over
all `r+1` stations, including both the head and final station. -/
def resetNeedAt (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ) : CutNeed 3 where
  occupied := {Position.translate v (pos 31 1 0)} ∪
    (Finset.range (r + 1)).image (fun j => Position.translate v
      (Position.translate ((probeDriver p).origin j) (pos 31 8 6))) ∪
    {Position.translate v (Position.translate ((probeDriver p).origin r) (pos (-1) 8 4))}
  vacant := ((resetScheduleAt S v p r).map (·.position)).toFinset ∪
    {Position.translate v (resetExit p r).1}

end Tile.Construction.Probe.RowLedger
