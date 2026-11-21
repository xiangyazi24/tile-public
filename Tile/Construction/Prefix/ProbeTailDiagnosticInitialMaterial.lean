/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowsRegionalComplete

@[expose] public section


set_option autoImplicit false

/-!
# Finite initial material for the diagnostic crop

The initial chain and row-zero ledger need occupied and vacant positions, not
a history of the 211,013-cell crop. Concrete generated files can check short
position lists in chunks. The frontier is a separate attachment certificate;
occupancy and vacancy alone do not establish it.
-/

namespace Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.ATAM Tile.Geometry
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.LedgerChainSeparation
open Tile.Construction.Probe.RowsAllCuts

/-- Chain blockers that must already be occupied. -/
def chainBlockerPos (n m : ℕ) : Finset (Position 3) :=
  ((blockers n m).map cellPos).toFinset

/-- Chain route and exposed handoff that must initially be vacant. -/
def chainVacantPos (n m : ℕ) : Finset (Position 3) :=
  ((walkMoves n m ++ [exitMove n m]).map (·.1)).toFinset

/-- All initial occupied requirements used by the chain and row-zero ledger. -/
def initialOccNeed (n m : ℕ) (ds : List Bool) : Finset (Position 3) :=
  (chainBlockerPos n m ∪ initialReadCells n m ds) ∪
    {resetHeadGuard n m ds 0}

/-- All initial vacancy requirements, including the finite future reserve. -/
def initialVacNeed (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    Finset (Position 3) :=
  chainVacantPos n m ∪ initialVacantReserve S n m ds

end Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial
