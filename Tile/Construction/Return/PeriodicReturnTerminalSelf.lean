/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual periodic-return source receiver fibres at Tile pin 602169ee.
Proofs split symbolic constructor conditions, never an installed stock table.
Compilation status and matching source hash are recorded separately.
-/
module
public import Tile.Construction.Return.PeriodicReturnSpelling
public import Mathlib.Tactic.SplitIfs

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Return

/-- Terminal-to-terminal index decoding, separated from foreign-role exclusion. -/
theorem terminal_self_unique (i : Fin 35) (j : Fin 36)
    (h : terminalTile j (terminalNextInDir i) = some (.terminal (i.val + 1))) :
    j.val = i.val + 1 := by
  simp only [terminalTile, terminalNextInDir] at h
  split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp] <;> omega

end Tile.Construction.Return.PeriodicReturnFibres
#print axioms Tile.Construction.Return.PeriodicReturnFibres.terminal_self_unique
