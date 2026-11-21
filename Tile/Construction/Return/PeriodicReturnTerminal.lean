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
public import Tile.Construction.Return.PeriodicReturnTerminalSelf
public import Mathlib.Tactic.SplitIfs

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Return

/-- Every serial terminal query has precisely the next source role. -/
theorem terminal_unique (i : Fin 35) (r : Role)
    (h : typedFaces r (terminalNextInDir i) = some (.terminal (i.val + 1))) :
    r = .terminal ⟨i.val + 1, by omega⟩ := by
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile, terminalNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile, terminalNextInDir] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile, terminalNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      apply congrArg Role.terminal
      apply Fin.ext
      exact terminal_self_unique i j h


end Tile.Construction.Return.PeriodicReturnFibres

#print axioms Tile.Construction.Return.PeriodicReturnFibres.terminal_unique
