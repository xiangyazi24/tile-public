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

/-- Every serial entrance query has precisely the next source role. -/
theorem entrance_unique (i : Fin 34) (r : Role)
    (h : typedFaces r (entranceNextInDir i) = some (.entrance (i.val + 1))) :
    r = .entrance ⟨i.val + 1, by omega⟩ := by
  cases r with
  | entrance j =>
      simp only [Role.entrance.injEq, Fin.ext_iff]
      simp only [typedFaces, entranceTile, entranceNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp] <;> omega
  | fork =>
      simp only [typedFaces, forkTile, entranceNextInDir] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile, entranceNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile, entranceNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]


end Tile.Construction.Return.PeriodicReturnFibres
#print axioms Tile.Construction.Return.PeriodicReturnFibres.entrance_unique
