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
public import Tile.Section4.Round3.PeriodicReturnSpelling
public import Mathlib.Tactic.SplitIfs

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralReturn

/-- The repeated merge label receives forward only at the fork. -/
theorem forkIn_unique (r : Role)
    (h : typedFaces r zm = some .forkIn) : r = .fork := by
  cases r with
  | fork => rfl
  | entrance j =>
      simp only [typedFaces, entranceTile, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

/-- The reverse merge face genuinely has two source-role receivers. -/
theorem forkIn_reverse (r : Role) :
    typedFaces r zp = some .forkIn ↔
      r = .entrance ⟨34, by decide⟩ ∨ r = .middle ⟨34, by decide⟩ := by
  constructor
  · intro h
    cases r with
    | entrance j =>
        left
        simp only [Role.entrance.injEq, Fin.ext_iff]
        simp only [typedFaces, entranceTile, tile2] at h
        split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
    | fork => simpa [typedFaces, forkTile, xm, xp, ym, yp, zm, zp] using h
    | middle j =>
        right
        simp only [Role.middle.injEq, Fin.ext_iff]
        simp only [typedFaces, middleTile, tile2] at h
        split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
    | terminal j =>
        simp only [typedFaces, terminalTile, tile2] at h
        split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  · rintro (rfl | rfl)
    · exact entrance_fork_bond.1
    · exact middle_fork_bond.1


end Tile.Section4.Round3.PeriodicReturnFibres

#print axioms Tile.Section4.Round3.PeriodicReturnFibres.forkIn_unique

#print axioms Tile.Section4.Round3.PeriodicReturnFibres.forkIn_reverse
