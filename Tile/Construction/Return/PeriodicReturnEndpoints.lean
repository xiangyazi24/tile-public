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

/-- The actual continuePort endpoint has a unique forward source role. -/
theorem continue_unique (r : Role)
    (h : typedFaces r yp = some .continuePort) :
    r = .middle ⟨0, by decide⟩ := by
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      apply congrArg Role.middle
      apply Fin.ext
      simp only [typedFaces, middleTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

/-- The actual stopPort endpoint has a unique forward source role. -/
theorem stop_unique (r : Role)
    (h : typedFaces r xp = some .stopPort) :
    r = .terminal ⟨0, by decide⟩ := by
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      apply congrArg Role.terminal
      apply Fin.ext
      simp only [typedFaces, terminalTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

/-- The actual fromHead endpoint has a unique forward source role. -/
theorem fromHead_unique (r : Role)
    (h : typedFaces r zp = some .fromHead) :
    r = .entrance ⟨0, by decide⟩ := by
  cases r with
  | entrance j =>
      apply congrArg Role.entrance
      apply Fin.ext
      simp only [typedFaces, entranceTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

/-- The final direct-return port has no forward receiver inside this family;
the actual CHAIN successor is the separately classified odd seal cap. -/
theorem toQ0_forward_absent (r : Role) : typedFaces r xp ≠ some .toQ0 := by
  intro h
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork => simpa [typedFaces, forkTile, xm, xp, ym, yp, zm, zp] using h
  | middle j =>
      simp only [typedFaces, middleTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Return.PeriodicReturnFibres

#print axioms Tile.Construction.Return.PeriodicReturnFibres.continue_unique

#print axioms Tile.Construction.Return.PeriodicReturnFibres.stop_unique

#print axioms Tile.Construction.Return.PeriodicReturnFibres.fromHead_unique

#print axioms Tile.Construction.Return.PeriodicReturnFibres.toQ0_forward_absent
