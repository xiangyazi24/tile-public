/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual production oldFork support and source-key separation.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No catalogue membership or deletion predicate is needed by these lemmas.
-/
module
public import Tile.Section4.U4.P5ForkReplacementDesign
public import Tile.Section4.Round3.PeriodicReturnSupport
public import Tile.Section4.Round3.WorkingResetSupport

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.RepairKeySupport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.P5ForkReplacementDesign
open Tile.Section4.Round3.Q6StructuralReturn (zm)
open Tile.Section4.Round3.PeriodicReturnFibres (TwoSupported)

/-- The inverse direction action fixes the downward face for every quarter turn. -/
theorem dirPerm_symm_zm (q : QuarterTurn) :
    (FrameAction.dirPerm q).symm zm = zm := by
  cases q <;> rfl

/-- Exact production frame transport at the fixed downward face. -/
theorem frozen_zm (j : Fin 4) (t : PhysicalTile 3 String) :
    FrozenFrames.tile j t zm = (t zm).map (FrozenFrames.label j) := by
  rw [FrozenFrames.tile_apply, dirPerm_symm_zm]

/-- No label or support approximation is used in this rotated-face identity. -/
theorem oldFork_rot_apply (j : Fin 4) (p : Bool) (d : Direction 3) :
    oldFork j p (Race55Source.rot j d) =
      (Q6InventoryRepair.sideZeroFork (sourceFork p) d).map
        (FrozenFrames.label j) := by
  simp only [oldFork, FrozenFrames.tile, Equiv.symm_apply_apply]

theorem oldFork_rot_xm (j : Fin 4) (p : Bool) :
    oldFork j p (Race55Source.rot j Race55Source.xm) =
      some (FrozenFrames.label j (Race55Source.baseSpell (.guideFork p))) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_yp (j : Fin 4) (p : Bool) :
    oldFork j p (Race55Source.rot j Race55Source.yp) =
      some (FrozenFrames.label j
        (Race55Source.baseSpell (.resetTerminal p) ++ "#side0")) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_zp (j : Fin 4) (p : Bool) :
    oldFork j p (Race55Source.rot j Race55Source.zp) =
      some (FrozenFrames.label j (Race55Source.baseSpell (.launchNorth p))) := by
  rw [oldFork_rot_apply]
  rfl

/-- The old deletion key has no downward port in any actual physical frame. -/
theorem oldFork_zm (j : Fin 4) (p : Bool) : oldFork j p zm = none := by
  rw [oldFork, frozen_zm]
  rfl

/-- A two-supported physical tile cannot be an old deletion key, independently
of the source frame and the key frame. -/
theorem twoSupported_ne_oldFork (t : PhysicalTile 3 String) (ht : TwoSupported t)
    (j : Fin 4) (p : Bool) : t ≠ oldFork j p := by
  apply PeriodicReturnFibres.twoSupported_ne_three t (oldFork j p) ht
    (Race55Source.rot j Race55Source.xm)
    (Race55Source.rot j Race55Source.yp)
    (Race55Source.rot j Race55Source.zp)
  · intro h
    exact (by decide : Race55Source.xm ≠ Race55Source.yp)
      ((Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Race55Source.xm ≠ Race55Source.zp)
      ((Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Race55Source.yp ≠ Race55Source.zp)
      ((Race55Source.rot j).injective h)
  · rw [oldFork_rot_xm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · rw [oldFork_rot_yp]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · rw [oldFork_rot_zp]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]

/-- The genuine three-supported forks use this face test instead of the
serial two-face bound. -/
theorem nonblank_zm_ne_oldFork (t : PhysicalTile 3 String) (ht : t zm ≠ none)
    (j : Fin 4) (p : Bool) : t ≠ oldFork j p := by
  intro h
  apply ht
  rw [h, oldFork_zm]

theorem frozen_even_fork_zm (j : Fin 4) :
    FrozenFrames.tile j (Q6StructuralReturn.evenFaces .fork) zm =
      some (FrozenFrames.label j (Q6StructuralReturn.spellEven .forkIn)) := by
  rw [frozen_zm, PeriodicReturnFibres.even_fork_zm]
  rfl

theorem frozen_odd_fork_zm (j : Fin 4) :
    FrozenFrames.tile j (Q6StructuralReturn.faces .fork) zm =
      some (FrozenFrames.label j (Q6StructuralReturn.spell .forkIn)) := by
  rw [frozen_zm, PeriodicReturnFibres.odd_fork_zm]
  rfl

theorem frozen_resetFork_zm (j : Fin 4) (b : Bool) :
    FrozenFrames.tile j (Q6StructuralWorkingReset.resetFork b) zm =
      some (FrozenFrames.label j (Q6StructuralWorkingReset.firstLabel
        (if b then .lowerFirst else .lowerMiddle))) := by
  rw [frozen_zm, WorkingResetFibres.resetFork_zm]
  rfl

/-- All source roles, including the true fork, avoid every old key. -/
theorem frozen_even_ne_oldFork (j : Fin 4) (r : Q6StructuralReturn.Role)
    (k : Fin 4) (p : Bool) :
    FrozenFrames.tile j (Q6StructuralReturn.evenFaces r) ≠ oldFork k p := by
  by_cases hr : r = .fork
  · subst r
    apply nonblank_zm_ne_oldFork
    rw [frozen_even_fork_zm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · apply twoSupported_ne_oldFork
    exact PeriodicReturnFibres.twoSupported_map _ (FrozenFrames.label j)
      (FrameAction.dirPerm (QT.rhoPow j.val)).symm
      (PeriodicReturnFibres.even_serial_twoSupported r hr)

theorem frozen_odd_ne_oldFork (j : Fin 4) (r : Q6StructuralReturn.Role)
    (k : Fin 4) (p : Bool) :
    FrozenFrames.tile j (Q6StructuralReturn.faces r) ≠ oldFork k p := by
  by_cases hr : r = .fork
  · subst r
    apply nonblank_zm_ne_oldFork
    rw [frozen_odd_fork_zm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · apply twoSupported_ne_oldFork
    exact PeriodicReturnFibres.twoSupported_map _ (FrozenFrames.label j)
      (FrameAction.dirPerm (QT.rhoPow j.val)).symm
      (PeriodicReturnFibres.odd_serial_twoSupported r hr)

theorem frozen_resetFork_ne_oldFork (j : Fin 4) (b : Bool)
    (k : Fin 4) (p : Bool) :
    FrozenFrames.tile j (Q6StructuralWorkingReset.resetFork b) ≠ oldFork k p := by
  apply nonblank_zm_ne_oldFork
  rw [frozen_resetFork_zm]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true]

end Tile.Section4.Round3.RepairKeySupport

#print axioms Tile.Section4.Round3.RepairKeySupport.oldFork_rot_xm
#print axioms Tile.Section4.Round3.RepairKeySupport.oldFork_rot_yp
#print axioms Tile.Section4.Round3.RepairKeySupport.oldFork_rot_zp
#print axioms Tile.Section4.Round3.RepairKeySupport.oldFork_zm
#print axioms Tile.Section4.Round3.RepairKeySupport.twoSupported_ne_oldFork
#print axioms Tile.Section4.Round3.RepairKeySupport.nonblank_zm_ne_oldFork
#print axioms Tile.Section4.Round3.RepairKeySupport.frozen_even_fork_zm
#print axioms Tile.Section4.Round3.RepairKeySupport.frozen_odd_fork_zm
#print axioms Tile.Section4.Round3.RepairKeySupport.frozen_resetFork_zm
#print axioms Tile.Section4.Round3.RepairKeySupport.frozen_even_ne_oldFork
#print axioms Tile.Section4.Round3.RepairKeySupport.frozen_odd_ne_oldFork
#print axioms Tile.Section4.Round3.RepairKeySupport.frozen_resetFork_ne_oldFork
