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
public import Tile.Construction.Prefix.ProbeTailForkReplacementDesign
public import Tile.Construction.Return.PeriodicReturnSupport
public import Tile.Construction.Reset.WorkingResetSupport

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.RepairKeySupport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign
open Tile.Construction.Prefix.Return (zm)
open Tile.Construction.Return.PeriodicReturnFibres (TwoSupported)

/-- The inverse direction action fixes the downward face for every quarter turn. -/
theorem dirPerm_symm_zm (q : QuarterTurn) :
    (Tile.Construction.Family.FrameAction.dirPerm q).symm zm = zm := by
  cases q <;> rfl

/-- Exact production frame transport at the fixed downward face. -/
theorem frozen_zm (j : Fin 4) (t : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j t zm = (t zm).map
        (Tile.Construction.Frames.Frozen.label j) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply, dirPerm_symm_zm]

/-- No label or support approximation is used in this rotated-face identity. -/
theorem oldFork_rot_apply (j : Fin 4) (p : Bool) (d : Direction 3) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j d) =
      (Tile.Construction.Prefix.InventoryRepair.sideZeroFork (sourceFork p) d).map
        (Tile.Construction.Frames.Frozen.label j) := by
  simp only [oldFork, Tile.Construction.Frames.Frozen.tile, Equiv.symm_apply_apply]

theorem oldFork_rot_xm (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.xm) =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.baseSpell
          (.guideFork p))) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_yp (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp) =
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++ "#side0")) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_zp (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.zp) =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth p))) := by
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
  apply Tile.Construction.Return.PeriodicReturnFibres.twoSupported_ne_three t (oldFork j p) ht
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.xm)
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp)
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.zp)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.xm ≠
                Tile.Construction.Race.Race55Source.yp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.xm ≠
                Tile.Construction.Race.Race55Source.zp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.yp ≠
                Tile.Construction.Race.Race55Source.zp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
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

theorem frozen_odd_fork_zm (j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Return.faces .fork) zm =
      some
          (Tile.Construction.Frames.Frozen.label j
          (Tile.Construction.Prefix.Return.spell .forkIn)) := by
  rw [frozen_zm, Tile.Construction.Return.PeriodicReturnFibres.odd_fork_zm]
  rfl

theorem frozen_resetFork_zm (j : Fin 4) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.WorkingReset.resetFork b) zm =
      some
          (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.WorkingReset.firstLabel
        (if b then .lowerFirst else .lowerMiddle))) := by
  rw [frozen_zm, Tile.Construction.Reset.WorkingResetFibres.resetFork_zm]
  rfl

theorem frozen_odd_ne_oldFork (j : Fin 4) (r : Tile.Construction.Prefix.Return.Role)
    (k : Fin 4) (p : Bool) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Return.faces r) ≠
        oldFork k p := by
  by_cases hr : r = .fork
  · subst r
    apply nonblank_zm_ne_oldFork
    rw [frozen_odd_fork_zm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · apply twoSupported_ne_oldFork
    exact Tile.Construction.Return.PeriodicReturnFibres.twoSupported_map _
        (Tile.Construction.Frames.Frozen.label j)
      (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
      (Tile.Construction.Return.PeriodicReturnFibres.odd_serial_twoSupported r hr)

theorem frozen_resetFork_ne_oldFork (j : Fin 4) (b : Bool)
    (k : Fin 4) (p : Bool) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.WorkingReset.resetFork b) ≠
        oldFork k p := by
  apply nonblank_zm_ne_oldFork
  rw [frozen_resetFork_zm]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true]

end Tile.Construction.Probe.RepairKeySupport

#print axioms Tile.Construction.Probe.RepairKeySupport.oldFork_rot_xm
#print axioms Tile.Construction.Probe.RepairKeySupport.oldFork_rot_yp
#print axioms Tile.Construction.Probe.RepairKeySupport.oldFork_rot_zp
#print axioms Tile.Construction.Probe.RepairKeySupport.oldFork_zm
#print axioms Tile.Construction.Probe.RepairKeySupport.twoSupported_ne_oldFork
#print axioms Tile.Construction.Probe.RepairKeySupport.nonblank_zm_ne_oldFork
#print axioms Tile.Construction.Probe.RepairKeySupport.frozen_odd_fork_zm
#print axioms Tile.Construction.Probe.RepairKeySupport.frozen_resetFork_zm
#print axioms Tile.Construction.Probe.RepairKeySupport.frozen_odd_ne_oldFork
#print axioms Tile.Construction.Probe.RepairKeySupport.frozen_resetFork_ne_oldFork
