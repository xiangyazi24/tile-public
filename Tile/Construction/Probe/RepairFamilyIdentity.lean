/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact aggregate-repair identities for actual Return and WorkingReset families. -/
module
public import Tile.Construction.Probe.SeamRepairTransport
public import Tile.Construction.Probe.RepairKeySupport

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.RepairFamilyIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Prefix.Index
open Tile.Construction.Probe.SeamRepairTransport Tile.Construction.Probe.RepairKeySupport

/-- All source Return roles are fixed, with no restriction on the frame. -/
theorem odd_return_frozen_fixed (j : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    seamRepairAll (Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Prefix.Return.faces r)) =
      Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Return.faces r) :=
  seamRepairAll_fixed_of_ne _ (frozen_odd_ne_oldFork j r)

/-- Actual serial and fork constructors, not an arbitrary support premise. -/
theorem working_reset_frozen_fixed (j : Fin 4) (r :
    Tile.Construction.Prefix.WorkingReset.ResetRole) :
    seamRepairAll (Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Prefix.WorkingReset.faces r)) =
      Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.WorkingReset.faces r) := by
  apply seamRepairAll_fixed_of_ne
  intro k b
  rcases r with ⟨p,i⟩ | first
  · exact twoSupported_ne_oldFork _
      (Tile.Construction.Reset.WorkingResetFibres.frozen_resetTile_twoSupported p i j) k b
  · exact frozen_resetFork_ne_oldFork j first k b

end Tile.Construction.Probe.RepairFamilyIdentity

#print axioms Tile.Construction.Probe.RepairFamilyIdentity.odd_return_frozen_fixed
#print axioms Tile.Construction.Probe.RepairFamilyIdentity.working_reset_frozen_fixed
