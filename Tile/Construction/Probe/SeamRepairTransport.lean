/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Transport through the exact production aggregate repair function.
   SeamRepairLeaf preserves the selected production declarations verbatim. -/
module
public import Tile.Construction.FrameZero.ApexSeamCatalog

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign
open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport

#print axioms Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
