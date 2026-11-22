/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Both actual Z10B PROBE components at every private-Q query.
-/
module
public import Tile.Construction.Probe.StationPrivateExclusion
public import Tile.Construction.Probe.SeamRepairPrivateExclusion
public import Tile.Construction.Probe.ResetPrivateExclusion

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.Probe.PrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Probe.SeamRepairPrivateExclusion

private theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Exact source union of the repaired station and retained reset components. -/
theorem probe_components_fibre_empty (j k : Fin 4) (d : Direction 3)
    (tail : String) :
    (Tile.Construction.Frames.Frozen.family j (Tile.Construction.FrameZero.Probe.stationFamily.union
      Tile.Construction.FrameZero.Probe.resetFamily)).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  rw [frozen_union_fibre,
    probeStation_fibre_empty j k d tail, probeReset_fibre_empty j k d tail,
    Finset.empty_union]

end Tile.Construction.Probe.PrivateExclusion
#print axioms Tile.Construction.Probe.PrivateExclusion.probe_components_fibre_empty
