/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Both actual Z10B PROBE components at every private-Q query.
-/
module
public import Tile.Section4.U4.ProbeStationPrivateExclusion
public import Tile.Section4.U4.SeamRepairPrivateExclusion
public import Tile.Section4.U4.ProbeResetPrivateExclusion

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.U4.ProbePrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open P5SeamRepair SeamRepairPrivateExclusion

theorem repaired_probeReset_fibre_empty (j k : Fin 4) (d : Direction 3)
    (tail : String) :
    ((FrozenFrames.family j Z10BStructuralProbe.resetFamily).map seamRepairAll).fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  rw [repaired_q_fibre_eq]
  exact probeReset_fibre_empty j k d tail

private theorem frozen_union_fibre (F G : Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (FrozenFrames.family j (F.union G)).fibre d port =
      (FrozenFrames.family j F).fibre d port ∪
        (FrozenFrames.family j G).fibre d port := by
  simp only [Family.fibre, FrozenFrames.stock_family, Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Exact source union of the repaired station and retained reset components. -/
theorem probe_components_fibre_empty (j k : Fin 4) (d : Direction 3)
    (tail : String) :
    (FrozenFrames.family j (Z10BStructuralProbe.stationFamily.union
      Z10BStructuralProbe.resetFamily)).fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  rw [frozen_union_fibre,
    probeStation_fibre_empty j k d tail, probeReset_fibre_empty j k d tail,
    Finset.empty_union]

theorem repaired_probe_components_fibre_empty (j k : Fin 4) (d : Direction 3)
    (tail : String) :
    ((FrozenFrames.family j (Z10BStructuralProbe.stationFamily.union
      Z10BStructuralProbe.resetFamily)).map seamRepairAll).fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  rw [repaired_q_fibre_eq]
  exact probe_components_fibre_empty j k d tail

end Tile.Section4.U4.ProbePrivateExclusion
#print axioms Tile.Section4.U4.ProbePrivateExclusion.repaired_probeReset_fibre_empty
#print axioms Tile.Section4.U4.ProbePrivateExclusion.probe_components_fibre_empty
#print axioms Tile.Section4.U4.ProbePrivateExclusion.repaired_probe_components_fibre_empty
