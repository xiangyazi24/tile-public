/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact actual Core fibres for the complete private working-reset namespace.
   All five nonowner components are discharged, not assumed as a stock oracle.
   -/
module
public import Tile.Section4.Round3.ResetReturnSealToQ0
public import Tile.Section4.U4.OddStationPrivateExclusion
public import Tile.Section4.U4.ProbeComponentsRepairedFibres
public import Tile.Section4.Round3.SealWorkingResetExclusion

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.Round3.CoreWorkingReset
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Q6StructuralWorkingReset
open Q6StructuralStitch (ResetPhase points)

private theorem frozen_union_fibre (F G : Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (FrozenFrames.family j (F.union G)).fibre d port =
      (FrozenFrames.family j F).fibre d port ∪
        (FrozenFrames.family j G).fibre d port := by
  simp only [Family.fibre, FrozenFrames.stock_family, Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Exact equality to the actual owner fibre, for arbitrary source/query
frames, queried direction and namespace body. It preserves multi-receivers. -/
theorem actual_core_reset_fibre_eq (j k : Fin 4) (d : Direction 3) (l : String) :
    (FrozenFrames.family j Z10BStructuralCore.coreFamily).fibre d
      (some (FrozenFrames.label k (namespaceReset l))) =
    (FrozenFrames.family j family).fibre d
      (some (FrozenFrames.label k (namespaceReset l))) := by
  have ho := OddStationPrivateExclusion.oddStation_fibre_empty
    j k d .workingReset (l ++ "]")
  have ht : OddStationPrivateExclusion.QueryHead.workingReset.text ++ (l ++ "]") =
      namespaceReset l := String.append_assoc.symm
  rw [ht] at ho
  have hp := ProbePrivateExclusion.probe_components_fibre_empty
    j k d ("6SER-working-reset[" ++ l ++ "]")
  have hq : "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
      namespaceReset l := by
    change "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
      "c43-r1-Q6SER-working-reset[" ++ l ++ "]"
    rw [show ("c43-r1-Q6SER-working-reset[" : String) =
      "c43-r1-Q" ++ "6SER-working-reset[" from rfl]
    simp only [String.append_assoc]
  rw [hq] at hp
  unfold Z10BStructuralCore.coreFamily
  rw [frozen_union_fibre, ho, Finset.empty_union,
    frozen_union_fibre, frozen_union_fibre,
    WorkingResetFibres.return_frozen_namespace_fibre_empty, Finset.empty_union,
    frozen_union_fibre, SealWorkingResetExclusion.seal_frozen_reset_fibre_empty,
    Finset.empty_union, hp, Finset.union_empty]

/-- Aggregate repair leaves the whole private receiver set unchanged. This
includes both genuine reverse-pair fibres, not just forward singletons. -/
theorem repaired_actual_core_reset_fibre_eq (j k : Fin 4) (d : Direction 3) (l : String) :
    ((FrozenFrames.family j Z10BStructuralCore.coreFamily).map
      P5SeamRepair.seamRepairAll).fibre d
      (some (FrozenFrames.label k (namespaceReset l))) =
    (FrozenFrames.family j family).fibre d
      (some (FrozenFrames.label k (namespaceReset l))) := by
  have hf := SeamRepairPrivateExclusion.repaired_q_fibre_eq
    (FrozenFrames.family j Z10BStructuralCore.coreFamily) k d
    ("6SER-working-reset[" ++ l ++ "]")
  have hq : "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
      namespaceReset l := by
    change "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
      "c43-r1-Q6SER-working-reset[" ++ l ++ "]"
    rw [show ("c43-r1-Q6SER-working-reset[" : String) =
      "c43-r1-Q" ++ "6SER-working-reset[" from rfl]
    simp only [String.append_assoc]
  rw [hq] at hf
  rw [hf, actual_core_reset_fibre_eq]

end Tile.Section4.Round3.CoreWorkingReset
#print axioms Tile.Section4.Round3.CoreWorkingReset.actual_core_reset_fibre_eq
#print axioms Tile.Section4.Round3.CoreWorkingReset.repaired_actual_core_reset_fibre_eq
