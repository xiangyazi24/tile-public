/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact actual Core fibres for the complete private working-reset namespace.
   All five nonowner components are discharged, not assumed as a stock oracle.
   -/
module
public import Tile.Construction.Reset.ReturnSealToQ0
public import Tile.Construction.Odd.StationPrivateExclusion
public import Tile.Construction.Probe.ComponentsRepairedFibres
public import Tile.Construction.Reset.SealWorkingResetExclusion

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.FrameZero.CoreWorkingReset
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Stitch (ResetPhase points)

private theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Exact equality to the actual owner fibre, for arbitrary source/query
frames, queried direction and namespace body. It preserves multi-receivers. -/
theorem actual_core_reset_fibre_eq (j k : Fin 4) (d : Direction 3) (l : String) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Core.coreFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (namespaceReset l))) =
    (Tile.Construction.Frames.Frozen.family j family).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (namespaceReset l))) := by
  have ho := Tile.Construction.Odd.StationPrivateExclusion.oddStation_fibre_empty
    j k d .workingReset (l ++ "]")
  have ht : Tile.Construction.Odd.StationPrivateExclusion.QueryHead.workingReset.text ++
      (l ++ "]") =
      namespaceReset l := String.append_assoc.symm
  rw [ht] at ho
  have hp := Tile.Construction.Probe.PrivateExclusion.probe_components_fibre_empty
    j k d ("6SER-working-reset[" ++ l ++ "]")
  have hq : "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
      namespaceReset l := by
    change "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
      "c43-r1-Q6SER-working-reset[" ++ l ++ "]"
    rw [show ("c43-r1-Q6SER-working-reset[" : String) =
      "c43-r1-Q" ++ "6SER-working-reset[" from rfl]
    simp only [String.append_assoc]
  rw [hq] at hp
  unfold Tile.Construction.FrameZero.Core.coreFamily
  rw [frozen_union_fibre, ho, Finset.empty_union,
    frozen_union_fibre, frozen_union_fibre,
    Tile.Construction.Reset.WorkingResetFibres.return_frozen_namespace_fibre_empty,
        Finset.empty_union,
    frozen_union_fibre,
        Tile.Construction.Reset.SealWorkingResetExclusion.seal_frozen_reset_fibre_empty,
    Finset.empty_union, hp, Finset.union_empty]

end Tile.Construction.FrameZero.CoreWorkingReset
#print axioms Tile.Construction.FrameZero.CoreWorkingReset.actual_core_reset_fibre_eq
