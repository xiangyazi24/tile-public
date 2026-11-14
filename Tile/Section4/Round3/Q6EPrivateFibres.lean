/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Complete actual Q6E source schema at every private CHAIN query head.
   -/
module
public import Tile.Section4.Round3.Q6StructuralEvenStation
public import Tile.Section4.U4.OddStationLabelGrammar
public import Tile.Section4.U4.ProbePrivateGrammar
public import Tile.Section4.U4.R5LabelOwnershipCore
public import Tile.Section4.U4.R5Q6Lo3Q6EStructural
public import Tile.Section4.U4.ProbeComponentsRepairedFibres
public import Tile.Section4.U4.EvenStationPrivateExclusion
public import Tile.Section4.U4.Q6ESealPrivateExclusion

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.U4.Q6EPrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3 R5Q6Lo3Q6EStructural
open OddStationPrivateExclusion (QueryHead)

private theorem frozen_union_fibre (F G : Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (FrozenFrames.family j (F.union G)).fibre d port =
      (FrozenFrames.family j F).fibre d port ∪
        (FrozenFrames.family j G).fibre d port := by
  simp only [Family.fibre, FrozenFrames.stock_family, Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Uses the production sourceFamily and all four of its real summands.
No disjointness or stock cardinality is required; both frames are independent. -/
theorem q6e_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (sourceFamily j).fibre d (some (FrozenFrames.label k (q.text ++ tail))) = ∅ := by
  unfold sourceFamily sourceBase
  rw [frozen_union_fibre, EvenStationPrivateExclusion.evenStation_fibre_empty,
    Finset.empty_union, frozen_union_fibre, seal_fibre_empty, Finset.empty_union]
  have h := ProbePrivateExclusion.probe_components_fibre_empty
    j k d (q.qtail ++ tail)
  simpa only [QueryHead.text_eq_qprefix, String.append_assoc] using h

/-- The source-base branch is covered directly as well as all four frames. -/
theorem q6e_zero_fibre_empty (k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    sourceBase.fibre d (some (FrozenFrames.label k (q.text ++ tail))) = ∅ := by
  have h := q6e_fibre_empty 0 k d q tail
  simpa only [sourceFamily, Family.fibre, FrozenFrames.stock_family_zero] using h

/-- Every aggregate seam replacement preserves the complete physical fibre
at the four private query heads, by the checked universal Q theorem. -/
theorem repaired_q6e_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    ((sourceFamily j).map P5SeamRepair.seamRepairAll).fibre d
      (some (FrozenFrames.label k (q.text ++ tail))) = ∅ := by
  rw [QueryHead.text_eq_qprefix, String.append_assoc,
    SeamRepairPrivateExclusion.repaired_q_fibre_eq]
  have h := q6e_fibre_empty j k d q tail
  simpa only [QueryHead.text_eq_qprefix, String.append_assoc] using h

end Tile.Section4.U4.Q6EPrivateExclusion
#print axioms Tile.Section4.U4.Q6EPrivateExclusion.q6e_fibre_empty
#print axioms Tile.Section4.U4.Q6EPrivateExclusion.q6e_zero_fibre_empty
#print axioms Tile.Section4.U4.Q6EPrivateExclusion.repaired_q6e_fibre_empty
