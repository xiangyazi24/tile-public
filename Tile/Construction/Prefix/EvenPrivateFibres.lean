/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Complete actual Q6E source schema at every private CHAIN query head.
   -/
module
public import Tile.Construction.Prefix.EvenStation
public import Tile.Construction.Odd.StationLabelGrammar
public import Tile.Construction.Probe.PrivateGrammar
public import Tile.Construction.Family.LabelOwnershipCore
public import Tile.Construction.Prefix.Lo3PrefixEven
public import Tile.Construction.Probe.ComponentsRepairedFibres
public import Tile.Construction.Head.EvenStationPrivateExclusion
public import Tile.Construction.Prefix.EvenSealPrivateExclusion

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.Prefix.Q6EPrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Lo3PrefixEven
open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

private theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Uses the production sourceFamily and all four of its real summands.
No disjointness or stock cardinality is required; both frames are independent. -/
theorem q6e_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (sourceFamily j).fibre d (some (Tile.Construction.Frames.Frozen.label k
        (q.text ++ tail))) = ∅ := by
  unfold sourceFamily sourceBase
  rw [frozen_union_fibre,
      Tile.Construction.Head.EvenStationPrivateExclusion.evenStation_fibre_empty,
    Finset.empty_union, frozen_union_fibre, seal_fibre_empty, Finset.empty_union]
  have h := Tile.Construction.Probe.PrivateExclusion.probe_components_fibre_empty
    j k d (q.qtail ++ tail)
  simpa only [QueryHead.text_eq_qprefix, String.append_assoc] using h

/-- Every aggregate seam replacement preserves the complete physical fibre
at the four private query heads, by the checked universal Q theorem. -/
theorem repaired_q6e_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    ((sourceFamily j).map Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  rw [QueryHead.text_eq_qprefix, String.append_assoc,
    Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq]
  have h := q6e_fibre_empty j k d q tail
  simpa only [QueryHead.text_eq_qprefix, String.append_assoc] using h

end Tile.Construction.Prefix.Q6EPrivateExclusion
#print axioms Tile.Construction.Prefix.Q6EPrivateExclusion.q6e_fibre_empty
#print axioms Tile.Construction.Prefix.Q6EPrivateExclusion.repaired_q6e_fibre_empty
