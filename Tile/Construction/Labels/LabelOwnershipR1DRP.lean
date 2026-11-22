/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.LabelOwnershipCore
public import Tile.Construction.Labels.DRPString
public import Tile.Construction.Labels.PartialCatalog

@[expose] public section


/-!
The DRP ownership grammar follows source roles rather than a physical stock
or a frozen label table. A source role selects a native station, guide/return
route, or launch head. D1 removes the two old B0 heads and inserts one repaired
head. Each frame rotates the source face and appends its source label suffix.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1DRP

open Tile.ATAM Tile.Geometry

/-- A source-facing DRP port is emitted by a retained source role or by the D1
replacement head. The queried direction remains part of the relation. -/
def sourceAllows (e : Direction 3) (s : String) : Prop :=
  (∃ i : Tile.Construction.Labels.DRPString.SourceRole,
    Tile.Construction.Labels.DRPString.keepRaw i ∧ Tile.Construction.Labels.DRPString.rawGen i e =
        some s) ∨
  Tile.Construction.Labels.DRPString.repairedHead e = some s

/-- A physical frame transports the source-facing role grammar by its inverse
rotation and String suffix. Shared source labels remain allowed. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s : String,
    sourceAllows
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) s ∧
    Tile.Construction.Frames.Frozen.label j s = l

/-- Every generator of the D1 base family is a retained source role or its
single repaired head. This bridges the constructor sum to the source grammar. -/
theorem base_sound : Tile.Construction.Labels.DRPString.base.FaceLabelsIn sourceAllows := by
  intro i e s hs
  rcases i with ⟨r, hr⟩ | h
  · change Tile.Construction.Labels.DRPString.rawGen r e = some s at hs
    exact Or.inl ⟨r, hr, hs⟩
  · have hh : h.val = Tile.Construction.Labels.DRPString.repairedHead := by
      have hm := h.property
      change h.val ∈ ([Tile.Construction.Labels.DRPString.repairedHead] :
        List (Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String)).toFinset at hm
      simpa only [List.mem_toFinset, List.mem_singleton] using hm
    change h.val e = some s at hs
    exact Or.inr (hh ▸ hs)

/-- The source grammar remains sound after rotation and frame suffixing. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j) := by
  intro i e l hl
  change (Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at hl
  cases he : Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [he] at hl
  | some s =>
    refine ⟨s, base_sound i _ s he, ?_⟩
    simpa [he] using hl

/-- The installed DRP entry is exactly the source-shaped D1 family in every
physical frame. This is the registry's DRP soundness component. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)).FaceLabelsIn (allows j) := by
  change (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j)
  exact sound j

#print axioms base_sound
#print axioms sound
#print axioms installed_sound

end Tile.Construction.Labels.LabelOwnershipR1DRP
