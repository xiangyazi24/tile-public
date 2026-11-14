/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5LabelOwnershipCore
public import Tile.Section4.U4.R5PartialCatalog

@[expose] public section


/-!
# Source face-label grammar for the installed CBP family

The station/elbow summand keeps its typed generator and source spelling. The
keyed-return summand uses semantic ports and path roles. The outer frame
rotates the queried face back to the source and appends its fixed suffix.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.R5LabelOwnershipCBP

open Tile.ATAM Tile.Geometry Tile.Section4.Round3

def stationAllows (side : Fin 4) (e : Direction 3) (s : String) : Prop :=
  ∃ i : (CBPElbow.cbp side).Index,
    ∃ l : Bool × PassDriverSelect.Label,
      (CBPElbow.cbp side).gen i e = some l ∧
      FamilySelectSpelling.spell side l = s

def nativeAllows (side : Fin 4) (e : Direction 3) (s : String) : Prop :=
  stationAllows side e s ∨
    FamilySelectKeyedRouteStructural.baseAllows side e s

def allows (side : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s, nativeAllows side
      ((FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex side).val)).symm e) s ∧
    FrozenFrames.label (CBPElbow.cbpFrameIndex side) s = l

theorem station_sound (side : Fin 4) :
    (FamilySelect.stationStringFamily side).FaceLabelsIn (stationAllows side) := by
  intro i e s h
  change ((CBPElbow.cbp side).gen i e).map
    (FamilySelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (FamilySelect.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (FamilySelectKeyedRouteStructural.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (FamilySelect.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((FamilySelect.stringFamily side).gen i
    ((FrameAction.dirPerm
      (QT.rhoPow (CBPElbow.cbpFrameIndex side).val)).symm e)).map
        (FrozenFrames.label (CBPElbow.cbpFrameIndex side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

theorem installed_sound (side : Fin 4) :
    (R5Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (FamilySelect.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

#print axioms station_sound
#print axioms native_sound
#print axioms frame_sound
#print axioms installed_sound

end Tile.Section4.U4.R5LabelOwnershipCBP
