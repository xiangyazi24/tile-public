/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.LabelOwnershipCore
public import Tile.Construction.Labels.PartialCatalog

@[expose] public section


/-!
# Source face-label grammar for the installed CBP family

The station/elbow summand keeps its typed generator and source spelling. The
keyed-return summand uses semantic ports and path roles. The outer frame
rotates the queried face back to the source and appends its fixed suffix.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

def stationAllows (side : Fin 4) (e : Direction 3) (s : String) : Prop :=
  ∃ i : (Tile.Construction.Passes.Cbp.Elbow.cbp side).Index,
    ∃ l : Bool × Tile.Construction.Select.Select.Label,
      (Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e = some l ∧
      Tile.Construction.Family.SelectSpelling.spell side l = s

def nativeAllows (side : Fin 4) (e : Direction 3) (s : String) : Prop :=
  stationAllows side e s ∨
    Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s

def allows (side : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s, nativeAllows side
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)).symm e) s ∧
    Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        s = l

theorem station_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stationStringFamily side).FaceLabelsIn
        (stationAllows side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((Tile.Construction.Family.Select.stringFamily side).gen i
    ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side).val)).symm e)).map
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

theorem installed_sound (side : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

#print axioms station_sound
#print axioms native_sound
#print axioms frame_sound
#print axioms installed_sound

end Tile.Construction.Labels.LabelOwnershipCBP
