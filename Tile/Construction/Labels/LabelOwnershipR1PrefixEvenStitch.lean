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
# Q6E stitch source face-label grammar

The splice is generated from reset paths, fork cells, periodic return roles,
and the cap re-entry. Its other three installed frames rotate those source
faces and append the frame suffix. The grammar below follows those four source
constructors and never enumerates physical keys or frozen rows.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Labels admitted on a source face by one of the four Q6E splice
constructors. The direction is part of each source-face equation. -/
def sourceAllows (e : Direction 3) (l : String) : Prop :=
  (∃ (p : Tile.Construction.Prefix.Stitch.ResetPhase)
      (i : Fin (Tile.Construction.Prefix.Stitch.points p).length),
      Tile.Construction.Prefix.Stitch.resetTile p i e = some l) ∨
  (∃ b : Bool, Tile.Construction.Prefix.Stitch.resetFork b e = some l) ∨
  (∃ r : Tile.Construction.Prefix.Return.Role,
      Tile.Construction.Prefix.Return.evenFaces r e = some l) ∨
  Tile.Construction.Prefix.Stitch.capReentry e = some l

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- The frame grammar rotates the queried face back to its source direction
and requires the source label with exactly that frame's suffix. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s, sourceAllows
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) s ∧
    l = Tile.Construction.Frames.Frozen.label j s

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

#print axioms source_sound
#print axioms frame_sound
#print axioms installed_sound

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
