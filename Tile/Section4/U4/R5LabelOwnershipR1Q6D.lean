/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Q6DStructural
public import Tile.Section4.U4.FrozenFrameFamilies
public import Tile.Section4.U4.R5PartialCatalog

@[expose] public section


/-! Installed ownership of the two semantic Q6D HEAD landing roles. -/
set_option autoImplicit false
namespace Tile.Section4.U4.R5LabelOwnershipR1Q6D
open Tile.ATAM Tile.Geometry

/-- Transport a frame-zero grammar through the source's physical rotation and
label suffix. The source grammar is stated on generator faces, independently
of stock and fibres. -/
private theorem framed_sound (F : Family String)
    (P : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (j : Fin 4) :
    (FrozenFrames.family j F).FaceLabelsIn
      (fun e l => ∃ s,
        P ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) s ∧
        l = FrozenFrames.label j s) := by
  intro i e l h
  change FrozenFrames.tile j (F.gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  cases hs : F.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : FrozenFrames.label j s = l := by simpa [hs] using h
    exact ⟨s, hF i _ s hs, hl.symm⟩

/-- The source north17 HEAD landing grammar, parameterized by parity. Only
the horizontal and downward faces of an LU tile are occupied. -/
def q6dSourceAllows (e : Direction 3) (l : String) : Prop :=
  ∃ p : Bool,
    (e = Tile.Checker.TreeStock.xp ∧
      l = Tile.Section4.Round3.Q6StructuralSpelling.labelSpell
        (.north (.ln p .head 0))) ∨
    (e = Tile.Checker.TreeStock.zm ∧
      l = Tile.Section4.Round3.Q6StructuralSpelling.labelSpell
        (.north (.lo p .head 3)))

/-- The installed landing pair inherits its grammar by reindexing the two
literal keys to the native odd and restored direct-even HEAD readers. -/
theorem q6dSource_sound : FamiliesSmall.q6dFamily.FaceLabelsIn q6dSourceAllows := by
  exact Q6DStructural.installed_sound

/-- The physical Q6D grammar rotates the two occupied source directions and
adds the frame suffix to their parity-specific north17 labels. -/
def q6dAllows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s, q6dSourceAllows
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) s ∧
    l = FrozenFrames.label j s

/-- One proof covers the Q6D source and all of its physical frame images. -/
theorem q6d_sound (j : Fin 4) :
    (if j.val = 0 then FamiliesSmall.q6dFamily
      else FrozenFrameFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    have h0 := framed_sound FamiliesSmall.q6dFamily
      q6dSourceAllows q6dSource_sound (0 : Fin 4)
    intro i e l h
    apply h0 i e l
    simpa [FrozenFrames.family_gen_zero] using h
  · simp only [hj, if_false]
    change (FrozenFrames.family j FamiliesSmall.q6dFamily).FaceLabelsIn (q6dAllows j)
    intro i e l h
    exact framed_sound FamiliesSmall.q6dFamily q6dSourceAllows q6dSource_sound j i e l h

/-- Exact registry target: every installed Q6D frame has the semantic
even/odd HEAD landing labels on the rotated source faces. -/
theorem q6d_installed_sound (j : Fin 4) :
    (R5Inventory.r5Inventory.family (.q6d j)).FaceLabelsIn (q6dAllows j) := by
  change (if j.val = 0 then FamiliesSmall.q6dFamily
    else FrozenFrameFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j)
  exact q6d_sound j

#print axioms q6dSource_sound
#print axioms q6d_sound
#print axioms q6d_installed_sound
end Tile.Section4.U4.R5LabelOwnershipR1Q6D
