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
# All-frame Z10B source label grammar

The installed frame-zero Z10B family is the source-role union of the seed,
DROP writers, and core components. A face label is permitted when one of
these generators emits it on that same face. This is an upper grammar for
ownership reasoning; it does not enumerate physical rows or identify fibres.

Every physical frame transports this grammar by the inverse direction
rotation and fixed-frame label suffix. The source grammar remains an upper
bound; this module supplies no SELECT no-store producer.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.R5LabelOwnershipR1Z10B

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.Round3

/-- A label emitted on a given face by an occurrence of a named source family.
The occurrence is a generator role, not a physical stock row. -/
def Emits (F : Family String) (e : Direction 3) (l : String) : Prop :=
  ∃ i : F.Index, F.gen i e = some l

/-- The three source blocks of the installed frame-zero Z10B family. The face
argument is retained, so a label occurring on another face is not admitted. -/
def sourceAllows (e : Direction 3) (l : String) : Prop :=
  Emits Z10BStructuralSeed.family e l ∨
    Emits Z10BStructuralDrop.family e l ∨
      Emits Z10BStructuralCore.coreFamily e l

/-- Each source generator satisfies its own face-indexed emission grammar. -/
private theorem emits_sound (F : Family String) : F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
private theorem union_sound (F G : Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Physical frame grammar: rotate the queried face back to the source and
suffix exactly one source label. It preserves face-sensitive source roles. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ a : String,
    sourceAllows ((FrameAction.dirPerm (QT.rhoPow j.val)).symm e) a ∧
      FrozenFrames.label j a = l

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (R5Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Z10BStructural.base.gen i
    ((FrameAction.dirPerm (QT.rhoPow j.val)).symm e)).map
      (FrozenFrames.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

/-- The catalog's installed frame-zero family obeys the same face grammar.
Frame zero neither rotates directions nor changes the source label spelling. -/
theorem installed_zero_sound :
    (R5Inventory.r5Inventory.family (.z10b 0)).FaceLabelsIn sourceAllows := by
  intro i e l h
  change (FrozenFrames.family 0 Z10BStructural.base).gen i e = some l at h
  set_option backward.isDefEq.respectTransparency false in
    rw [FrozenFrames.family_gen_zero] at h
  exact base_sound i e l h

#print axioms installed_sound
#print axioms base_sound
#print axioms installed_zero_sound

end Tile.Section4.U4.R5LabelOwnershipR1Z10B
