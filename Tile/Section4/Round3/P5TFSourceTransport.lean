/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TOwnForeign
import Tile.Section4.U4.R5LabelOwnershipR1F

/-! Source-prefix separation through the actual five-component F alphabet.
The predicate records a separating prefix, so arbitrary suffixes preserve it.
DELAY is queried before rendering, at the first projection of `taggedSpell`;
its source tag and the outer frame add modulo four, including cancellation.
The component premises below are explicit producer interfaces, not completed
F exclusions. No generator traversal or source-stock check is introduced. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TFSourceTransport
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedCore (Sep HeadIn not_headIn_of_sep)
open FamilyF0TaggedCore (FGlue render)

/-- A literal prefix excludes all query heads even after appending a frame suffix. -/
def SepStem (H : List String) (s : String) : Prop :=
  ∃ pre rest, Sep pre H ∧ s = pre ++ rest

/-- Adding any suffix preserves the same separating prefix. -/
theorem SepStem.append {H : List String} {s : String} (h : SepStem H s) (t : String) :
    SepStem H (s ++ t) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ t, hp, String.append_assoc ..⟩

/-- A separated prefix excludes the whole query class. -/
theorem SepStem.not_headIn {H : List String} {s : String} (h : SepStem H s) :
    ¬ HeadIn H s := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

/-- Render the normalized sum of source and outer tags; no nonzero-tag premise. -/
theorem render_rotLabel (j : Fin 4) (g : FGlue) :
    render ((FrameAction.standard String).rotLabel j g) =
      g.1 ++ FrozenFrames.suffix (g.2 + j) := by
  change (if (g.2 + j).val = 0 then g.1
      else g.1 ++ "@F" ++ toString (g.2 + j).val) =
    g.1 ++ (if (g.2 + j).val = 0 then "" else "@F" ++ toString (g.2 + j).val)
  by_cases h : (g.2 + j).val = 0 <;>
    simp only [h, ↓reduceIte, String.append_empty, String.append_assoc]

/-- Every normalized frame rendering retains its source's separating prefix. -/
theorem render_rot_sep {H : List String} (j : Fin 4) (g : FGlue)
    (hg : SepStem H g.1) : SepStem H (render ((FrameAction.standard String).rotLabel j g)) := by
  rw [render_rotLabel]
  exact hg.append _

/-- The complete five-source relation follows directly from actual generator
faces. DELAY's interface uses the unrendered base spelling, not its tag suffix. -/
theorem source_sep_of_components (H : List String)
    (htrv : TravelTrvR5Family.trvFamily.FaceLabelsIn (fun _ s => SepStem H s))
    (hdly : DelayStructuralInventory.delayFamily.FaceLabelsIn
      (fun _ a => SepStem H (FamilyF0DelayTagged.taggedSpell a).1))
    (hlft : LiftCopyR5Family.lftFamily.FaceLabelsIn (fun _ s => SepStem H s))
    (htdm : TdmStructuralPassFamily.componentFamily.FaceLabelsIn (fun _ s => SepStem H s))
    (htdn : FamilyF0TdnStructural.componentFamily.FaceLabelsIn (fun _ s => SepStem H s))
    (d : Direction 3) (g : FGlue) (hg : R5LabelOwnershipR1F.sourceAllows d g) :
    SepStem H g.1 := by
  rcases hg with (((⟨i, s, hf, rfl⟩ | ⟨i, a, hf, rfl⟩) | ⟨i, s, hf, rfl⟩) |
    ⟨i, s, hf, rfl⟩) | ⟨i, s, hf, rfl⟩
  · exact htrv i d s hf
  · exact hdly i d a hf
  · exact hlft i d s hf
  · exact htdm i d s hf
  · exact htdn i d s hf

/-- Exact `baseAllows` transport after direction rotation and tag normalization. -/
theorem baseAllows_sep (H : List String)
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SepStem H g.1)
    (j : Fin 4) (d : Direction 3) (l : String)
    (h : R5LabelOwnershipR1F.baseAllows j d l) : SepStem H l := by
  obtain ⟨g, hg, rfl⟩ := h
  exact render_rot_sep j g (hs _ g hg)

/-- The production F family is the five-component base family, including odd
frames; the historical runtime alternative in `allows` is unnecessary here. -/
theorem family_face_sep (H : List String)
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SepStem H g.1)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (OwnedCore.Inv.family (.f j)).stock)
    (d : Direction 3) (l : String) (hf : t d = some l) : SepStem H l := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact baseAllows_sep H hs j d l (R5LabelOwnershipR1F.base_sound j i d l hf)

end Tile.Section4.Round3.P5TFSourceTransport
#print axioms Tile.Section4.Round3.P5TFSourceTransport.render_rotLabel
#print axioms Tile.Section4.Round3.P5TFSourceTransport.source_sep_of_components
#print axioms Tile.Section4.Round3.P5TFSourceTransport.family_face_sep
