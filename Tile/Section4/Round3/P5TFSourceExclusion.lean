/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TFSourceTransport

/-! A mixed source invariant for framed F exclusions. Separating literal
prefixes handle namespace distinctions; unframed nonclosed source spellings
handle mode-suffixed copies without inspecting arbitrary string replacement.
Both alternatives compare all normalized source/outer/query frame sums. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TFSourceExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedCore (HeadIn)
open P5TFSourceTransport (SepStem render_rotLabel)
open P5TOwnStrings (Unframed lastChar)
open Q6ESourceLabels (Closed)
open FamilyF0TaggedCore (FGlue render)

/-- A source spelling excluded from every framed closed query in the head class. -/
def SourceOK (H : List String) (s : String) : Prop :=
  SepStem H s ∨ (Unframed s ∧ ¬ Closed s)

/-- Unframed nonclosed source strings never equal a framed closed source
string, even if either normalized frame is zero. -/
theorem unframed_nonclosed_ne (s l : String) (hs : Unframed s)
    (hn : ¬ Closed s) (hl : Closed l) (j k : Fin 4) :
    FrozenFrames.label j s ≠ FrozenFrames.label k l := by
  by_cases hj : j = 0
  · subst j
    rw [FrozenFrames.label_zero]
    by_cases hk : k = 0
    · subst k
      rw [FrozenFrames.label_zero]
      intro he
      exact hn (by simpa only [he] using hl)
    · exact hs k hk l
  · exact Ne.symm (P5TOwnStrings.label_ne_of_closed hj hl hn)

/-- The mixed source invariant excludes arbitrary framed closed head queries. -/
theorem SourceOK.framed_ne {H : List String} {s : String} (hs : SourceOK H s)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    FrozenFrames.label j s ≠ FrozenFrames.label k l := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (FrozenFrames.suffix j)).not_headIn
    have hm : HeadIn H (FrozenFrames.label k l) :=
      P5TOwnStrings.HeadIn.append hc (FrozenFrames.suffix k)
    intro he
    apply hn
    change HeadIn H (FrozenFrames.label j s)
    rw [he]
    exact hm
  · exact unframed_nonclosed_ne s l hu hn hl j k

/-- The exact tagged rendering is a frame of the raw first projection, with
source and outer tags normalized together. -/
theorem render_ne {H : List String} (g : FGlue) (hg : SourceOK H g.1)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    render ((FrameAction.standard String).rotLabel j g) ≠ FrozenFrames.label k l := by
  rw [render_rotLabel]
  exact hg.framed_ne (g.2 + j) k l hl hc

/-- Actual component-generator producers imply the mixed invariant for the
complete tagged source relation. DELAY keeps its raw base projection. -/
theorem source_ok_of_components (H : List String)
    (htrv : TravelTrvR5Family.trvFamily.FaceLabelsIn (fun _ s => SourceOK H s))
    (hdly : DelayStructuralInventory.delayFamily.FaceLabelsIn
      (fun _ a => SourceOK H (FamilyF0DelayTagged.taggedSpell a).1))
    (hlft : LiftCopyR5Family.lftFamily.FaceLabelsIn (fun _ s => SourceOK H s))
    (htdm : TdmStructuralPassFamily.componentFamily.FaceLabelsIn (fun _ s => SourceOK H s))
    (htdn : FamilyF0TdnStructural.componentFamily.FaceLabelsIn (fun _ s => SourceOK H s))
    (d : Direction 3) (g : FGlue) (hg : R5LabelOwnershipR1F.sourceAllows d g) :
    SourceOK H g.1 := by
  rcases hg with (((⟨i, s, hf, rfl⟩ | ⟨i, a, hf, rfl⟩) | ⟨i, s, hf, rfl⟩) |
    ⟨i, s, hf, rfl⟩) | ⟨i, s, hf, rfl⟩
  · exact htrv i d s hf
  · exact hdly i d a hf
  · exact hlft i d s hf
  · exact htdm i d s hf
  · exact htdn i d s hf

/-- `baseAllows` cannot emit any independently framed closed class label. -/
theorem baseAllows_excludes (H : List String)
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (j k : Fin 4) (d : Direction 3) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    ¬ R5LabelOwnershipR1F.baseAllows j d (FrozenFrames.label k l) := by
  rintro ⟨g, hg, he⟩
  exact render_ne g (hs _ g hg) j k l hl hc he

/-- Every actual F-family stock face inherits the closed-query exclusion. -/
theorem family_face_excludes (H : List String)
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (j k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (OwnedCore.Inv.family (.f j)).stock)
    (d : Direction 3) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    t d ≠ some (FrozenFrames.label k l) := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  intro hf
  exact baseAllows_excludes H hs j k d l hl hc
    (R5LabelOwnershipR1F.base_sound j i d _ hf)

end Tile.Section4.Round3.P5TFSourceExclusion
#print axioms Tile.Section4.Round3.P5TFSourceExclusion.unframed_nonclosed_ne
#print axioms Tile.Section4.Round3.P5TFSourceExclusion.baseAllows_excludes
#print axioms Tile.Section4.Round3.P5TFSourceExclusion.family_face_excludes
