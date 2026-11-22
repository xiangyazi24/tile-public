/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailFSourceTransport

/-! A mixed source invariant for framed F exclusions. Separating literal
prefixes handle namespace distinctions; unframed nonclosed source spellings
handle mode-suffixed copies without inspecting arbitrary string replacement.
Both alternatives compare all normalized source/outer/query frame sums. -/
set_option autoImplicit false
namespace Tile.Construction.Family.ProbeTailFSourceExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore (HeadIn)
open Tile.Construction.Family.ProbeTailFSourceTransport (SepStem render_rotLabel)
open Tile.Construction.Family.ProbeTailOwnStrings (Unframed lastChar)
open Tile.Construction.Prefix.EvenSourceLabels (Closed)
open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- A source spelling excluded from every framed closed query in the head class. -/
def SourceOK (H : List String) (s : String) : Prop :=
  SepStem H s ∨ (Unframed s ∧ ¬ Closed s)

/-- Unframed nonclosed source strings never equal a framed closed source
string, even if either normalized frame is zero. -/
theorem unframed_nonclosed_ne (s l : String) (hs : Unframed s)
    (hn : ¬ Closed s) (hl : Closed l) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  by_cases hj : j = 0
  · subst j
    rw [Tile.Construction.Frames.Frozen.label_zero]
    by_cases hk : k = 0
    · subst k
      rw [Tile.Construction.Frames.Frozen.label_zero]
      intro he
      exact hn (by simpa only [he] using hl)
    · exact hs k hk l
  · exact Ne.symm (Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed hj hl hn)

/-- The mixed source invariant excludes arbitrary framed closed head queries. -/
theorem SourceOK.framed_ne {H : List String} {s : String} (hs : SourceOK H s)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (Tile.Construction.Frames.Frozen.suffix j)).not_headIn
    have hm : HeadIn H (Tile.Construction.Frames.Frozen.label k l) :=
      Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hc
          (Tile.Construction.Frames.Frozen.suffix k)
    intro he
    apply hn
    change HeadIn H (Tile.Construction.Frames.Frozen.label j s)
    rw [he]
    exact hm
  · exact unframed_nonclosed_ne s l hu hn hl j k

/-- The exact tagged rendering is a frame of the raw first projection, with
source and outer tags normalized together. -/
theorem render_ne {H : List String} (g : FGlue) (hg : SourceOK H g.1)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    render ((FrameAction.standard String).rotLabel j g) ≠
        Tile.Construction.Frames.Frozen.label k l := by
  rw [render_rotLabel]
  exact hg.framed_ne (g.2 + j) k l hl hc

/-- Actual component-generator producers imply the mixed invariant for the
complete tagged source relation. DELAY keeps its raw base projection. -/
theorem source_ok_of_components (H : List String)
    (htrv : Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ s => SourceOK H s))
    (hdly : Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => SourceOK H (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1))
    (hlft : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn
        (fun _ s => SourceOK H s))
    (htdm : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
        (fun _ s => SourceOK H s))
    (htdn : Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn (fun _ s => SourceOK H s))
    (d : Direction 3) (g : FGlue) (hg : Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d
        g) :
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
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (j k : Fin 4) (d : Direction 3) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    ¬ Tile.Construction.Labels.LabelOwnershipR1F.baseAllows j d
        (Tile.Construction.Frames.Frozen.label k l) := by
  rintro ⟨g, hg, he⟩
  exact render_ne g (hs _ g hg) j k l hl hc he

/-- Every actual F-family stock face inherits the closed-query exclusion. -/
theorem family_face_excludes (H : List String)
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (j k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.OwnedCore.Inv.family (.f j)).stock)
    (d : Direction 3) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    t d ≠ some (Tile.Construction.Frames.Frozen.label k l) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  exact baseAllows_excludes H hs j k d l hl hc
    (Tile.Construction.Labels.LabelOwnershipR1F.base_sound j i d _ hf)

end Tile.Construction.Family.ProbeTailFSourceExclusion
#print axioms Tile.Construction.Family.ProbeTailFSourceExclusion.unframed_nonclosed_ne
#print axioms Tile.Construction.Family.ProbeTailFSourceExclusion.baseAllows_excludes
#print axioms Tile.Construction.Family.ProbeTailFSourceExclusion.family_face_excludes
