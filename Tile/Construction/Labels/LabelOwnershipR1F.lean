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
# F0 face-label ownership from five structural source components

Each alternative names a face of a typed component generator. The DELAY
alternative keeps its native label until `taggedSpell` applies the source's
inter-frame gate tag. The outer frame then rotates the queried direction,
adds its tag, and renders the common alphabet to the installed String label.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1F

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.F0TaggedCore

/-- A common-alphabet port emitted by one of the five source component
generators on the specified frame-zero face. -/
def sourceAllows (d : Direction 3) (g : FGlue) : Prop :=
  (((((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
      ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
    (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
      ∃ a : Tile.Construction.Passes.Delay.Core.Label,
        Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
        g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
    (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
      ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
    (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
      ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
    (∃ i : Tile.Construction.Family.F0Tdn.componentFamily.Index,
      ∃ s : String, Tile.Construction.Family.F0Tdn.componentFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s))

/-- The exact installed F-family grammar in outer frame `j`, including
direction rotation, label-tag addition, and String rendering. -/
def baseAllows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ g : FGlue,
    sourceAllows (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) g ∧
    render ((Tile.Construction.Family.FrameAction.standard String).rotLabel j g) = l

/-- Installed ownership includes the original five component grammars and,
only at odd frames, a face of an explicitly transformed TDN.12/e source role. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  baseAllows j e l ∨
    ((j = 1 ∨ j = 3) ∧ ∃ r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole,
      Tile.Construction.Family.F0.seedRuntimeImage j
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) e = some l)

private theorem plain_face {F : Tile.Construction.Family.Family String} (i : F.Index)
    (d : Direction 3) (g : FGlue)
    (h : (Tile.Construction.Family.F0TaggedCore.plainTagged F).gen i d = some g) :
    ∃ s : String, F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s := by
  change (F.gen i d).map (Tile.Construction.Family.FrameAction.tag0 String) = some g at h
  cases hs : F.gen i d with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simpa [hs] using h.symm

/-- A plain-tagged component face records its original String generator. -/
private theorem plain_source_sound (F : Tile.Construction.Family.Family String) :
    (Tile.Construction.Family.F0TaggedCore.plainTagged F).FaceLabelsIn
      (fun d g => ∃ i : F.Index, ∃ s : String,
        F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s) := by
  intro i d g h
  exact ⟨i, plain_face i d g h⟩

/-- DELAY retains the source's one nonzero tag in the common frame alphabet. -/
private theorem delay_source_sound :
    Tile.Construction.Family.F0DelayTagged.dlyTagged.FaceLabelsIn
      (fun d g => ∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
        ∃ a : Tile.Construction.Passes.Delay.Core.Label,
          Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
            g = Tile.Construction.Family.F0DelayTagged.taggedSpell a) := by
  intro i d g h
  change (Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d).map
    Tile.Construction.Family.F0DelayTagged.taggedSpell = some g at h
  cases ha : Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d with
  | none => simp [ha] at h
  | some a => exact ⟨i, a, ha, by simpa [ha] using h.symm⟩

/-- Source unions inherit the disjunction of their component grammars. -/
private theorem union_source_sound (F G : Tile.Construction.Family.Family FGlue)
    (P Q : Direction 3 → FGlue → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun d g => P d g ∨ Q d g) := by
  intro i d g h
  cases i with
  | inl i => exact Or.inl (hF i d g h)
  | inr i => exact Or.inr (hG i d g h)

/-- The four-component structural source follows its nested union shape. -/
private theorem four_source_sound :
    Tile.Construction.Family.F0Four.family.FaceLabelsIn
      (fun d g =>
        (((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
            ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
          (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
            ∃ a : Tile.Construction.Passes.Delay.Core.Label,
              Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
                g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
          (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
            ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
        (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
          ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
            g = Tile.Construction.Family.FrameAction.tag0 String s)) := by
  exact union_source_sound _ _ _ _
    (union_source_sound _ _ _ _
      (union_source_sound _ _ _ _
        (plain_source_sound Tile.Construction.Travel.TrvFamily.trvFamily)
        delay_source_sound)
      (plain_source_sound Tile.Construction.Passes.Lift.CopyFamily.lftFamily))
    (plain_source_sound Tile.Construction.Passes.Tdm.PassFamily.componentFamily)

/-- The five-way source relation covers every tagged F0 generator face. -/
theorem tagged_sound : Tile.Construction.Family.F0.taggedFamily.FaceLabelsIn sourceAllows := by
  exact union_source_sound _ _ _ _ four_source_sound
    (plain_source_sound Tile.Construction.Family.F0Tdn.componentFamily)

/-- Every face of the installed family has a component source generator at
the inverse-rotated direction and the exact rendered output label. -/
theorem base_sound (j : Fin 4) :
    (Tile.Construction.Family.F0.baseFamily j).FaceLabelsIn (baseAllows j) := by
  intro i e l h
  change ((Tile.Construction.Family.F0.taggedFamily.gen i
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j)).map render = some l at h
  obtain ⟨g', hg', hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, hrot⟩ := Option.map_eq_some_iff.mp hg'
  subst g'
  exact ⟨g, tagged_sound i _ g hg, hr⟩

/-- Every installed F-family face retains its exact old-component or odd
runtime source-role owner. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).FaceLabelsIn (allows j) := by
  intro i e l h
  have hs : (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).gen i ∈
      (Tile.Construction.Family.F0.family j).stock := Tile.Construction.Family.Family.mem_stock.mpr
          ⟨i, rfl⟩
  rcases (Tile.Construction.Family.F0.mem_stock_family_iff j _).mp hs with
    ⟨u, hu, heq⟩ | ⟨hj, r, heq⟩
  · have hb := (Tile.Construction.Family.F0.mem_stock_baseFamily_iff j _).mpr ⟨u, hu, heq⟩
    obtain ⟨b, hb⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    rw [← hb] at h
    exact Or.inl (base_sound j b e l h)
  · rw [← heq] at h
    exact Or.inr ⟨hj, r, h⟩

#print axioms base_sound
#print axioms tagged_sound
#print axioms installed_sound

end Tile.Construction.Labels.LabelOwnershipR1F
