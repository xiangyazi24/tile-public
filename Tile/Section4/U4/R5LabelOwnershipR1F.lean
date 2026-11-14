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
# F0 face-label ownership from five structural source components

Each alternative names a face of a typed component generator. The DELAY
alternative keeps its native label until `taggedSpell` applies the source's
inter-frame gate tag. The outer frame then rotates the queried direction,
adds its tag, and renders the common alphabet to the installed String label.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.R5LabelOwnershipR1F

open Tile.ATAM Tile.Geometry
open FamilyF0TaggedCore

/-- A common-alphabet port emitted by one of the five source component
generators on the specified frame-zero face. -/
def sourceAllows (d : Direction 3) (g : FGlue) : Prop :=
  (((((∃ i : TravelTrvR5Family.trvFamily.Index,
      ∃ s : String, TravelTrvR5Family.trvFamily.gen i d = some s ∧
        g = FrameAction.tag0 String s) ∨
    (∃ i : DelayStructuralInventory.delayFamily.Index,
      ∃ a : DelayStructuralCore.Label,
        DelayStructuralInventory.delayFamily.gen i d = some a ∧
        g = FamilyF0DelayTagged.taggedSpell a)) ∨
    (∃ i : LiftCopyR5Family.lftFamily.Index,
      ∃ s : String, LiftCopyR5Family.lftFamily.gen i d = some s ∧
        g = FrameAction.tag0 String s)) ∨
    (∃ i : TdmStructuralPassFamily.componentFamily.Index,
      ∃ s : String, TdmStructuralPassFamily.componentFamily.gen i d = some s ∧
        g = FrameAction.tag0 String s)) ∨
    (∃ i : FamilyF0TdnStructural.componentFamily.Index,
      ∃ s : String, FamilyF0TdnStructural.componentFamily.gen i d = some s ∧
        g = FrameAction.tag0 String s))

/-- The exact installed F-family grammar in outer frame `j`, including
direction rotation, label-tag addition, and String rendering. -/
def baseAllows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ g : FGlue,
    sourceAllows (((FrameAction.standard String).rotDir j).symm e) g ∧
    render ((FrameAction.standard String).rotLabel j g) = l

/-- Installed ownership includes the original five component grammars and,
only at odd frames, a face of an explicitly transformed TDN.12/e source role. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  baseAllows j e l ∨
    ((j = 1 ∨ j = 3) ∧ ∃ r : FamilySeedTdn12Runtime.SourceRole,
      FamilyF0Structural.seedRuntimeImage j
        (FamilySeedTdn12Runtime.sourceTile r) e = some l)

private theorem plain_face {F : Family String} (i : F.Index)
    (d : Direction 3) (g : FGlue)
    (h : (FamilyF0TaggedCore.plainTagged F).gen i d = some g) :
    ∃ s : String, F.gen i d = some s ∧ g = FrameAction.tag0 String s := by
  change (F.gen i d).map (FrameAction.tag0 String) = some g at h
  cases hs : F.gen i d with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simpa [hs] using h.symm

/-- A plain-tagged component face records its original String generator. -/
private theorem plain_source_sound (F : Family String) :
    (FamilyF0TaggedCore.plainTagged F).FaceLabelsIn
      (fun d g => ∃ i : F.Index, ∃ s : String,
        F.gen i d = some s ∧ g = FrameAction.tag0 String s) := by
  intro i d g h
  exact ⟨i, plain_face i d g h⟩

/-- DELAY retains the source's one nonzero tag in the common frame alphabet. -/
private theorem delay_source_sound :
    FamilyF0DelayTagged.dlyTagged.FaceLabelsIn
      (fun d g => ∃ i : DelayStructuralInventory.delayFamily.Index,
        ∃ a : DelayStructuralCore.Label,
          DelayStructuralInventory.delayFamily.gen i d = some a ∧
            g = FamilyF0DelayTagged.taggedSpell a) := by
  intro i d g h
  change (DelayStructuralInventory.delayFamily.gen i d).map
    FamilyF0DelayTagged.taggedSpell = some g at h
  cases ha : DelayStructuralInventory.delayFamily.gen i d with
  | none => simp [ha] at h
  | some a => exact ⟨i, a, ha, by simpa [ha] using h.symm⟩

/-- Source unions inherit the disjunction of their component grammars. -/
private theorem union_source_sound (F G : Family FGlue)
    (P Q : Direction 3 → FGlue → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun d g => P d g ∨ Q d g) := by
  intro i d g h
  cases i with
  | inl i => exact Or.inl (hF i d g h)
  | inr i => exact Or.inr (hG i d g h)

/-- The four-component structural source follows its nested union shape. -/
private theorem four_source_sound :
    FamilyF0FourStructural.family.FaceLabelsIn
      (fun d g =>
        (((∃ i : TravelTrvR5Family.trvFamily.Index,
            ∃ s : String, TravelTrvR5Family.trvFamily.gen i d = some s ∧
              g = FrameAction.tag0 String s) ∨
          (∃ i : DelayStructuralInventory.delayFamily.Index,
            ∃ a : DelayStructuralCore.Label,
              DelayStructuralInventory.delayFamily.gen i d = some a ∧
                g = FamilyF0DelayTagged.taggedSpell a)) ∨
          (∃ i : LiftCopyR5Family.lftFamily.Index,
            ∃ s : String, LiftCopyR5Family.lftFamily.gen i d = some s ∧
              g = FrameAction.tag0 String s)) ∨
        (∃ i : TdmStructuralPassFamily.componentFamily.Index,
          ∃ s : String, TdmStructuralPassFamily.componentFamily.gen i d = some s ∧
            g = FrameAction.tag0 String s)) := by
  exact union_source_sound _ _ _ _
    (union_source_sound _ _ _ _
      (union_source_sound _ _ _ _
        (plain_source_sound TravelTrvR5Family.trvFamily)
        delay_source_sound)
      (plain_source_sound LiftCopyR5Family.lftFamily))
    (plain_source_sound TdmStructuralPassFamily.componentFamily)

/-- The five-way source relation covers every tagged F0 generator face. -/
theorem tagged_sound : FamilyF0Structural.taggedFamily.FaceLabelsIn sourceAllows := by
  exact union_source_sound _ _ _ _ four_source_sound
    (plain_source_sound FamilyF0TdnStructural.componentFamily)

/-- Every face of the installed family has a component source generator at
the inverse-rotated direction and the exact rendered output label. -/
theorem base_sound (j : Fin 4) :
    (FamilyF0Structural.baseFamily j).FaceLabelsIn (baseAllows j) := by
  intro i e l h
  change ((FamilyF0Structural.taggedFamily.gen i
    (((FrameAction.standard String).rotDir j).symm e)).map
      ((FrameAction.standard String).rotLabel j)).map render = some l at h
  obtain ⟨g', hg', hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, hrot⟩ := Option.map_eq_some_iff.mp hg'
  subst g'
  exact ⟨g, tagged_sound i _ g hg, hr⟩

/-- Every installed F-family face retains its exact old-component or odd
runtime source-role owner. -/
theorem installed_sound (j : Fin 4) :
    (R5Inventory.r5Inventory.family (.f j)).FaceLabelsIn (allows j) := by
  intro i e l h
  have hs : (R5Inventory.r5Inventory.family (.f j)).gen i ∈
      (FamilyF0Structural.family j).stock := Family.mem_stock.mpr ⟨i, rfl⟩
  rcases (FamilyF0Structural.mem_stock_family_iff j _).mp hs with
    ⟨u, hu, heq⟩ | ⟨hj, r, heq⟩
  · have hb := (FamilyF0Structural.mem_stock_baseFamily_iff j _).mpr ⟨u, hu, heq⟩
    obtain ⟨b, hb⟩ := Family.mem_stock.mp hb
    rw [← hb] at h
    exact Or.inl (base_sound j b e l h)
  · rw [← heq] at h
    exact Or.inr ⟨hj, r, h⟩

#print axioms base_sound
#print axioms tagged_sound
#print axioms installed_sound

end Tile.Section4.U4.R5LabelOwnershipR1F
