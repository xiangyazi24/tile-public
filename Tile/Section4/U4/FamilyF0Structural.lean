/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamilyF0FourStructural
public import Tile.Section4.U4.FamilyF0TdnStructural
public import Tile.Section4.U4.FamilySeedTdn12Runtime

@[expose] public section


/-!
The complete structural F0 component and its four source frames.

The component families live first in the normalized `(String × Fin 4)`
alphabet.  A frame turns directions and adds its outer frame tag; rendering
then produces the exact String spelling used by the v7g catalog.

Seed odd-branch repair (`.tilecc/plans/SEED-ODD-BRANCH-REPAIR.md`, option a1): the
macroseed's runtime keys of branch `k` are tagged by the side `sideIdx k` they serve, so
they are ordinary standard frame images.  The former Lean-only odd-frame extension
(inverse turn, unchanged tag) is dropped: `family j = baseFamily j` on every frame.
`seedRuntimeImage j` is now the standard frame-`j` image of a frame-0 source tile
(turn `ρ^j`, tag `j`), and every source role's image lies in `baseFamily j`
(`odd_role_mem`, `seedRuntimeImage_mem_base`).
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilyF0Structural

open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FamilyF0TaggedCore

def tdnTagged : Family FGlue :=
  plainTagged Tile.Section4.U4.FamilyF0TdnStructural.componentFamily

/-- All five structural components in the common frame-zero alphabet. -/
def taggedFamily : Family FGlue :=
  Tile.Section4.U4.FamilyF0FourStructural.family.union tdnTagged

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Section4.U4.FamilyF0FourStructural.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Family.stock_union]

/-- The original catalog frame, before the odd-side runtime extension. -/
def baseFamily (j : Fin 4) : Family String :=
  (taggedFamily.frame (FrameAction.standard String) j).lift render

/-- The standard frame-`j` image of a frame-0 source tile: turned by `ρ^j`, every label
tagged `j`.  (Formerly the inverse turn with an unchanged tag; corrected by the seed
odd-branch repair.) -/
def seedRuntimeImage (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  Tile.ATAM.GlueLift.liftTile (fun l => render (l, j))
    (Tile.ATAM.rotateTile (Tile.Section4.Round3.QT.rhoPow j.val) t)

/-- Frame 1 turns by `ρ = .three` and tags `1`. -/
theorem seedRuntimeImage_one (t : PhysicalTile 3 String) :
    seedRuntimeImage 1 t = Tile.ATAM.GlueLift.liftTile (fun l => render (l, 1))
      (Tile.ATAM.rotateTile Tile.Geometry.QuarterTurn.three t) := by
  rfl

/-- Frame 3 turns by `ρ³ = .one` and tags `3`. -/
theorem seedRuntimeImage_three (t : PhysicalTile 3 String) :
    seedRuntimeImage 3 t = Tile.ATAM.GlueLift.liftTile (fun l => render (l, 3))
      (Tile.ATAM.rotateTile Tile.Geometry.QuarterTurn.one t) := by
  rfl

/-- The runtime image is the rendered standard frame image of the frame-0 tagging. -/
theorem seedRuntimeImage_eq_frame (j : Fin 4) (t : PhysicalTile 3 String) :
    seedRuntimeImage j t = Tile.ATAM.GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile j
        (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) t)) := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext d
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- Every nonempty face of the runtime image carries its unchanged frame
label tag. This lets receiver-fibre consumers exclude the new summand by
spelling, without inspecting its source-role inventory. -/
theorem seedRuntimeImage_face (j : Fin 4) (t : PhysicalTile 3 String)
    (e : Tile.Geometry.Direction 3) (l : String)
    (h : seedRuntimeImage j t e = some l) :
    ∃ a : String, render (a, j) = l := by
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply] at h
  obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, ha⟩

/-- The source-role runtime images of frame `j` (no longer a catalog summand). -/
def seedRuntimeFamily (j : Fin 4) : Family String :=
  FamilySeedTdn12Runtime.sourceFamily.map (seedRuntimeImage j)

/-- **The installed F family of frame `j`**: the standard frame image of the five
structural components, on every frame (the odd-frame extension is dropped). -/
def family (j : Fin 4) : Family String := baseFamily j

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Family.stock_lift, Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every source role's runtime image is a standard frame-`j` generator. -/
theorem seedRuntimeImage_mem_base (j : Fin 4) (r : FamilySeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (FamilySeedTdn12Runtime.sourceTile r) ∈ (baseFamily j).stock := by
  rw [mem_stock_baseFamily_iff, seedRuntimeImage_eq_frame]
  refine ⟨_, ?_, rfl⟩
  rw [tagged_stock]
  apply Finset.mem_union_right
  exact (mem_plainTagged_iff _ _).mpr
    ⟨_, FamilySeedTdn12Runtime.sourceTile_mem_component r, rfl⟩

/-- Exact stock equation: the family is its base frame on every frame; the source-role
images form a subset (`seedRuntimeImage_mem_base`), so the former odd summand adds
nothing. -/
theorem stock_family (j : Fin 4) :
    (family j).stock = (baseFamily j).stock ∪
      (if j = 1 ∨ j = 3 then
        FamilySeedTdn12Runtime.sourceFamily.stock.image (seedRuntimeImage j)
       else ∅) := by
  have hsub : FamilySeedTdn12Runtime.sourceFamily.stock.image (seedRuntimeImage j) ⊆
      (baseFamily j).stock := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r, rfl⟩ := Family.mem_stock.mp hu
    exact seedRuntimeImage_mem_base j r
  split_ifs
  · exact (Finset.union_eq_left.mpr hsub).symm
  · rw [Finset.union_empty]; rfl

/-- The family is the base frame on every frame. -/
theorem family_eq_base (j : Fin 4) : family j = baseFamily j := rfl

/-- The even frames (kept for consumers). -/
theorem family_even (j : Fin 4) (_hj : j = 0 ∨ j = 2) :
    family j = baseFamily j := rfl

/-- Every original generator is installed in its family. -/
theorem base_stock_subset (j : Fin 4) : (baseFamily j).stock ⊆ (family j).stock :=
  Finset.Subset.refl _

/-- Every source role is installed at its standard frame image, on every frame. -/
theorem odd_role_mem (j : Fin 4) (_hj : j = 1 ∨ j = 3)
    (r : FamilySeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (FamilySeedTdn12Runtime.sourceTile r) ∈ (family j).stock :=
  seedRuntimeImage_mem_base j r

/-- Frame 1 supplies each transformed source role. -/
theorem odd_one_role_mem (r : FamilySeedTdn12Runtime.SourceRole) :
    seedRuntimeImage 1 (FamilySeedTdn12Runtime.sourceTile r) ∈ (family 1).stock :=
  odd_role_mem 1 (Or.inl rfl) r

/-- Frame 3 supplies each transformed source role. -/
theorem odd_three_role_mem (r : FamilySeedTdn12Runtime.SourceRole) :
    seedRuntimeImage 3 (FamilySeedTdn12Runtime.sourceTile r) ∈ (family 3).stock :=
  odd_role_mem 3 (Or.inr rfl) r

/-- Membership: a standard frame generator, or (on odd frames) a source role's standard
image, which is itself a frame generator. -/
theorem mem_stock_family_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family j).stock ↔
      (∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t) ∨
      ((j = 1 ∨ j = 3) ∧ ∃ r : FamilySeedTdn12Runtime.SourceRole,
        seedRuntimeImage j (FamilySeedTdn12Runtime.sourceTile r) = t) := by
  rw [← mem_stock_baseFamily_iff]
  constructor
  · exact Or.inl
  · rintro (h | ⟨-, r, rfl⟩)
    · exact h
    · exact seedRuntimeImage_mem_base j r

#print axioms seedRuntimeImage_face
#print axioms seedRuntimeImage_one
#print axioms seedRuntimeImage_three
#print axioms tagged_stock
#print axioms stock_baseFamily
#print axioms stock_family
#print axioms seedRuntimeImage_mem_base
#print axioms family_even
#print axioms base_stock_subset
#print axioms odd_role_mem
#print axioms odd_one_role_mem
#print axioms odd_three_role_mem
#print axioms mem_stock_family_iff

end Tile.Section4.U4.FamilyF0Structural
