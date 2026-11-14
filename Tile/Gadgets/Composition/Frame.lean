/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.ExactSuccessor

/-!
# Rigid placement of a primitive in a common coordinate frame

Putting two gadgets next to each other raises a question the single-gadget
layer never had to answer.  Each primitive is designed in its own local
coordinates, while a composite lives in one shared frame.  This module supplies
the rigid motion that carries a designed primitive into that frame, and the
union operation that lets two placed bodies be discussed as a single region.

## What is proved here

* Translation commutes with every derived region of a footprint: collar, owned
  region, escape ring, scanned region, owned face family and outward face
  family.  A rigid motion cannot change *which* cells a gadget owns, only
  *where* they are.  The proofs run through `Gadgets.mem_rim_iff` and
  `Geometry.Adjacent.translate_iff`, so they hold in every dimension and for
  every displacement; nothing is settled by evaluating a finite set.
* `Footprint.owned_union`: the owned region of a union of cores is the union of
  the owned regions.  This is the ownership statement a non-overlap argument
  needs.  It is not a formality: `owned A = A ∪ (N A \ A)`, and while the
  neighbourhood operator `N` distributes over union, the set difference does
  not, so the two difference operations really do have to be recombined.
* `Footprint.escapeRing_union_subset`: the escape ring of a union is *contained
  in* the union of the escape rings.  One inclusion only.  Equality is false,
  and the smallest witness is one-dimensional: with cores `{0}` and `{1}` the
  owned regions are `{-1, 0, 1}` and `{0, 1, 2}`, whose escape rings are
  `{-2, 2}` and `{-1, 3}`; the union's owned region `{-1, 0, 1, 2}` has escape
  ring `{-2, 3}`.  The cells `-1` and `2` are escapes for one gadget alone but
  are interior to the pair.  That arithmetic is a remark about the definitions
  and is not claimed as a theorem below.

## What is deliberately absent

Nothing here composes two certificates.  Translation carries *declared* data
into a shared frame; it says nothing whatsoever about the runs of a composite,
and no declaration below may be read as a step toward such a claim.
-/

namespace Tile
namespace Gadgets
namespace Composition

open Tile.ATAM
open Tile.Checker

variable {d : ℕ}

/-! ## 1. Translating a finite region of cells -/

/-- A cell lies in a translated region exactly when moving it back by the same
displacement lands it in the original region. -/
theorem mem_image_translate_iff (v : Geometry.Position d)
    (s : Finset (Geometry.Position d)) (q : Geometry.Position d) :
    q ∈ s.image (Geometry.Position.translate v) ↔
      Geometry.Position.translate (-v) q ∈ s := by
  constructor
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simpa using hp
  · intro hq
    exact Finset.mem_image.mpr
      ⟨Geometry.Position.translate (-v) q, hq, by simp⟩

/-- Moving a region rigidly moves its one-cell rim by the same displacement.
The rim is defined by adjacency and non-membership, and both are invariant
under a common translation, so this is a statement about the grid rather than
about any particular finite set. -/
theorem rim_image_translate (v : Geometry.Position d)
    (s : Finset (Geometry.Position d)) :
    rim (s.image (Geometry.Position.translate v)) =
      (rim s).image (Geometry.Position.translate v) := by
  ext q
  have hqr : Geometry.Position.translate v
      (Geometry.Position.translate (-v) q) = q := by simp
  constructor
  · intro hq
    obtain ⟨⟨p, hp, hadj⟩, hout⟩ := (mem_rim_iff _ q).mp hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr
      ⟨Geometry.Position.translate (-v) q, ?_, hqr⟩
    refine (mem_rim_iff s _).mpr ⟨⟨a, ha, ?_⟩, ?_⟩
    · refine (Geometry.Adjacent.translate_iff v a _).mp ?_
      rw [hqr]
      exact hadj
    · intro hmem
      exact hout (Finset.mem_image.mpr
        ⟨Geometry.Position.translate (-v) q, hmem, hqr⟩)
  · intro hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨a, ha, hadj⟩, hout⟩ := (mem_rim_iff s r).mp hr
    refine (mem_rim_iff _ _).mpr
      ⟨⟨Geometry.Position.translate v a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        Geometry.Adjacent.translate v hadj⟩, ?_⟩
    intro hmem
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hmem
    have hbr : b = r := Geometry.Position.translate_injective v hbeq
    exact hout (hbr ▸ hb)

/-! ## 2. Rigid placement of a footprint -/

/-- The rigid placement of a designed footprint at a chosen offset: every core
cell moves by the same lattice vector, and every derived region moves with
it. -/
def Footprint.translate (v : Geometry.Position d) (F : Footprint d) :
    Footprint d :=
  ⟨F.core.image (Geometry.Position.translate v)⟩

/-- The body of a placed footprint consists of the placed core cells, and of
nothing else. -/
@[simp]
theorem Footprint.translate_core (v : Geometry.Position d) (F : Footprint d) :
    (Footprint.translate v F).core =
      F.core.image (Geometry.Position.translate v) := rfl

/-- The interaction collar of a placed footprint is the placed collar: a rigid
motion does not create or destroy collar cells. -/
theorem Footprint.translate_collar (v : Geometry.Position d)
    (F : Footprint d) :
    (Footprint.translate v F).collar =
      F.collar.image (Geometry.Position.translate v) :=
  rim_image_translate v F.core

/-- A placed footprint owns exactly the placed owned region, so ownership is a
property of the design and not of where it was put. -/
theorem Footprint.translate_owned (v : Geometry.Position d)
    (F : Footprint d) :
    (Footprint.translate v F).owned =
      F.owned.image (Geometry.Position.translate v) := by
  have h : (Footprint.translate v F).core ∪ (Footprint.translate v F).collar
      = (F.core ∪ F.collar).image (Geometry.Position.translate v) := by
    rw [Finset.image_union, Footprint.translate_core,
      Footprint.translate_collar]
  exact h

/-- The escape ring travels with the gadget: a first departure from the placed
owned region is the placed image of a first departure from the original. -/
theorem Footprint.translate_escapeRing (v : Geometry.Position d)
    (F : Footprint d) :
    (Footprint.translate v F).escapeRing =
      F.escapeRing.image (Geometry.Position.translate v) := by
  have h : rim ((Footprint.translate v F).owned)
      = (rim F.owned).image (Geometry.Position.translate v) := by
    rw [Footprint.translate_owned, rim_image_translate]
  exact h

/-- The finite region a checker has to visit moves rigidly with the gadget, so
placing a primitive cannot enlarge or shrink its scan. -/
theorem Footprint.translate_scanned (v : Geometry.Position d)
    (F : Footprint d) :
    (Footprint.translate v F).scanned =
      F.scanned.image (Geometry.Position.translate v) := by
  have h : (Footprint.translate v F).owned ∪
        (Footprint.translate v F).escapeRing
      = (F.owned ∪ F.escapeRing).image (Geometry.Position.translate v) := by
    rw [Finset.image_union, Footprint.translate_owned,
      Footprint.translate_escapeRing]
  exact h

/-- Every oriented face of a placed owned cell is the placed image of an
oriented face of the original owned cell, with the same direction. -/
theorem Footprint.translate_ownedFaces (v : Geometry.Position d)
    (F : Footprint d) :
    (Footprint.translate v F).ownedFaces =
      F.ownedFaces.image (Geometry.Face.translate v) := by
  ext f
  constructor
  · intro hf
    have hcell : f.cell ∈ (Footprint.translate v F).owned :=
      (Gadgets.Footprint.mem_ownedFaces_iff _ f).mp hf
    rw [Footprint.translate_owned] at hcell
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hcell
    refine Finset.mem_image.mpr
      ⟨Geometry.Face.mk p f.direction, ?_, Geometry.Face.ext hpe rfl⟩
    exact (Gadgets.Footprint.mem_ownedFaces_iff F _).mpr hp
  · intro hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    have hcell : g.cell ∈ F.owned :=
      (Gadgets.Footprint.mem_ownedFaces_iff F g).mp hg
    refine (Gadgets.Footprint.mem_ownedFaces_iff _ _).mpr ?_
    rw [Footprint.translate_owned]
    exact Finset.mem_image.mpr ⟨g.cell, hcell, rfl⟩

/-- The faces leaving a placed gadget are exactly the placed images of the
faces leaving the original.  Both the cell side and the far side move by the
same vector, so no face changes its classification when the gadget is put into
a shared frame. -/
theorem Footprint.translate_outwardFaces (v : Geometry.Position d)
    (F : Footprint d) :
    (Footprint.translate v F).outwardFaces =
      F.outwardFaces.image (Geometry.Face.translate v) := by
  ext f
  constructor
  · intro hf
    obtain ⟨hcell, hneighbor⟩ :=
      (Gadgets.Footprint.mem_outwardFaces_iff _ f).mp hf
    rw [Footprint.translate_owned] at hcell hneighbor
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hcell
    refine Finset.mem_image.mpr
      ⟨Geometry.Face.mk p f.direction, ?_, Geometry.Face.ext hpe rfl⟩
    refine (Gadgets.Footprint.mem_outwardFaces_iff F _).mpr ⟨hp, ?_⟩
    intro hmem
    refine hneighbor (Finset.mem_image.mpr
      ⟨(Geometry.Face.mk p f.direction).neighbor, hmem, ?_⟩)
    change Geometry.Position.translate v
      (Geometry.Position.translate f.direction.step p) = f.neighbor
    rw [Geometry.Position.translate_commute, hpe]
    rfl
  · intro hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hcell, hneighbor⟩ :=
      (Gadgets.Footprint.mem_outwardFaces_iff F g).mp hg
    refine (Gadgets.Footprint.mem_outwardFaces_iff _ _).mpr ⟨?_, ?_⟩
    · rw [Footprint.translate_owned]
      exact Finset.mem_image.mpr ⟨g.cell, hcell, rfl⟩
    · rw [Footprint.translate_owned, Geometry.Face.translate_neighbor]
      intro hmem
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hmem
      have hbn : b = g.neighbor :=
        Geometry.Position.translate_injective v hbeq
      exact hneighbor (hbn ▸ hb)

/-! ## 3. Two bodies in one frame -/

/-- The single region occupied by two footprints placed in a common frame. -/
def Footprint.union (F G : Footprint d) : Footprint d := ⟨F.core ∪ G.core⟩

/-- A cell belongs to the combined body exactly when it belongs to one of the
two bodies being combined. -/
@[simp]
theorem Footprint.union_core (F G : Footprint d) :
    (Footprint.union F G).core = F.core ∪ G.core := rfl

/-- A cell just outside a union is just outside one of the two pieces.  The
converse fails, because a cell outside one piece can be swallowed by the
other. -/
theorem rim_union_subset (s t : Finset (Geometry.Position d)) :
    rim (s ∪ t) ⊆ rim s ∪ rim t := by
  intro q hq
  obtain ⟨⟨p, hp, hadj⟩, hout⟩ := (mem_rim_iff _ q).mp hq
  rcases Finset.mem_union.mp hp with hps | hpt
  · exact Finset.mem_union_left _ ((mem_rim_iff s q).mpr
      ⟨⟨p, hps, hadj⟩, fun h => hout (Finset.mem_union_left _ h)⟩)
  · exact Finset.mem_union_right _ ((mem_rim_iff t q).mpr
      ⟨⟨p, hpt, hadj⟩, fun h => hout (Finset.mem_union_right _ h)⟩)

/-- **Ownership adds up.**  Two gadgets placed in one frame own exactly the
union of what each owns separately, so an overlap of the composite's owned
region is an overlap of the pieces and nothing is silently annexed.

The content is that the collar of the union is not the union of the collars —
a cell can be collar of one core and core of the other — yet after adding the
cores back in, the two descriptions coincide. -/
theorem Footprint.owned_union (F G : Footprint d) :
    (Footprint.union F G).owned = F.owned ∪ G.owned := by
  ext q
  constructor
  · intro hq
    rcases (Gadgets.Footprint.mem_owned_iff _ q).mp hq with hcore | hcollar
    · rcases Finset.mem_union.mp hcore with h | h
      · exact Finset.mem_union_left _
          (Gadgets.Footprint.core_subset_owned F h)
      · exact Finset.mem_union_right _
          (Gadgets.Footprint.core_subset_owned G h)
    · have hrim : q ∈ rim (F.core ∪ G.core) := hcollar
      rcases Finset.mem_union.mp (rim_union_subset F.core G.core hrim) with
        h | h
      · exact Finset.mem_union_left _
          (Gadgets.Footprint.collar_subset_owned F h)
      · exact Finset.mem_union_right _
          (Gadgets.Footprint.collar_subset_owned G h)
  · intro hq
    by_cases hcore : q ∈ F.core ∪ G.core
    · exact (Gadgets.Footprint.mem_owned_iff _ q).mpr (Or.inl hcore)
    · refine (Gadgets.Footprint.mem_owned_iff _ q).mpr (Or.inr ?_)
      have hgoal : q ∈ rim (F.core ∪ G.core) := by
        refine (mem_rim_iff _ q).mpr ⟨?_, hcore⟩
        rcases Finset.mem_union.mp hq with h | h
        · rcases (Gadgets.Footprint.mem_owned_iff F q).mp h with hc | hcol
          · exact absurd (Finset.mem_union_left _ hc) hcore
          · obtain ⟨⟨p, hp, hadj⟩, -⟩ :=
              (Gadgets.Footprint.mem_collar_iff F q).mp hcol
            exact ⟨p, Finset.mem_union_left _ hp, hadj⟩
        · rcases (Gadgets.Footprint.mem_owned_iff G q).mp h with hc | hcol
          · exact absurd (Finset.mem_union_right _ hc) hcore
          · obtain ⟨⟨p, hp, hadj⟩, -⟩ :=
              (Gadgets.Footprint.mem_collar_iff G q).mp hcol
            exact ⟨p, Finset.mem_union_right _ hp, hadj⟩
      exact hgoal

/-- Everything the first gadget owns is still owned by the pair. -/
theorem Footprint.owned_subset_union_left (F G : Footprint d) :
    F.owned ⊆ (Footprint.union F G).owned := by
  rw [Footprint.owned_union]
  exact Finset.subset_union_left

/-- Everything the second gadget owns is still owned by the pair. -/
theorem Footprint.owned_subset_union_right (F G : Footprint d) :
    G.owned ⊆ (Footprint.union F G).owned := by
  rw [Footprint.owned_union]
  exact Finset.subset_union_right

/-- **One inclusion only.**  A first departure from the pair is a first
departure from at least one piece, so the composite escape ring is covered by
the two individual escape rings.  The reverse inclusion is false: see the
one-dimensional cores `{0}` and `{1}` in the module docstring, where `-1` and
`2` escape a single gadget but are interior to the pair. -/
theorem Footprint.escapeRing_union_subset (F G : Footprint d) :
    (Footprint.union F G).escapeRing ⊆ F.escapeRing ∪ G.escapeRing := by
  have h : (Footprint.union F G).escapeRing = rim (F.owned ∪ G.owned) := by
    have hrewrite : rim ((Footprint.union F G).owned)
        = rim (F.owned ∪ G.owned) := by rw [Footprint.owned_union]
    exact hrewrite
  rw [h]
  exact rim_union_subset F.owned G.owned

/-- The pair never forces a checker outside the two individual scans. -/
theorem Footprint.scanned_union_subset (F G : Footprint d) :
    (Footprint.union F G).scanned ⊆ F.scanned ∪ G.scanned := by
  intro q hq
  rcases (Gadgets.Footprint.mem_scanned_iff _ q).mp hq with howned | hescape
  · rw [Footprint.owned_union] at howned
    rcases Finset.mem_union.mp howned with h | h
    · exact Finset.mem_union_left _
        (Gadgets.Footprint.owned_subset_scanned F h)
    · exact Finset.mem_union_right _
        (Gadgets.Footprint.owned_subset_scanned G h)
  · rcases Finset.mem_union.mp
      (Footprint.escapeRing_union_subset F G hescape) with h | h
    · exact Finset.mem_union_left _
        (Gadgets.Footprint.escapeRing_subset_scanned F h)
    · exact Finset.mem_union_right _
        (Gadgets.Footprint.escapeRing_subset_scanned G h)

/-! ## 4. Rigid placement of a whole gadget declaration -/

section Declaration

variable {Label : Type*} [DecidableEq Label]

/-- Moving one immutable environment fact to a new position while keeping its
tile.  Packaged as an embedding because distinct facts stay distinct: the
displacement is invertible. -/
def translateFactEmbedding (v : Geometry.Position d) :
    Geometry.Position d × TileType d (GluePort Label) ↪
      Geometry.Position d × TileType d (GluePort Label) where
  toFun pt := (Geometry.Position.translate v pt.1, pt.2)
  inj' := by
    rintro ⟨p, s⟩ ⟨q, t⟩ h
    have hpos : Geometry.Position.translate v p
        = Geometry.Position.translate v q := by
      simpa using congrArg Prod.fst h
    have htile : s = t := by simpa using congrArg Prod.snd h
    rw [Geometry.Position.translate_injective v hpos, htile]

omit [DecidableEq Label] in
/-- Moving a fact changes where it is asserted and leaves the asserted tile
untouched. -/
@[simp]
theorem translateFactEmbedding_apply (v : Geometry.Position d)
    (pt : Geometry.Position d × TileType d (GluePort Label)) :
    translateFactEmbedding v pt =
      (Geometry.Position.translate v pt.1, pt.2) := rfl

/-- The placed environment mode: the same immutable tiles, at the displaced
cells.  Uniqueness of the tile at a cell survives the move because the
displacement is injective, so the placed table is genuine mode data and not a
weakened copy. -/
def EnvironmentMode.translate (v : Geometry.Position d)
    (E : EnvironmentMode d Label) : EnvironmentMode d Label where
  factList := E.factList.map (translateFactEmbedding v)
  factUnique := by
    intro pt hpt pt' hpt' hfst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hpt
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hpt'
    simp only [translateFactEmbedding_apply] at hfst ⊢
    exact E.factUnique a ha b hb
      (Geometry.Position.translate_injective v hfst)

/-- The placed mode asserts exactly the moved copies of the original facts, so
placement neither adds nor drops an immutable commitment. -/
@[simp]
theorem EnvironmentMode.translate_factList (v : Geometry.Position d)
    (E : EnvironmentMode d Label) :
    (EnvironmentMode.translate v E).factList =
      E.factList.map (translateFactEmbedding v) := rfl

/-- A displaced fact is recorded by the placed mode exactly when the original
fact was recorded by the original mode. -/
theorem EnvironmentMode.mem_translate_factList_iff (v : Geometry.Position d)
    (E : EnvironmentMode d Label) (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (Geometry.Position.translate v p, tile) ∈
        (EnvironmentMode.translate v E).factList ↔
      (p, tile) ∈ E.factList := by
  constructor
  · intro hmem
    obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hmem
    simp only [translateFactEmbedding_apply, Prod.mk.injEq] at heq
    obtain ⟨hpos, htile⟩ := heq
    have hp : a.1 = p := Geometry.Position.translate_injective v hpos
    have : a = (p, tile) := Prod.ext hp htile
    rwa [this] at ha
  · intro hmem
    exact Finset.mem_map.mpr ⟨(p, tile), hmem, rfl⟩

/-- The placed gadget declaration: footprint, environment table and declared
port faces all carried by the same rigid motion. -/
def GadgetSpec.translate (v : Geometry.Position d) (G : GadgetSpec d Label) :
    GadgetSpec d Label where
  footprint := Footprint.translate v G.footprint
  env := EnvironmentMode.translate v G.env
  ports := G.ports.image (Geometry.Face.translate v)

/-- A placed gadget occupies the placed footprint: the geometry it declares is
carried by the same rigid motion as the gadget itself. -/
@[simp]
theorem GadgetSpec.translate_footprint (v : Geometry.Position d)
    (G : GadgetSpec d Label) :
    (GadgetSpec.translate v G).footprint =
      Footprint.translate v G.footprint := rfl

/-- A placed gadget runs against the placed environment, so its immutable
surroundings move with it rather than staying behind at the design origin. -/
@[simp]
theorem GadgetSpec.translate_env (v : Geometry.Position d)
    (G : GadgetSpec d Label) :
    (GadgetSpec.translate v G).env =
      EnvironmentMode.translate v G.env := rfl

/-- A placed gadget exposes glue at the moved copies of its declared faces,
each keeping its original outward direction. -/
@[simp]
theorem GadgetSpec.translate_ports (v : Geometry.Position d)
    (G : GadgetSpec d Label) :
    (GadgetSpec.translate v G).ports =
      G.ports.image (Geometry.Face.translate v) := rfl

/-- **Placement preserves a well-formed port declaration.**  A gadget that only
declares faces genuinely leaving its owned region still only does so after it
is moved into a shared frame, so putting a primitive somewhere cannot turn an
internal step into a port action. -/
theorem GadgetSpec.translate_portsWellFormed (v : Geometry.Position d)
    (G : GadgetSpec d Label) (hwf : G.PortsWellFormed) :
    (GadgetSpec.translate v G).PortsWellFormed := by
  have hout : (GadgetSpec.translate v G).footprint.outwardFaces
      = G.footprint.outwardFaces.image (Geometry.Face.translate v) :=
    Footprint.translate_outwardFaces v G.footprint
  change (GadgetSpec.translate v G).ports ⊆
    (GadgetSpec.translate v G).footprint.outwardFaces
  rw [GadgetSpec.translate_ports, hout]
  exact Finset.image_subset_image hwf

end Declaration


end Composition
end Gadgets
end Tile
