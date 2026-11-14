/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System

@[expose] public section


/-!
# Gadget footprints: core, collar, escape ring, and outward faces

This module is part of a **certified reimplementation** foundation for the
positive construction.  Section 4 of the source does not fix a universal tile
set, exact coordinates, or primitive contracts, so the finite regions used by a
gadget checker have to be defined here rather than transcribed.  Nothing in
this file asserts that a concrete Section 4 primitive has been certified; the
file supplies only the generic geometry a later constant primitive will
instantiate.

Everything is dimension generic in `d`.  A cell of the `d`-dimensional grid has
`2 * d` oriented faces, and `card_cellFaces` is the theorem that says so, so no
downstream enumeration can quietly cover four faces in dimension three.

The load-bearing result is `Footprint.mem_scanned_of_canAttach`: under the
confinement invariant, *every* semantically attachable position lies in the
finite `scanned` region.  It is derived from the attachment rule — a positive
temperature forces a supporting side, hence an occupied neighbour — and is the
reason a finite scan can be complete.  It is proved, not assumed.
-/

namespace Tile
namespace Gadgets

open ATAM

variable {d : ℕ}

/-- The `2 * d` grid neighbours of one lattice cell. -/
def neighborhood (p : Geometry.Position d) : Finset (Geometry.Position d) :=
  Finset.univ.image fun e : Geometry.Direction d =>
    Geometry.Position.translate e.step p

@[simp]
theorem mem_neighborhood_iff (p q : Geometry.Position d) :
    q ∈ neighborhood p ↔ Geometry.Adjacent p q := by
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨e, _, he⟩
    exact ⟨e, he.symm⟩
  · rintro ⟨e, rfl⟩
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩

/-- Distinct signed axes reach distinct neighbours of a fixed cell. -/
theorem translate_step_injective (p : Geometry.Position d) :
    Function.Injective fun e : Geometry.Direction d =>
      Geometry.Position.translate e.step p := by
  intro e f hstep
  apply Geometry.Direction.step_injective
  funext i
  have hcoord := congrFun hstep i
  simp only [Geometry.Position.translate_apply] at hcoord
  omega

/-- A signed axis is a pair of an axis and a sign. -/
theorem card_axisSign : Fintype.card Geometry.AxisSign = 2 := rfl

/-- Each grid cell has exactly `2 * d` oriented directions. -/
theorem card_directions (d : ℕ) : Fintype.card (Geometry.Direction d) = 2 * d := by
  rw [Fintype.card_congr Geometry.Direction.equivProd, Fintype.card_prod,
    Fintype.card_fin, card_axisSign, Nat.mul_comm]

/-- Each grid cell has exactly `2 * d` grid neighbours. -/
theorem card_neighborhood (p : Geometry.Position d) :
    (neighborhood p).card = 2 * d := by
  rw [neighborhood,
    Finset.card_image_of_injective _ (translate_step_injective p),
    Finset.card_univ, card_directions]

/-- The one-cell ring of positions immediately outside a finite region. -/
def rim (s : Finset (Geometry.Position d)) : Finset (Geometry.Position d) :=
  s.biUnion neighborhood \ s

theorem mem_rim_iff (s : Finset (Geometry.Position d))
    (q : Geometry.Position d) :
    q ∈ rim s ↔ (∃ p ∈ s, Geometry.Adjacent p q) ∧ q ∉ s := by
  simp [rim]

/-- All `2 * d` oriented faces owned by one cell. -/
def cellFaces (p : Geometry.Position d) : Finset (Geometry.Face d) :=
  Finset.univ.image (Geometry.Face.based p)

@[simp]
theorem mem_cellFaces_iff (p : Geometry.Position d) (f : Geometry.Face d) :
    f ∈ cellFaces p ↔ f.cell = p := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨e, _, he⟩
    exact (congrArg Geometry.Face.cell he).symm
  · intro hcell
    refine Finset.mem_image.mpr ⟨f.direction, Finset.mem_univ _, ?_⟩
    exact Geometry.Face.ext hcell.symm rfl

/-- Faces based at a fixed cell are determined by their direction. -/
theorem based_injective (p : Geometry.Position d) :
    Function.Injective (Geometry.Face.based p) := by
  intro e f hface
  simpa using congrArg Geometry.Face.direction hface

/-- The full oriented face family of one cell has `2 * d` members.  In
dimension three that is six, not four. -/
theorem card_cellFaces (p : Geometry.Position d) :
    (cellFaces p).card = 2 * d := by
  rw [cellFaces, Finset.card_image_of_injective _ (based_injective p),
    Finset.card_univ, card_directions]

/-- A gadget footprint: the finite set of cells the gadget is designed to
fill.  A gadget that needs finer ownership roles should carry them as an
explicit finite table rather than an arbitrary oracle on the whole grid. -/
structure Footprint (d : ℕ) where
  /-- The finite designed body of the gadget. -/
  core : Finset (Geometry.Position d)

namespace Footprint

/-- The one-cell interaction collar: cells adjacent to the core but outside
it. -/
def collar (F : Footprint d) : Finset (Geometry.Position d) := rim F.core

/-- The region the gadget is allowed to occupy. -/
def owned (F : Footprint d) : Finset (Geometry.Position d) :=
  F.core ∪ F.collar

/-- The ring just outside the owned region.  A first departure from the owned
region lands here, which is why the region exists at all. -/
def escapeRing (F : Footprint d) : Finset (Geometry.Position d) :=
  rim F.owned

/-- Every position a finite enumerator has to visit. -/
def scanned (F : Footprint d) : Finset (Geometry.Position d) :=
  F.owned ∪ F.escapeRing

/-- The complete oriented face family of the owned region: all `2 * d` faces
of every owned cell.  This is the candidate set the outward faces are selected
from, so nothing downstream can start from a proper subset of the directions.
-/
def ownedFaces (F : Footprint d) : Finset (Geometry.Face d) :=
  F.owned.biUnion cellFaces

/-- Every oriented face leaving the owned region. -/
def outwardFaces (F : Footprint d) : Finset (Geometry.Face d) :=
  F.ownedFaces.filter fun f => f.neighbor ∉ F.owned

theorem mem_collar_iff (F : Footprint d) (q : Geometry.Position d) :
    q ∈ F.collar ↔
      (∃ p ∈ F.core, Geometry.Adjacent p q) ∧ q ∉ F.core :=
  mem_rim_iff F.core q

theorem mem_owned_iff (F : Footprint d) (q : Geometry.Position d) :
    q ∈ F.owned ↔ q ∈ F.core ∨ q ∈ F.collar := Finset.mem_union

theorem mem_escapeRing_iff (F : Footprint d) (q : Geometry.Position d) :
    q ∈ F.escapeRing ↔
      (∃ p ∈ F.owned, Geometry.Adjacent p q) ∧ q ∉ F.owned :=
  mem_rim_iff F.owned q

theorem mem_scanned_iff (F : Footprint d) (q : Geometry.Position d) :
    q ∈ F.scanned ↔ q ∈ F.owned ∨ q ∈ F.escapeRing := Finset.mem_union

theorem core_subset_owned (F : Footprint d) : F.core ⊆ F.owned :=
  Finset.subset_union_left

theorem collar_subset_owned (F : Footprint d) : F.collar ⊆ F.owned :=
  Finset.subset_union_right

theorem owned_subset_scanned (F : Footprint d) : F.owned ⊆ F.scanned :=
  Finset.subset_union_left

theorem escapeRing_subset_scanned (F : Footprint d) :
    F.escapeRing ⊆ F.scanned := Finset.subset_union_right

/-- The escape ring is genuinely outside the owned region: `escape` is a first
departure, never a relabelling of an owned cell. -/
theorem notMem_owned_of_mem_escapeRing (F : Footprint d)
    {q : Geometry.Position d} (hq : q ∈ F.escapeRing) : q ∉ F.owned :=
  ((F.mem_escapeRing_iff q).mp hq).2

theorem disjoint_owned_escapeRing (F : Footprint d) :
    Disjoint F.owned F.escapeRing := by
  refine Finset.disjoint_left.mpr ?_
  intro q hq hescape
  exact F.notMem_owned_of_mem_escapeRing hescape hq

/-- Any cell adjacent to the owned region is scanned. -/
theorem mem_scanned_of_adjacent_owned (F : Footprint d)
    {p q : Geometry.Position d} (hp : p ∈ F.owned)
    (hadj : Geometry.Adjacent p q) : q ∈ F.scanned := by
  by_cases hq : q ∈ F.owned
  · exact (F.mem_scanned_iff q).mpr (Or.inl hq)
  · exact (F.mem_scanned_iff q).mpr
      (Or.inr ((F.mem_escapeRing_iff q).mpr ⟨⟨p, hp, hadj⟩, hq⟩))

@[simp]
theorem mem_ownedFaces_iff (F : Footprint d) (f : Geometry.Face d) :
    f ∈ F.ownedFaces ↔ f.cell ∈ F.owned := by
  simp [ownedFaces]

/-- Each owned cell contributes every one of its `2 * d` directions. -/
theorem based_mem_ownedFaces (F : Footprint d) {p : Geometry.Position d}
    (hp : p ∈ F.owned) (e : Geometry.Direction d) :
    Geometry.Face.based p e ∈ F.ownedFaces := by
  simpa using hp

/-- The owned face family has exactly `2 * d` members per owned cell.  In
dimension three that is six faces per cell, not four. -/
theorem card_ownedFaces (F : Footprint d) :
    F.ownedFaces.card = F.owned.card * (2 * d) := by
  rw [ownedFaces, Finset.card_biUnion]
  · simp [card_cellFaces]
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr ?_
    intro f hx hy
    exact hxy (((mem_cellFaces_iff x f).mp hx).symm.trans
      ((mem_cellFaces_iff y f).mp hy))

theorem outwardFaces_subset_ownedFaces (F : Footprint d) :
    F.outwardFaces ⊆ F.ownedFaces := Finset.filter_subset _ _

theorem mem_outwardFaces_iff (F : Footprint d) (f : Geometry.Face d) :
    f ∈ F.outwardFaces ↔ f.cell ∈ F.owned ∧ f.neighbor ∉ F.owned := by
  simp [outwardFaces, Finset.mem_filter]

/-- Face classification is total.  For an owned cell and *any* one of its
`2 * d` directions (`card_cellFaces`, `card_ownedFaces`), the oriented face
either leaves the owned region and is enumerated, or its far side is still
owned.  No direction is skipped; in dimension three all six are covered. -/
theorem outwardFaces_total (F : Footprint d) {p : Geometry.Position d}
    (hp : p ∈ F.owned) (e : Geometry.Direction d) :
    Geometry.Face.based p e ∈ F.outwardFaces ∨
      (Geometry.Face.based p e).neighbor ∈ F.owned := by
  by_cases hneighbor : (Geometry.Face.based p e).neighbor ∈ F.owned
  · exact Or.inr hneighbor
  · exact Or.inl ((F.mem_outwardFaces_iff _).mpr ⟨hp, hneighbor⟩)

/-- The far side of an outward face lies in the escape ring, hence is
scanned. -/
theorem neighbor_mem_escapeRing (F : Footprint d) {f : Geometry.Face d}
    (hf : f ∈ F.outwardFaces) : f.neighbor ∈ F.escapeRing := by
  rcases (F.mem_outwardFaces_iff f).mp hf with ⟨hcell, hneighbor⟩
  refine (F.mem_escapeRing_iff f.neighbor).mpr ⟨⟨f.cell, hcell, ?_⟩, hneighbor⟩
  exact ⟨f.direction, rfl⟩

section Semantics

variable {Label : Type*} [DecidableEq Label]

/-- A raw configuration is confined when every occupied cell is owned. -/
def Confined (F : Footprint d) {α : Type*}
    (c : Configuration (Geometry.Position d) α) : Prop :=
  ∀ q ∈ c.support, q ∈ F.owned

/-- **Completeness of the finite scan.**  Under confinement of the current
state to the owned region, every position at which the *semantic* relation
`System.CanAttach` holds already lies in `scanned = owned ∪ escapeRing`.

The proof uses no enumerator.  `CanAttach` forces
`temperature ≤ attachmentStrength`, and `temperature_pos` makes that quantity
positive, so some direction carries positive contribution; that direction's
neighbour is occupied, hence owned, hence the candidate cell is adjacent to
the owned region. -/
theorem mem_scanned_of_canAttach (F : Footprint d) (S : System d Label)
    {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hconfined : ∀ q ∈ before.1.support, q ∈ F.owned)
    (hattach : S.CanAttach before p tile) :
    p ∈ F.scanned := by
  obtain ⟨-, -, hstrength⟩ := hattach
  have hpos : 0 < attachmentStrength S.glue.interactionLaw before.1 p tile :=
    lt_of_lt_of_le S.temperature_pos hstrength
  obtain ⟨e, he⟩ :=
    (attachmentStrength_pos_iff S.glue.interactionLaw before.1 p tile).mp hpos
  have hcontribution :
      0 < contribution S.glue.interactionLaw before.1 p tile e := he
  obtain ⟨neighbor, hneighbor⟩ :=
    exists_neighbor_of_contribution_pos hcontribution
  have hsupport : Geometry.Position.translate e.step p ∈ before.1.support := by
    simp [Configuration.support, hneighbor]
  exact F.mem_scanned_of_adjacent_owned (hconfined _ hsupport)
    (Geometry.Adjacent.of_step p e).symm

/-- The same statement phrased with `Confined`. -/
theorem mem_scanned_of_canAttach' (F : Footprint d) (S : System d Label)
    {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hconfined : F.Confined before.1)
    (hattach : S.CanAttach before p tile) :
    p ∈ F.scanned :=
  F.mem_scanned_of_canAttach S hconfined hattach

/-- Under confinement, a semantically attachable cell is either inside the
owned region or is a genuine first departure into the escape ring. -/
theorem owned_or_escapeRing_of_canAttach (F : Footprint d) (S : System d Label)
    {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hconfined : ∀ q ∈ before.1.support, q ∈ F.owned)
    (hattach : S.CanAttach before p tile) :
    p ∈ F.owned ∨ p ∈ F.escapeRing :=
  (F.mem_scanned_iff p).mp (F.mem_scanned_of_canAttach S hconfined hattach)

/-- Confinement is preserved by an attachment whose target cell is owned. -/
theorem confined_attachState (F : Footprint d) (S : System d Label)
    {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach before p tile)
    (hconfined : ∀ q ∈ before.1.support, q ∈ F.owned)
    (hp : p ∈ F.owned) :
    ∀ q ∈ (S.attachState before p tile hattach).1.support, q ∈ F.owned := by
  intro q hq
  rw [S.attachState_val, Configuration.support_place,
    Set.mem_insert_iff] at hq
  rcases hq with rfl | hq
  · exact hp
  · exact hconfined q hq

end Semantics

end Footprint
end Gadgets
end Tile
