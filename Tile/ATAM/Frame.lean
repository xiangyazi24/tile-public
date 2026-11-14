/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System

@[expose] public section


/-!
# The frame lemma: attachment reads only radius one

At temperature one every exposed glue is an attachment site, so a local claim
about one gadget carries a global obligation about the whole assembly.  Paying
that obligation gadget by gadget does not scale, and the usual first move is to
reach for an invariant — a closed glue family, a no-exposure condition — and
carry it everywhere.

That is the right move for the *multi-step* question, and it is not needed for
the one-step question at all.  `EnabledAt` reads the assembly at exactly two
kinds of place: at the target, through `Configuration.Vacant`, and at the
target's face-neighbours, through `contribution`.  Nowhere else.  So two
assemblies that agree on a cell's closed neighbourhood enable exactly the same
tiles there, with no hypothesis about either of them.

That is this file.  It is small and it is unconditional, and stating it
separately is what keeps the conditional parts exact: everything that genuinely
needs an invariant is then visibly the part that is not here.

## What is deliberately not here

* **Preservation.**  That a step inside a zone keeps some other zone's
  no-exposure invariant is a different theorem, and it does need the invariant.
* **Commutation.**  That attachments in disjoint zones commute needs the zones'
  halos to be disjoint too, and a cell in two halos is exactly the case that
  breaks it.
* **Multi-step confinement.**  One agreement is enough for one step.  For a
  run of steps inside a zone the halo has to stay frozen, or the statement needs
  a rely condition naming which boundary cells another zone is allowed to touch.

Keeping these apart matters because the combined statement hides which
hypothesis is doing the work.  The one below has none.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-! ## 1. Radius one, at the level of the attachment arithmetic -/

/-- A direction's contribution reads the assembly at exactly one cell: the
neighbour that direction points to. -/
theorem contribution_congr (law : Model.InteractionLaw PortState)
    {A B : RawAssembly d PortState} (p : Geometry.Position d)
    (tile : TileType d PortState) (e : Geometry.Direction d)
    (h : A (Geometry.Position.translate e.step p) =
        B (Geometry.Position.translate e.step p)) :
    contribution law A p tile e = contribution law B p tile e := by
  simp only [contribution, h]

/-- So the total strength reads the assembly at exactly the face-neighbours. -/
theorem attachmentStrength_congr [Fintype (Geometry.Direction d)]
    (law : Model.InteractionLaw PortState) {A B : RawAssembly d PortState}
    (p : Geometry.Position d) (tile : TileType d PortState)
    (h : ∀ e : Geometry.Direction d,
      A (Geometry.Position.translate e.step p) =
        B (Geometry.Position.translate e.step p)) :
    attachmentStrength law A p tile = attachmentStrength law B p tile :=
  Finset.sum_congr rfl fun e _ => contribution_congr law p tile e (h e)

/-- **The frame lemma, pointwise.**  Two assemblies agreeing at a cell and at
its face-neighbours enable exactly the same tiles at that cell.

No hypothesis about either assembly: not stability, not a glue invariant, not
anything about the rest of the plane.  This is the whole of what makes
temperature-one attachment local, and everything that is *not* local has to be
argued somewhere else. -/
theorem enabledAt_congr [Fintype (Geometry.Direction d)] (temperature : ℕ)
    (law : Model.InteractionLaw PortState) {A B : RawAssembly d PortState}
    (p : Geometry.Position d) (tile : TileType d PortState)
    (hp : A p = B p)
    (hn : ∀ e : Geometry.Direction d,
      A (Geometry.Position.translate e.step p) =
        B (Geometry.Position.translate e.step p)) :
    EnabledAt temperature law A p tile ↔ EnabledAt temperature law B p tile := by
  simp only [EnabledAt, Configuration.Vacant, hp,
    attachmentStrength_congr law p tile hn]

/-! ## 2. Zones and halos -/

/-- Two cells are adjacent when one is a unit step from the other. -/
def Adj (p q : Geometry.Position d) : Prop :=
  ∃ e : Geometry.Direction d, q = Geometry.Position.translate e.step p

/-- **The halo of a zone**: the zone together with everything face-adjacent to
it.  One cell thick, which is exactly the radius `enabledAt_congr` reads. -/
def Halo (Z : Set (Geometry.Position d)) : Set (Geometry.Position d) :=
  {q | ∃ p ∈ Z, q = p ∨ Adj p q}

theorem subset_halo {Z : Set (Geometry.Position d)} : Z ⊆ Halo Z :=
  fun p hp => ⟨p, hp, Or.inl rfl⟩

theorem mem_halo_of_adj {Z : Set (Geometry.Position d)} {p q : Geometry.Position d}
    (hp : p ∈ Z) (h : Adj p q) : q ∈ Halo Z :=
  ⟨p, hp, Or.inr h⟩

/-- Two assemblies agree on a set of cells. -/
def AgreeOn (A B : RawAssembly d PortState) (Z : Set (Geometry.Position d)) : Prop :=
  ∀ p ∈ Z, A p = B p

theorem AgreeOn.symm {A B : RawAssembly d PortState} {Z : Set (Geometry.Position d)}
    (h : AgreeOn A B Z) : AgreeOn B A Z := fun p hp => (h p hp).symm

/-- **The frame lemma on a zone.**  Agreement on a zone's halo settles every
attachment question *inside* the zone.

The direction is worth stating twice, because getting it backwards is the
natural mistake: agreement *outside* the halo says nothing whatever about the
zone — two assemblies can agree everywhere outside and have completely
different attachments inside.  What buys locality is agreeing on the halo. -/
theorem enabledAt_congr_of_agreeOn_halo [Fintype (Geometry.Direction d)]
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    {A B : RawAssembly d PortState} {Z : Set (Geometry.Position d)}
    (hAB : AgreeOn A B (Halo Z)) {p : Geometry.Position d} (hp : p ∈ Z)
    (tile : TileType d PortState) :
    EnabledAt temperature law A p tile ↔ EnabledAt temperature law B p tile :=
  enabledAt_congr temperature law p tile (hAB p (subset_halo hp))
    fun e => hAB _ (mem_halo_of_adj hp ⟨e, rfl⟩)

/-! ## 3. The same statement for a system's attachments -/

variable {Label : Type*} [DecidableEq Label]

/-- The attachments available inside a zone. -/
def EnabledIn (S : System d Label) (A : RawAssembly d (GluePort Label))
    (Z : Set (Geometry.Position d)) :
    Set (Geometry.Position d × TileType d (GluePort Label)) :=
  {x | x.1 ∈ Z ∧ x.2 ∈ S.tileSet ∧
    EnabledAt S.temperature S.glue.interactionLaw A x.1 x.2}

/-- **The frame theorem.**  Assemblies agreeing on a zone's halo have the same
attachments in the zone — again with no hypothesis on either assembly.

This is what lets a gadget be reasoned about in isolation: whatever the rest of
the construction is doing, it changes nothing here until it changes a cell in
this zone's halo. -/
theorem enabledIn_congr [Fintype (Geometry.Direction d)] (S : System d Label)
    {A B : RawAssembly d (GluePort Label)} {Z : Set (Geometry.Position d)}
    (hAB : AgreeOn A B (Halo Z)) : EnabledIn S A Z = EnabledIn S B Z := by
  ext ⟨p, t⟩
  simp only [EnabledIn, Set.mem_setOf_eq, and_congr_right_iff]
  intro hp _
  exact enabledAt_congr_of_agreeOn_halo S.temperature S.glue.interactionLaw hAB hp t

/-- And the version stated through `CanAttach`, which is the form the protocol
proofs use. -/
theorem canAttach_congr_of_agreeOn_halo [Fintype (Geometry.Direction d)]
    (S : System d Label) {A B : S.State} {Z : Set (Geometry.Position d)}
    (hAB : AgreeOn A.1 B.1 (Halo Z)) {p : Geometry.Position d} (hp : p ∈ Z)
    (t : TileType d (GluePort Label)) :
    S.CanAttach A p t ↔ S.CanAttach B p t := by
  simp only [System.CanAttach, and_congr_right_iff]
  intro _
  exact enabledAt_congr_of_agreeOn_halo S.temperature S.glue.interactionLaw hAB hp t

end ATAM
end Tile
