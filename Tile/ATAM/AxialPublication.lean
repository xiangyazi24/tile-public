/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.AxialTileRotation
import Tile.ATAM.LocalAttachment

/-!
# What a one-face publication tile can and cannot do

`AxialTileRotation` gives the publication tile itself: `axialFace null s payload`
has exactly one non-null face, on the vertical axis, and every quarter turn
fixes it, so one such tile lies in all four rotated copies of an inventory at
once.  That is what lets four rotated gadget copies expose a single
side-independent tile for a reader that compares by equality.

A tile with one glued face is cheap and therefore dangerous: at temperature one
any exposed matching face is enough to attach it.  This file settles the three
things that danger comes in.

* **It cannot chain.**  Two publication tiles never bond, in any direction
  (`bondStrength_axialFace_axialFace`), because the only glued face of each is
  on the same side of the same axis, so it always meets the other's null face.
* **It is terminal.**  Nothing bonds to a publication tile except through its
  one face (`bondStrength_axialFace_right`), so growth stops there.
* **It attaches only next to a publisher.**  Its whole attachment strength comes
  from that one direction (`attachmentStrength_axialFace`), so a legal placement
  at temperature one forces the cell above it to hold a tile that offers the
  published glue (`exists_publisher_of_enabledAt`).  The remaining obligation is
  then an inventory-wide one: only the intended families offer that glue.
  `PublishesOnly` names it, and `publisher_mem_of_enabledAt` consumes it.

Nothing here is about the paper's construction; it is about what a one-face tile
does in the model.  The paper's own interface is the read-write gadget's
separate *output region* (arXiv:1304.1679v2, §4.1, p. 25), of which this is one
tile-level refinement.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Tile.Geometry

variable {PortState : Type*}

/-! ## 1. The publication tile is inert except on its own face -/

/-- Nothing bonds to a publication tile except through its one glued face. -/
theorem bondStrength_axialFace_right (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (s : AxisSign) (payload : PortState) (u : TileType 3 PortState)
    {e : Direction 3} (he : e.opposite ≠ ⟨2, s⟩) :
    bondStrength law u (axialFace null s payload) e = 0 := by
  rw [bondStrength, axialFace_apply_of_ne null s payload he,
    law.symmetric (u e) null, hnull]

/-- A publication tile offers nothing in any direction but its own. -/
theorem bondStrength_axialFace_left (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (s : AxisSign) (payload : PortState) (u : TileType 3 PortState)
    {e : Direction 3} (he : e ≠ ⟨2, s⟩) :
    bondStrength law (axialFace null s payload) u e = 0 := by
  rw [bondStrength, axialFace_apply_of_ne null s payload he, hnull]

/-- **Publication tiles never chain.**  Whatever the direction, one of the two
faces that meet is null. -/
theorem bondStrength_axialFace_axialFace (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (s : AxisSign) (a b : PortState) (e : Direction 3) :
    bondStrength law (axialFace null s a) (axialFace null s b) e = 0 := by
  by_cases he : e = ⟨2, s⟩
  · subst he
    have hop : (⟨2, s⟩ : Direction 3).opposite ≠ ⟨2, s⟩ := by
      cases s <;> decide
    exact bondStrength_axialFace_right law null hnull s b _ hop
  · exact bondStrength_axialFace_left law null hnull s a _ he

/-! ## 2. Where a publication tile can land -/

/-- **All of its strength comes from one direction.** -/
theorem attachmentStrength_axialFace (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (s : AxisSign) (payload : PortState) (c : RawAssembly 3 PortState)
    (p : Position 3) :
    attachmentStrength law c p (axialFace null s payload)
      = contribution law c p (axialFace null s payload) ⟨2, s⟩ := by
  refine Finset.sum_eq_single_of_mem (⟨2, s⟩ : Direction 3)
    (Finset.mem_univ _) ?_
  intro e _ hne
  unfold contribution
  cases hc : c (Position.translate e.step p) with
  | none => rfl
  | some t => exact bondStrength_axialFace_left law null hnull s payload t hne

/-- **A legal publication placement has a neighbour offering the glue.**  At
temperature one a placement needs strength at least one, and all of it is in the
publication direction, so that neighbour exists and its facing glue bonds. -/
theorem exists_publisher_of_enabledAt (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (s : AxisSign) (payload : PortState) (c : RawAssembly 3 PortState)
    (p : Position 3)
    (h : EnabledAt 1 law c p (axialFace null s payload)) :
    ∃ t : TileType 3 PortState,
      c (Position.translate (⟨2, s⟩ : Direction 3).step p) = some t ∧
        0 < law.strength payload (t (⟨2, s⟩ : Direction 3).opposite) := by
  have hstrength := h.2
  rw [attachmentStrength_axialFace law null hnull s payload c p] at hstrength
  cases hc : c (Position.translate (⟨2, s⟩ : Direction 3).step p) with
  | none =>
      simp only [contribution, hc] at hstrength
      omega
  | some t =>
      refine ⟨t, rfl, ?_⟩
      simp only [contribution, hc, bondStrength, axialFace_apply_self] at hstrength
      omega

/-! ## 3. The inventory-wide obligation -/

/-- **Only the intended families publish.**  Every stocked tile that offers the
published glue on the face a publication tile would meet is a publisher. -/
def PublishesOnly [DecidableEq PortState] (law : Model.InteractionLaw PortState)
    (s : AxisSign) (payload : PortState)
    (inventory publishers : Finset (TileType 3 PortState)) : Prop :=
  ∀ t ∈ inventory,
    0 < law.strength payload (t (⟨2, s⟩ : Direction 3).opposite) →
      t ∈ publishers

/-- **A publication tile lands only above a publisher.** -/
theorem publisher_mem_of_enabledAt [DecidableEq PortState]
    (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (s : AxisSign) (payload : PortState)
    (inventory publishers : Finset (TileType 3 PortState))
    (hexcl : PublishesOnly law s payload inventory publishers)
    (c : RawAssembly 3 PortState)
    (hused : ∀ (q : Position 3) (t : TileType 3 PortState),
      c q = some t → t ∈ inventory)
    (p : Position 3)
    (h : EnabledAt 1 law c p (axialFace null s payload)) :
    ∃ t : TileType 3 PortState,
      c (Position.translate (⟨2, s⟩ : Direction 3).step p) = some t ∧
        t ∈ publishers := by
  obtain ⟨t, hc, hpos⟩ :=
    exists_publisher_of_enabledAt law null hnull s payload c p h
  exact ⟨t, hc, hexcl t (hused _ t hc) hpos⟩

end ATAM
end Tile
