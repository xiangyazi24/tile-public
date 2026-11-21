/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SealedSeedProducible

/-!
# The fresh-tile bound is a consequence of saturation

The field `fresh_not_enabled` of a sealed extension looks like a dynamic
hypothesis, but for a saturated extension it is not: at a cell vacant in the
overlaid state, every neighbour is either vacant, or an extra tile whose face
toward that cell must be blank because the extension is saturated, or a tile of
the underlying state.  Only the last of the three can contribute, and it does so
through an ordinary bond census.

These lemmas are stated with saturation as a hypothesis rather than as a field,
so they can be used to *build* a sealed extension rather than only to reason
about one that already exists.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- At a vacant cell of the overlay, a saturated extension contributes exactly
what the underlying state contributes. -/
theorem contribution_overlay_of_saturated {G : GluePhysics Label}
    {extra seed A : RawAssembly d (GluePort Label)}
    (hsat : ∀ p u, extra p = some u → ∀ e : Geometry.Direction d, u e ≠ none →
      overlay extra seed (nbr p e) ≠ none)
    (hA : ∀ p, extra p ≠ none → A p = none)
    (hsub : ∀ q, overlay extra seed q ≠ none → overlay extra A q ≠ none)
    {p : Geometry.Position d} (hvac : overlay extra A p = none)
    (t : TileType d (GluePort Label)) (e : Geometry.Direction d) :
    contribution G.interactionLaw (overlay extra A) p t e =
      contribution G.interactionLaw A p t e := by
  unfold contribution
  cases hx : extra (Geometry.Position.translate e.step p) with
  | none => rw [overlay_of_none hx]
  | some u =>
    rw [overlay_of_some hx, hA _ (by rw [hx]; exact Option.some_ne_none _)]
    by_contra hpos
    have hpos' : 0 < bondStrength G.interactionLaw t u e := Nat.pos_of_ne_zero hpos
    change 0 < G.bond (t e) (u e.opposite) at hpos'
    obtain ⟨g, -, hu, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hpos'
    have hs := hsat _ u hx e.opposite (by rw [hu]; exact Option.some_ne_none _)
    have hback : nbr (Geometry.Position.translate e.step p) e.opposite = p :=
      nbr_nbr_opposite p e
    rw [hback] at hs
    exact hsub p hs hvac

theorem attachmentStrength_overlay_of_saturated {G : GluePhysics Label}
    {extra seed A : RawAssembly d (GluePort Label)}
    (hsat : ∀ p u, extra p = some u → ∀ e : Geometry.Direction d, u e ≠ none →
      overlay extra seed (nbr p e) ≠ none)
    (hA : ∀ p, extra p ≠ none → A p = none)
    (hsub : ∀ q, overlay extra seed q ≠ none → overlay extra A q ≠ none)
    {p : Geometry.Position d} (hvac : overlay extra A p = none)
    (t : TileType d (GluePort Label)) :
    attachmentStrength G.interactionLaw (overlay extra A) p t =
      attachmentStrength G.interactionLaw A p t := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl fun e _ =>
    contribution_overlay_of_saturated hsat hA hsub hvac t e

/-- A tile that bonds nothing standing next to a cell reaches no strength
there. -/
theorem attachmentStrength_eq_zero {G : GluePhysics Label}
    {A : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {u : TileType d (GluePort Label)}
    (h : ∀ (e : Geometry.Direction d) w, A (nbr p e) = some w →
      bondStrength G.interactionLaw u w e = 0) :
    attachmentStrength G.interactionLaw A p u = 0 := by
  unfold attachmentStrength
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold contribution
  cases hx : A (Geometry.Position.translate e.step p) with
  | none => rfl
  | some w => exact h e w hx

/-- **The fresh-tile bound from saturation.**  At a vacant cell of the overlaid
state a fresh tile reaches no strength at all, provided it bonds none of the
tiles the underlying state actually shows around that cell. -/
theorem fresh_strength_zero {G : GluePhysics Label}
    {extra seed A : RawAssembly d (GluePort Label)}
    (hsat : ∀ p u, extra p = some u → ∀ e : Geometry.Direction d, u e ≠ none →
      overlay extra seed (nbr p e) ≠ none)
    (hA : ∀ p, extra p ≠ none → A p = none)
    (hsub : ∀ q, overlay extra seed q ≠ none → overlay extra A q ≠ none)
    {p : Geometry.Position d} (hvac : overlay extra A p = none)
    (u : TileType d (GluePort Label))
    (hzero : ∀ (e : Geometry.Direction d) w, A (nbr p e) = some w →
      bondStrength G.interactionLaw u w e = 0) :
    attachmentStrength G.interactionLaw (overlay extra A) p u = 0 := by
  rw [attachmentStrength_overlay_of_saturated hsat hA hsub hvac u]
  exact attachmentStrength_eq_zero hzero

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms contribution_overlay_of_saturated
#print axioms attachmentStrength_overlay_of_saturated
#print axioms attachmentStrength_eq_zero
#print axioms fresh_strength_zero
end Tile.ATAM.System
