/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FreshStock

/-!
# Filling a blank face with a fresh label changes nothing below

A socket family says what a tile ought to have been: the same tile with one more
face, on a side where it wore nothing, carrying a label of the new alphabet.  In
one system there is no patching -- the enhanced tile is what gets stocked -- so
the question is whether enhancing the whole stock disturbs anything.

It does not, and for a reason that is one line once the census lemmas are in
hand.  Enhancements all sit on one direction.  A bond looks at one face and the
opposite face of the neighbour, and those two are never both the enhanced one.
So one of them is carried, a carried face wears an old label, and an old label
and a fresh one do not meet.  The bond is therefore whatever it was before: zero
where the face was blank, and unchanged where it was not.

Every attachment is a sum of bonds, so every attachment is unchanged too.  The
stock may be enhanced and the old growth is exactly the old growth.
-/
set_option autoImplicit false
namespace Tile
namespace ATAM
namespace System
open Tile.Geometry

section Enhance
variable {d : ℕ} {L M : Type} [DecidableEq L] [DecidableEq M]

/-- An enhancement adds fresh labels on one direction only, and only where the
tile wore nothing. -/
def FillsBlanksAt (dir : Direction d)
    (enh : TileType d (GluePort L) → TileType d (GluePort (L ⊕ M))) : Prop :=
  (∀ u e, e ≠ dir → enh u e = carryTile (M := M) u e) ∧
    ∀ u, enh u dir = carryTile (M := M) u dir ∨
      (u dir = none ∧ ∃ l : M, enh u dir = some (Sum.inr l))

variable {dir : Direction d} {enh : TileType d (GluePort L) → TileType d (GluePort (L ⊕ M))}

/-- Off the enhanced direction the tile is simply carried. -/
theorem enh_off (h : FillsBlanksAt dir enh) (u : TileType d (GluePort L)) {e : Direction d}
    (he : e ≠ dir) : enh u e = carryTile (M := M) u e := h.1 u e he

/-- On the enhanced direction the face is either carried or fresh over a blank. -/
theorem enh_on (h : FillsBlanksAt dir enh) (u : TileType d (GluePort L)) :
    enh u dir = carryTile (M := M) u dir ∨
      (u dir = none ∧ ∃ l : M, enh u dir = some (Sum.inr l)) := h.2 u

theorem opposite_ne_self (e : Direction d) : e.opposite ≠ e := by
  intro hx
  have hs : e.sign.opposite = e.sign := congrArg Direction.sign hx
  cases hsg : e.sign <;> rw [hsg] at hs <;> exact absurd hs (by decide)

/-- **Enhancing changes no bond.** -/
theorem enhance_bond (G : GluePhysics L) (t : M → ℕ) (h : FillsBlanksAt dir enh)
    (a b : TileType d (GluePort L)) (e : Direction d) :
    bondStrength (sumPhysics G t).interactionLaw (enh a) (enh b) e =
      bondStrength G.interactionLaw a b e := by
  rw [bondStrength, law_strength, bondStrength, law_strength]
  by_cases he : e = dir
  · subst he
    have hopp : e.opposite ≠ e := opposite_ne_self e
    rcases enh_on h a with ha | ⟨hblank, l, hl⟩
    · rw [ha, enh_off h b hopp, carryTile_apply, carryTile_apply, sumPhysics_bond_carry]
    · rw [hl, enh_off h b hopp, carryTile_apply, hblank]
      cases hb : b e.opposite with
      | none => simp [GluePhysics.bond]
      | some g => simp [GluePhysics.bond]
  · rw [enh_off h a he]
    by_cases ho : e.opposite = dir
    · rw [ho]
      rcases enh_on h b with hb | ⟨hblank, l, hl⟩
      · rw [hb, carryTile_apply, carryTile_apply, sumPhysics_bond_carry]
      · rw [hl, carryTile_apply, hblank]
        cases ha : a e with
        | none => simp [GluePhysics.bond]
        | some g => simp [GluePhysics.bond]
    · rw [enh_off h b ho, carryTile_apply, carryTile_apply, sumPhysics_bond_carry]

/-- **So it changes no attachment either.** -/
theorem enhance_attachmentStrength (G : GluePhysics L) (t : M → ℕ)
    (h : FillsBlanksAt dir enh) (X : RawAssembly d (GluePort L)) (p : Position d)
    (a : TileType d (GluePort L)) :
    attachmentStrength (sumPhysics G t).interactionLaw
        (fun r => (X r).map enh) p (enh a) =
      attachmentStrength G.interactionLaw X p a := by
  unfold attachmentStrength
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold contribution
  dsimp only
  cases hx : X (Position.translate e.step p) with
  | none => rfl
  | some b => exact enhance_bond G t h a b e

end Enhance

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms enhance_bond
#print axioms enhance_attachmentStrength
end Tile.ATAM.System
