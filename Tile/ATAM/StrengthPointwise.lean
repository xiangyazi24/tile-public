/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.StrengthErase

/-!
# Zero strength, one neighbour at a time

At temperature one "the candidate is below threshold" and "the candidate's
strength is zero" are the same statement, and the second is a conjunction over
the six neighbours.  Carrying the pointwise form through a chain of projections
is much lighter than carrying the sum: each layer only has to say what its own
extra tiles do to one face.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Geometry

variable {d : ℕ} {PortState : Type*}

/-- **From the sum to one neighbour.** -/
theorem bondStrength_eq_zero_of_attachmentStrength {law : Model.InteractionLaw PortState}
    {A : RawAssembly d PortState} {p : Geometry.Position d} {t : TileType d PortState}
    (h : attachmentStrength law A p t = 0) (e : Geometry.Direction d)
    {w : TileType d PortState} (hw : A (Geometry.Position.translate e.step p) = some w) :
    bondStrength law t w e = 0 := by
  have he : contribution law A p t e = 0 :=
    (Finset.sum_eq_zero_iff.mp h) e (Finset.mem_univ e)
  unfold contribution at he
  rw [hw] at he
  exact he

/-- **From every neighbour to the sum.** -/
theorem attachmentStrength_eq_zero_of_bonds {law : Model.InteractionLaw PortState}
    {A : RawAssembly d PortState} {p : Geometry.Position d} {t : TileType d PortState}
    (h : ∀ (e : Geometry.Direction d) (w : TileType d PortState),
      A (Geometry.Position.translate e.step p) = some w → bondStrength law t w e = 0) :
    attachmentStrength law A p t = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold contribution
  cases hw : A (Geometry.Position.translate e.step p) with
  | none => rfl
  | some w => exact h e w hw

/-- At temperature one, below threshold is zero. -/
theorem attachmentStrength_eq_zero_of_lt_one {law : Model.InteractionLaw PortState}
    {A : RawAssembly d PortState} {p : Geometry.Position d} {t : TileType d PortState}
    (h : attachmentStrength law A p t < 1) : attachmentStrength law A p t = 0 := by
  omega

end ATAM
end Tile

namespace Tile.ATAM
#print axioms bondStrength_eq_zero_of_attachmentStrength
#print axioms attachmentStrength_eq_zero_of_bonds
#print axioms attachmentStrength_eq_zero_of_lt_one
end Tile.ATAM
