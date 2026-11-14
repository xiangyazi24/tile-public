/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.CarrierInterface

/-!
# What a carried tile can bond to

The companion fact to `bond_fresh_carried`.  That one says a fresh label meets
nothing carried; this one says the same thing from the other side and with the
partner named: whatever a carried tile bonds to, it bonds to on an old label,
and the neighbour is showing that same old label carried across.

Together they are the whole of how a stacked construction is censused.  A
carried tile's neighbours are constrained exactly as they were one layer down,
and a tile of the new stock is a stranger to everything except the faces a
socket patched.
-/
set_option autoImplicit false
namespace Tile
namespace ATAM
namespace System
open Tile.Geometry

section CarriedBond
variable {d : ℕ} {L M : Type} [DecidableEq L] [DecidableEq M]

/-- **A carried tile bonds only on an old label, and the partner shows it.** -/
theorem carried_bond_pos (G : GluePhysics L) (t : M → ℕ)
    (a : TileType d (GluePort L)) (v : TileType d (GluePort (L ⊕ M))) (e : Direction d)
    (h : 0 < bondStrength (sumPhysics G t).interactionLaw (carryTile (M := M) a) v e) :
    ∃ g : L, a e = some g ∧ v e.opposite = some (Sum.inl g) ∧ 0 < G.strength g := by
  rw [bondStrength, law_strength, carryTile_apply] at h
  cases ha : a e with
  | none =>
    rw [ha] at h
    simp [GluePhysics.bond] at h
  | some g =>
    rw [ha] at h
    cases hv : v e.opposite with
    | none =>
      rw [hv] at h
      simp [GluePhysics.bond] at h
    | some y =>
      rw [hv] at h
      by_cases hxy : (Sum.inl g : L ⊕ M) = y
      · refine ⟨g, rfl, by rw [← hxy], ?_⟩
        rw [← hxy] at h
        simpa [GluePhysics.bond, sumPhysics] using h
      · simp [GluePhysics.bond, hxy] at h

/-- **A carried tile meets nothing wearing a fresh label.** -/
theorem bond_carried_fresh (G : GluePhysics L) (t : M → ℕ)
    (a : TileType d (GluePort L)) (v : TileType d (GluePort (L ⊕ M))) (e : Direction d)
    {l : M} (hv : v e.opposite = some (Sum.inr l)) :
    bondStrength (sumPhysics G t).interactionLaw (carryTile (M := M) a) v e = 0 := by
  by_contra hne
  obtain ⟨g, -, hvg, -⟩ := carried_bond_pos G t a v e (Nat.pos_of_ne_zero hne)
  rw [hv] at hvg
  simp at hvg

/-- **And a carried tile's positive neighbour that is itself carried shows the
same old label**, so the old census applies to it unchanged. -/
theorem carried_bond_carried (G : GluePhysics L) (t : M → ℕ)
    (a b : TileType d (GluePort L)) (e : Direction d)
    (h : 0 < bondStrength (sumPhysics G t).interactionLaw
      (carryTile (M := M) a) (carryTile (M := M) b) e) :
    0 < bondStrength G.interactionLaw a b e := by
  rwa [carryTile_bond] at h

end CarriedBond

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms carried_bond_pos
#print axioms bond_carried_fresh
#print axioms carried_bond_carried
end Tile.ATAM.System
