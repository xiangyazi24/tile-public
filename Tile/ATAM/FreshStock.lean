/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.CarriedBond

/-!
# A stock that wears nothing old

The two census lemmas are stated one face at a time, because that is how they
are proved.  A stock is censused a tile at a time, so this is the same thing
said of a whole tile: a tile that wears a fresh label wherever it wears anything
at all is a stranger to everything carried, in both directions and on every
face.

That is the cleanest kind of new stock to add to a stacked construction.  It
touches the layer below only where a socket patched a fresh label onto it, which
is the one place the two alphabets meet, and it can be told apart from the old
inventory by any face it actually wears.
-/
set_option autoImplicit false
namespace Tile
namespace ATAM
namespace System
open Tile.Geometry

section Fresh
variable {d : ℕ} {L M : Type} [DecidableEq L] [DecidableEq M]

/-- A tile that wears a fresh label wherever it wears anything. -/
def WearsFresh (v : TileType d (GluePort (L ⊕ M))) : Prop :=
  ∀ e, v e = none ∨ ∃ l : M, v e = some (Sum.inr l)

theorem wearsFresh_ne_inl {v : TileType d (GluePort (L ⊕ M))} (hv : WearsFresh v)
    (e : Direction d) (g : L) : v e ≠ some (Sum.inl g) := by
  rcases hv e with h | ⟨l, h⟩
  · rw [h]
    exact fun hx => absurd hx.symm (Option.some_ne_none _)
  · rw [h]
    simp

/-- **Such a tile bonds to nothing carried.** -/
theorem bond_wearsFresh_carried (G : GluePhysics L) (t : M → ℕ)
    {v : TileType d (GluePort (L ⊕ M))} (hv : WearsFresh v)
    (u : TileType d (GluePort L)) (e : Direction d) :
    bondStrength (sumPhysics G t).interactionLaw v (carryTile (M := M) u) e = 0 := by
  rcases hv e with h | ⟨l, h⟩
  · rw [bondStrength, law_strength, h]
    rfl
  · exact bond_fresh_carried G t v u e h

/-- **And nothing carried bonds to it.** -/
theorem bond_carried_wearsFresh (G : GluePhysics L) (t : M → ℕ)
    (a : TileType d (GluePort L)) {v : TileType d (GluePort (L ⊕ M))} (hv : WearsFresh v)
    (e : Direction d) :
    bondStrength (sumPhysics G t).interactionLaw (carryTile (M := M) a) v e = 0 := by
  rcases hv e.opposite with h | ⟨l, h⟩
  · rw [bondStrength, law_strength, carryTile_apply, h]
    cases hu : a e with
    | none => rfl
    | some g => rfl
  · exact bond_carried_fresh G t a v e h

/-- **So it contributes nothing wherever the neighbour is carried.** -/
theorem contribution_wearsFresh_carried (G : GluePhysics L) (t : M → ℕ)
    (X : RawAssembly d (GluePort (L ⊕ M))) (p : Position d)
    {v : TileType d (GluePort (L ⊕ M))} (hv : WearsFresh v) (e : Direction d)
    (hcarried : ∀ w, X (Position.translate e.step p) = some w →
      ∃ u : TileType d (GluePort L), w = carryTile (M := M) u) :
    contribution (sumPhysics G t).interactionLaw X p v e = 0 := by
  unfold contribution
  cases hx : X (Position.translate e.step p) with
  | none => rfl
  | some w =>
    obtain ⟨u, rfl⟩ := hcarried w hx
    exact bond_wearsFresh_carried G t hv u e

/-- **And it is not a carried tile**, as soon as it wears anything at all. -/
theorem wearsFresh_ne_carried {v : TileType d (GluePort (L ⊕ M))} (hv : WearsFresh v)
    {e : Direction d} {l : M} (hwear : v e = some (Sum.inr l))
    (u : TileType d (GluePort L)) : v ≠ carryTile (M := M) u :=
  ne_carried_of_inr v u e hwear

end Fresh

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms wearsFresh_ne_inl
#print axioms bond_wearsFresh_carried
#print axioms bond_carried_wearsFresh
#print axioms contribution_wearsFresh_carried
#print axioms wearsFresh_ne_carried
end Tile.ATAM.System
