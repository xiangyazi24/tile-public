/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.CarrierSum
import Tile.ATAM.AnchoredStock

/-!
# Where one layer can touch the one below it

A layer is added by growing the alphabet on the right and carrying everything
that was there across on the left.  A carried tile therefore wears left-hand
labels on every face it wears anything on at all, and a face of a new tile that
wears a right-hand label can bond to nothing carried.

So the only places the new layer touches the old assembly are the faces where a
new tile wears an old label -- and in a construction built this way those are
exactly the faces a socket patched.  Everywhere else the two are strangers, and
that is what makes the layers layers rather than one crowded alphabet.

This was being reproved by hand at every carrier step.  It is one lemma.
-/
set_option autoImplicit false
namespace Tile
namespace ATAM
namespace System
open Tile.Geometry

section Interface
variable {d : ℕ} {L M : Type} [DecidableEq L] [DecidableEq M]

/-- **A carried face never wears a right-hand label.** -/
theorem carryTile_ne_inr (u : TileType d (GluePort L)) (e : Direction d) (l : M) :
    carryTile (M := M) u e ≠ some (Sum.inr l) := by
  rw [carryTile_apply]
  cases hu : u e with
  | none => simp
  | some g => simp

/-- **A face wearing a right-hand label bonds to nothing carried.** -/
theorem bond_fresh_carried (G : GluePhysics L) (t : M → ℕ)
    (v : TileType d (GluePort (L ⊕ M))) (u : TileType d (GluePort L))
    (e : Direction d) {l : M} (hv : v e = some (Sum.inr l)) :
    bondStrength (sumPhysics G t).interactionLaw v (carryTile (M := M) u) e = 0 := by
  rw [bondStrength, law_strength, hv, carryTile_apply]
  cases hu : u e.opposite with
  | none => simp [GluePhysics.bond]
  | some g => simp [GluePhysics.bond]

/-- **So such a face contributes nothing wherever the neighbour is carried.** -/
theorem contribution_fresh_carried (G : GluePhysics L) (t : M → ℕ)
    (X : RawAssembly d (GluePort (L ⊕ M))) (p : Position d)
    (v : TileType d (GluePort (L ⊕ M))) (e : Direction d) {l : M}
    (hv : v e = some (Sum.inr l))
    (hcarried : ∀ w, X (Position.translate e.step p) = some w →
      ∃ u : TileType d (GluePort L), w = carryTile (M := M) u) :
    contribution (sumPhysics G t).interactionLaw X p v e = 0 := by
  unfold contribution
  cases hx : X (Position.translate e.step p) with
  | none => rfl
  | some w =>
    obtain ⟨u, rfl⟩ := hcarried w hx
    exact bond_fresh_carried G t v u e hv

/-- **A tile with a right-hand label on one face is not a carried tile.** -/
theorem ne_carried_of_inr (v : TileType d (GluePort (L ⊕ M))) (u : TileType d (GluePort L))
    (e : Direction d) {l : M} (hv : v e = some (Sum.inr l)) :
    v ≠ carryTile (M := M) u := by
  intro he
  rw [he] at hv
  exact carryTile_ne_inr u e l hv

end Interface

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms carryTile_ne_inr
#print axioms bond_fresh_carried
#print axioms contribution_fresh_carried
#print axioms ne_carried_of_inr
end Tile.ATAM.System
