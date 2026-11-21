/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.TileType
import Tile.ATAM.Glue

/-!
# Decorating one face, and what it leaves alone

A construction that wants a growth path through tiles which already carry a
meaning has two options: new tiles, or a new face on the old ones.  The second
is what `Tile.ATAM.AxialFacePayload` does for the vertical axis, and it proves
the inequality a run transport needs -- decorating both sides of a bond does not
*decrease* it.

Censuses need the other direction, and they need it to be an equality: a
decoration must not *create* a bond anywhere except on the face it touches and
the face opposite to it.  Without that, every census already proved about the
undecorated inventory has to be redone rather than transported.

`addFaceAt` is the general one-face decoration -- any direction, and a payload
that may read the tile it decorates -- and `bondStrength_addFaceAt_of_ne` is
that equality.  The two exceptional directions are exactly `e₀`, where the
decorated tile's own face is read, and `e₀.opposite`, where the neighbour's is.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- **One decorated face.**  The payload may read the tile it decorates, which
is what lets a decoration depend on the tile's role. -/
def addFaceAt (e₀ : Geometry.Direction d)
    (payload : TileType d PortState → PortState)
    (tile : TileType d PortState) : TileType d PortState :=
  fun e => if e = e₀ then payload tile else tile e

@[simp] theorem addFaceAt_apply_self (e₀ : Geometry.Direction d)
    (payload : TileType d PortState → PortState) (tile : TileType d PortState) :
    addFaceAt e₀ payload tile e₀ = payload tile := by
  simp [addFaceAt]

theorem addFaceAt_apply_of_ne (e₀ : Geometry.Direction d)
    (payload : TileType d PortState → PortState) (tile : TileType d PortState)
    {e : Geometry.Direction d} (h : e ≠ e₀) :
    addFaceAt e₀ payload tile e = tile e := by
  simp [addFaceAt, h]

/-- **The decoration leaves every other bond exactly as it was.**  The two
directions it can touch are `e₀`, where the tile's own decorated face is read,
and `e₀.opposite`, where the neighbour's is. -/
theorem bondStrength_addFaceAt_of_ne (law : Model.InteractionLaw PortState)
    (e₀ : Geometry.Direction d)
    (payload : TileType d PortState → PortState)
    (tile neighbour : TileType d PortState) {e : Geometry.Direction d}
    (hself : e ≠ e₀) (hopp : e.opposite ≠ e₀) :
    bondStrength law (addFaceAt e₀ payload tile)
        (addFaceAt e₀ payload neighbour) e
      = bondStrength law tile neighbour e := by
  unfold bondStrength
  rw [addFaceAt_apply_of_ne e₀ payload tile hself,
    addFaceAt_apply_of_ne e₀ payload neighbour hopp]

/-- **A census transports.**  If no undecorated pair bonds in direction `e`,
no decorated pair does either, as long as `e` is not one of the two directions
the decoration touches. -/
theorem bondStrength_addFaceAt_eq_zero (law : Model.InteractionLaw PortState)
    (e₀ : Geometry.Direction d)
    (payload : TileType d PortState → PortState)
    (tile neighbour : TileType d PortState) {e : Geometry.Direction d}
    (hself : e ≠ e₀) (hopp : e.opposite ≠ e₀)
    (h : bondStrength law tile neighbour e = 0) :
    bondStrength law (addFaceAt e₀ payload tile)
      (addFaceAt e₀ payload neighbour) e = 0 := by
  rw [bondStrength_addFaceAt_of_ne law e₀ payload tile neighbour hself hopp]
  exact h

/-- **The decorated direction reads only the payload.** -/
theorem bondStrength_addFaceAt_self (law : Model.InteractionLaw PortState)
    (e₀ : Geometry.Direction d)
    (payload : TileType d PortState → PortState)
    (tile neighbour : TileType d PortState) (hopp : e₀.opposite ≠ e₀) :
    bondStrength law (addFaceAt e₀ payload tile)
        (addFaceAt e₀ payload neighbour) e₀
      = law.strength (payload tile) (neighbour e₀.opposite) := by
  unfold bondStrength
  rw [addFaceAt_apply_self, addFaceAt_apply_of_ne e₀ payload neighbour hopp]

/-- **And the opposite direction reads only the neighbour's payload.** -/
theorem bondStrength_addFaceAt_opposite (law : Model.InteractionLaw PortState)
    (e₀ : Geometry.Direction d)
    (payload : TileType d PortState → PortState)
    (tile neighbour : TileType d PortState) (hopp : e₀.opposite ≠ e₀) :
    bondStrength law (addFaceAt e₀ payload tile)
        (addFaceAt e₀ payload neighbour) e₀.opposite
      = law.strength (tile e₀.opposite) (payload neighbour) := by
  unfold bondStrength
  rw [addFaceAt_apply_of_ne e₀ payload tile hopp, Geometry.Direction.opposite_opposite,
    addFaceAt_apply_self]

end ATAM
end Tile
