/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PredecessorClosed

@[expose] public section


/-!
# Predecessor closure that remembers the occupant

`PredecessorClosed` leaves the occupant of the predecessor cell unspecified, and
says so.  That is exactly right for ruling out backwards growth: it does not
matter what is behind a node, only that something is.

It is not enough when a *different* tile can legitimately occupy the predecessor
cell.  A blocked probe is the case in hand: the cell the chain wants is occupied,
but by a door, not by the probe the chain needs.  So the invariant has to carry
which tile is there.

The orientation contract carries the same extra information: a positive neighbour
on the predecessor face is not merely there, it is one of the declared
predecessors.
-/

set_option autoImplicit false

namespace Tile.ATAM.System

open Tile.ATAM
open Tile.Geometry

variable {d : ℕ} {Label Role : Type*} [DecidableEq Label]

private theorem translate_opposite
    (direction : Direction d) (position : Position d) :
    Position.translate direction.opposite.step
        (Position.translate direction.step position) = position := by
  funext axis
  rw [Position.translate_apply, Position.translate_apply, Direction.step_opposite]
  simp

/-- Every occurrence of a protocol role has one of its declared predecessors on
its predecessor face. -/
def PredecessorHeld
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (Prev : Role → TileType d (GluePort Label) → Prop)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ position role, assembly position = some (tileOf role) →
    ∃ u, assembly (Position.translate (predecessorDirection role).step position) = some u ∧
      Prev role u

/-- Physical orientation contract that names the predecessor.  A positive
neighbour is either a declared predecessor on the node's predecessor face, or a
protocol child whose own predecessor face points back. -/
def PositiveNeighbourIdentified (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (Prev : Role → TileType d (GluePort Label) → Prop) : Prop :=
  ∀ role neighbour direction,
    neighbour ∈ S.tileSet →
    0 < bondStrength S.glue.interactionLaw (tileOf role) neighbour direction →
      (direction = predecessorDirection role ∧ Prev role neighbour) ∨
        ∃ child,
          neighbour = tileOf child ∧
            direction.opposite = predecessorDirection child

/-- One attaching node already has a declared predecessor behind it. -/
theorem predecessor_held_of_canAttach
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (Prev : Role → TileType d (GluePort Label) → Prop)
    (horiented : PositiveNeighbourIdentified S tileOf predecessorDirection Prev)
    {before : S.State} {position : Position d} {role : Role}
    (hheld : PredecessorHeld tileOf predecessorDirection Prev before.1)
    (hattach : S.CanAttach before position (tileOf role)) :
    ∃ u, before.1
        (Position.translate (predecessorDirection role).step position) = some u ∧ Prev role u := by
  rcases S.exists_supporting_neighbour hattach with
    ⟨direction, neighbour, hneighbour, hpositive⟩
  have hneighbourMem : neighbour ∈ S.tileSet := before.2.1 _ neighbour hneighbour
  rcases horiented role neighbour direction hneighbourMem hpositive with
    ⟨hpredecessor, hprev⟩ | ⟨child, htile, hchildDirection⟩
  · exact ⟨neighbour, by rw [← hpredecessor]; exact hneighbour, hprev⟩
  · exfalso
    have hchildValue : before.1
        (Position.translate direction.step position) = some (tileOf child) := by
      rw [hneighbour, htile]
    obtain ⟨u, hu, -⟩ := hheld _ child hchildValue
    rw [← hchildDirection, translate_opposite] at hu
    rw [hattach.2.1] at hu
    exact Option.some_ne_none u hu.symm

/-- One standard aTAM step preserves the held-predecessor invariant. -/
theorem PredecessorHeld.oneStep
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (Prev : Role → TileType d (GluePort Label) → Prop)
    (horiented : PositiveNeighbourIdentified S tileOf predecessorDirection Prev)
    {before after : S.State}
    (hheld : PredecessorHeld tileOf predecessorDirection Prev before.1)
    (hone : S.OneStep before after) :
    PredecessorHeld tileOf predecessorDirection Prev after.1 := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hone with
    ⟨eventPosition, eventTile, hattach, rfl⟩
  intro position role hvalue
  rw [S.attachState_val before eventPosition eventTile hattach] at hvalue ⊢
  by_cases hposition : position = eventPosition
  · subst position
    rw [Configuration.place_same] at hvalue
    have htile : eventTile = tileOf role := Option.some.inj hvalue
    subst eventTile
    obtain ⟨u, hu, hprev⟩ := predecessor_held_of_canAttach S tileOf predecessorDirection Prev
      horiented hheld hattach
    have hne :
        Position.translate (predecessorDirection role).step eventPosition ≠ eventPosition := by
      intro heq
      rw [heq, hattach.2.1] at hu
      exact Option.some_ne_none u hu.symm
    exact ⟨u, by rw [Configuration.place_of_ne _ _ hne]; exact hu, hprev⟩
  · rw [Configuration.place_of_ne _ _ hposition] at hvalue
    obtain ⟨u, hu, hprev⟩ := hheld position role hvalue
    by_cases hpredecessor :
        Position.translate (predecessorDirection role).step position = eventPosition
    · exfalso
      rw [hpredecessor, hattach.2.1] at hu
      exact Option.some_ne_none u hu.symm
    · exact ⟨u, by rw [Configuration.place_of_ne _ _ hpredecessor]; exact hu, hprev⟩

/-- The held-predecessor invariant survives a finite production. -/
theorem PredecessorHeld.finiteProduces
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (Prev : Role → TileType d (GluePort Label) → Prop)
    (horiented : PositiveNeighbourIdentified S tileOf predecessorDirection Prev)
    {before after : S.State}
    (hheld : PredecessorHeld tileOf predecessorDirection Prev before.1)
    (hproduces : S.FiniteProduces before after) :
    PredecessorHeld tileOf predecessorDirection Prev after.1 := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hheld
  | tail _ hone ih =>
      exact PredecessorHeld.oneStep S tileOf predecessorDirection Prev horiented ih hone

end Tile.ATAM.System

namespace Tile.ATAM.System
#print axioms PredecessorHeld
#print axioms PositiveNeighbourIdentified
#print axioms predecessor_held_of_canAttach
#print axioms PredecessorHeld.oneStep
#print axioms PredecessorHeld.finiteProduces
end Tile.ATAM.System
