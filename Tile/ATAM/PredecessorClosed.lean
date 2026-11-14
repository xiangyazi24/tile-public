/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PointwiseInvariant

@[expose] public section


/-!
# Predecessor-closed control protocols

Temperature-one protocol edges are physically symmetric: a node may try to
attach from its intended predecessor or backwards from an already present
child.  A predecessor-closed state rules out the latter.  If the supporting
neighbour is a child, that child's required predecessor cell is the proposed
attachment cell, which was vacant immediately before the step.

This file packages that argument once and lifts it through both finite and
omega productions.  It is deliberately role- and geometry-parametric; a
concrete protocol supplies only its finite positive-neighbour classifier.
-/

set_option autoImplicit false

namespace Tile.ATAM.System

open Tile.ATAM
open Tile.Geometry

variable {d : ℕ} {Label Role : Type*} [DecidableEq Label]

private theorem translate_step_opposite
    (direction : Direction d) (position : Position d) :
    Position.translate direction.opposite.step
        (Position.translate direction.step position) = position := by
  funext axis
  rw [Position.translate_apply, Position.translate_apply,
    Direction.step_opposite]
  simp

/-- Every occurrence of a protocol role has an occupied cell on its declared
predecessor face.  The occupant's value is intentionally left unspecified. -/
def PredecessorClosed
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ position role,
    assembly position = some (tileOf role) →
      assembly (Position.translate (predecessorDirection role).step position) ≠
        none

/-- Physical orientation contract for a protocol inventory.  A positive
neighbour is either on the node's predecessor face or is a protocol child
whose own predecessor face points back to the node. -/
def PositiveNeighbourOriented (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d) : Prop :=
  ∀ role neighbour direction,
    neighbour ∈ S.tileSet →
    0 < bondStrength S.glue.interactionLaw (tileOf role) neighbour direction →
      direction = predecessorDirection role ∨
        ∃ child,
          neighbour = tileOf child ∧
            direction.opposite = predecessorDirection child

/-- One attaching protocol node already has its predecessor occupied.  The
backwards-child case contradicts vacancy of the proposed node cell. -/
theorem predecessor_occupied_of_canAttach
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before : S.State} {position : Position d} {role : Role}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hattach : S.CanAttach before position (tileOf role)) :
    before.1
        (Position.translate (predecessorDirection role).step position) ≠ none := by
  rcases S.exists_supporting_neighbour hattach with
    ⟨direction, neighbour, hneighbour, hpositive⟩
  have hneighbourMem : neighbour ∈ S.tileSet :=
    before.2.1 _ neighbour hneighbour
  rcases horiented role neighbour direction hneighbourMem hpositive with
    hpredecessor | ⟨child, htile, hchildDirection⟩
  · rw [← hpredecessor]
    exact fun hnone => by rw [hneighbour] at hnone; cases hnone
  · have hchildValue : before.1
        (Position.translate direction.step position) = some (tileOf child) := by
      rw [hneighbour, htile]
    have hchildBack := hclosed _ child hchildValue
    have hback :
        Position.translate (predecessorDirection child).step
            (Position.translate direction.step position) = position := by
      rw [← hchildDirection]
      exact translate_step_opposite direction position
    rw [hback] at hchildBack
    exact absurd hattach.2.1 hchildBack

/-- One standard aTAM step preserves predecessor closure. -/
theorem PredecessorClosed.oneStep
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before after : S.State}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hone : S.OneStep before after) :
    PredecessorClosed tileOf predecessorDirection after.1 := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hone with
    ⟨eventPosition, eventTile, hattach, rfl⟩
  intro position role hvalue
  rw [S.attachState_val before eventPosition eventTile hattach] at hvalue ⊢
  by_cases hposition : position = eventPosition
  · subst position
    rw [Configuration.place_same] at hvalue
    have htile : eventTile = tileOf role := Option.some.inj hvalue
    subst eventTile
    have hbefore := predecessor_occupied_of_canAttach S tileOf
      predecessorDirection horiented hclosed hattach
    have hne :
        Position.translate (predecessorDirection role).step eventPosition ≠
          eventPosition := by
      intro heq
      rw [heq] at hbefore
      exact hbefore hattach.2.1
    rw [Configuration.place_of_ne _ _ hne]
    exact hbefore
  · rw [Configuration.place_of_ne _ _ hposition] at hvalue
    have hbefore := hclosed position role hvalue
    by_cases hpredecessor :
        Position.translate (predecessorDirection role).step position =
          eventPosition
    · rw [hpredecessor, Configuration.place_same]
      simp
    · rw [Configuration.place_of_ne _ _ hpredecessor]
      exact hbefore

/-- Predecessor closure survives a finite production. -/
theorem PredecessorClosed.finiteProduces
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before after : S.State}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hproduces : S.FiniteProduces before after) :
    PredecessorClosed tileOf predecessorDirection after.1 := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hclosed
  | tail _ hone ih =>
      exact PredecessorClosed.oneStep S tileOf predecessorDirection
        horiented ih hone

/-- A pointwise-union omega limit inherits predecessor closure from all finite
stages: both the node and its occupied predecessor have finite birth stages. -/
theorem PredecessorClosed.omegaLimit
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    {initial : S.State} (run : S.OmegaSequence initial)
    (hstages : ∀ stage,
      PredecessorClosed tileOf predecessorDirection (run.state stage).1) :
    PredecessorClosed tileOf predecessorDirection (run.limitRaw S) := by
  intro position role hvalue
  rcases (run.limitRaw_eq_some_iff S position (tileOf role)).mp hvalue with
    ⟨stage, hstage⟩
  have hpredecessor := hstages stage position role hstage
  cases hsource : (run.state stage).1
      (Position.translate (predecessorDirection role).step position) with
  | none => exact absurd hsource hpredecessor
  | some tile =>
      have hlimit := run.stage_le_limitRaw S stage _ tile hsource
      rw [hlimit]
      simp

/-- Seed predecessor closure plus the finite orientation classifier holds in
every finite- or omega-produced assembly. -/
theorem predecessorClosed_of_producible
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    (hseed : PredecessorClosed tileOf predecessorDirection S.seedState.1)
    {assembly : S.State}
    (hproducible : S.Produces S.seedState assembly) :
    PredecessorClosed tileOf predecessorDirection assembly.1 := by
  rcases hproducible with hfinite | homega
  · exact hseed.finiteProduces S tileOf predecessorDirection
      horiented hfinite
  · rcases homega with ⟨run, hresult⟩
    subst assembly
    apply PredecessorClosed.omegaLimit S tileOf predecessorDirection run
    intro stage
    exact hseed.finiteProduces S tileOf predecessorDirection horiented
      (omega_stage_finiteProduces S run stage)

end Tile.ATAM.System
