/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Frontier

@[expose] public section


/-!
# Replay after physical-inventory surgery

Changing a system's physical inventory does not by itself preserve its
attachment frontier.  It does preserve one advertised chronological run when
the glue physics and temperature are unchanged, every tile used by that run
remains stocked, and the new system supplies a legal state with the same raw
starting configuration.

This module transports placement legality and the resulting raw configuration.
It does not automatically transport `ForcedPrefix` or frontier uniqueness:
added inventory may introduce a competing attachment.  Target forcedness can
nevertheless be rebuilt from exact target singleton frontiers, or transported
under the strictly narrower hypothesis that the target inventory is a subset
of the source inventory and retains every scheduled tile.  A run whose
scheduled tile has itself been changed facewise is never transported.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Regard the same position and extensional physical tile as a placement of
another system with the same dimension and glue-port label type. -/
def replayPlacement (T : System d Label) {S : System d Label}
    (placement : S.Placement) : T.Placement where
  position := placement.position
  tile := placement.tile

@[simp]
theorem replayPlacement_position (T : System d Label) {S : System d Label}
    (placement : S.Placement) :
    (replayPlacement T placement).position = placement.position := rfl

@[simp]
theorem replayPlacement_tile (T : System d Label) {S : System d Label}
    (placement : S.Placement) :
    (replayPlacement T placement).tile = placement.tile := rfl

/-- Transport one enabled physical attachment between states with the same raw
assembly when the interaction law and temperature agree and the target still
stocks that exact tile.

This is only the positive, advertised-event direction.  It says nothing about
other target-inventory tiles that may also attach. -/
theorem canAttach_of_same_raw {S T : System d Label}
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    {beforeS : S.State} {beforeT : T.State}
    (hraw : beforeT.1 = beforeS.1)
    {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hstock : tile ∈ T.tileSet)
    (hattach : S.CanAttach beforeS position tile) :
    T.CanAttach beforeT position tile := by
  refine ⟨hstock, ?_⟩
  simpa [hlaw, htemperature, hraw] using hattach.2

/-- Transport a target attachment back to the source when inventory surgery
only deletes physical tiles.  The subset premise is essential: without it an
added target tile need not occur in the source inventory, even when all local
attachment physics and the raw state agree. -/
theorem canAttach_to_source_of_subset {S T : System d Label}
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    {beforeS : S.State} {beforeT : T.State}
    (hraw : beforeT.1 = beforeS.1)
    (hsubset : T.tileSet ⊆ S.tileSet)
    {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hattach : T.CanAttach beforeT position tile) :
    S.CanAttach beforeS position tile := by
  refine ⟨hsubset hattach.1, ?_⟩
  simpa [hlaw, htemperature, hraw] using hattach.2

namespace PlacementRun

/-- Replay one concrete placement run after arbitrary inventory surgery.

The target system may add or remove tiles, but it must retain every physical
tile actually scheduled by this run.  Its interaction law and temperature
must agree with the source system, and its supplied starting state must have
the same raw configuration.  The replay uses the same positions and
extensional physical tiles and ends at exactly the same raw configuration.
-/
theorem replay_same_raw {S T : System d Label}
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    (start : T.State)
    (hstart : start.1 = before.1)
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    (hstock : ∀ placement ∈ placements, placement.tile ∈ T.tileSet) :
    ∃ finishT : T.State,
      T.PlacementRun start (placements.map (replayPlacement T)) finishT ∧
        finishT.1 = finish.1 := by
  induction run generalizing start with
  | nil =>
      exact ⟨start, PlacementRun.nil start, hstart⟩
  | @cons before finish placement rest enabled tail ih =>
      have hhead : placement.tile ∈ T.tileSet :=
        hstock placement (by simp)
      have hrest : ∀ later ∈ rest, later.tile ∈ T.tileSet := by
        intro later hlater
        exact hstock later (by simp [hlater])
      let enabledT :
          T.CanAttach start
            (replayPlacement T placement).position
            (replayPlacement T placement).tile := by
        simpa using canAttach_of_same_raw
          (S := S) (T := T) hlaw htemperature hstart hhead enabled
      have hnextRaw :
          (T.attachState start
              (replayPlacement T placement).position
              (replayPlacement T placement).tile enabledT).1 =
            (S.attachState before placement.position placement.tile enabled).1 := by
        simp [hstart]
      rcases ih
          (T.attachState start
            (replayPlacement T placement).position
            (replayPlacement T placement).tile enabledT)
          hnextRaw hrest with ⟨finishT, htail, hfinishRaw⟩
      refine ⟨finishT, ?_, hfinishRaw⟩
      simpa only [List.map_cons] using PlacementRun.cons enabledT htail

end PlacementRun
end System

namespace ForcedPrefix

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Replay the exact chronology recorded by a source-system forced prefix in a
new inventory, preserving its positions, physical tiles, and raw endpoint.

This theorem forgets the source prefix's uniqueness field.  It produces a
target-system `PlacementRun`, not a target-system `ForcedPrefix`: new inventory
tiles may create additional legal attachments even though every advertised
source placement remains legal.
-/
theorem replayPlacementRun {S T : System d Label} {N : ℕ}
    (P : ForcedPrefix S N)
    (start : T.State)
    (hstart : start.1 = (P.state 0).1)
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    (hstock : ∀ i : Fin N, P.tile i ∈ T.tileSet) :
    ∃ finishT : T.State,
      T.PlacementRun start
        (List.ofFn (fun i : Fin N =>
          ({ position := P.pos i, tile := P.tile i } : T.Placement)))
        finishT ∧
      finishT.1 = (P.state (Fin.last N)).1 := by
  have hstockList :
      ∀ placement ∈
          (List.ofFn (fun i : Fin N =>
            ({ position := P.pos i, tile := P.tile i } : S.Placement))),
        placement.tile ∈ T.tileSet := by
    intro placement hplacement
    rcases List.mem_ofFn.mp hplacement with ⟨i, rfl⟩
    exact hstock i
  rcases System.PlacementRun.replay_same_raw
      P.placementRun start hstart hlaw htemperature hstockList with
    ⟨finishT, hrun, hfinishRaw⟩
  refine ⟨finishT, ?_, hfinishRaw⟩
  rw [List.map_ofFn] at hrun
  change T.PlacementRun start
    (List.ofFn (fun i : Fin N =>
      ({ position := P.pos i, tile := P.tile i } : T.Placement)))
    finishT at hrun
  exact hrun

/-! ## Rebuilding target-system forcedness

Source uniqueness is not reused across inventory extension.  The first
constructor below consumes target-system frontier certificates.  The second
is the deletion-only boundary at which the source uniqueness proof is safe to
transport. -/

/-- Rebuild a source trace as a target-system forced prefix from exact target
singleton frontiers at every placement source.

Only the source positions, physical tiles, and raw successor equation are
reused.  The `unique` field comes entirely from `EnabledFrontier.exact` in the
target system, so this constructor remains valid when the target inventory has
fresh tiles, provided those tiles have been included in the frontier proof. -/
def rebuild_of_frontiers
    {S T : System d Label} {N : ℕ}
    [DecidableEq (Geometry.Position d)]
    [DecidableEq (TileType d (GluePort Label))]
    (P : ForcedPrefix S N)
    (stateT : Fin (N + 1) → T.State)
    (hraw : ∀ i, (stateT i).1 = (P.state i).1)
    (frontier : ∀ i : Fin N, EnabledFrontier T (stateT i.castSucc))
    (hsingleton : ∀ i : Fin N,
      (frontier i).moves = {(P.pos i, P.tile i)}) :
    ForcedPrefix T N := by
  refine
    { state := stateT
      pos := P.pos
      tile := P.tile
      legal := fun i =>
        ((frontier i).canAttach_iff_of_singleton
          (hsingleton i) (P.pos i) (P.tile i)).mpr ⟨rfl, rfl⟩
      next := ?_
      unique := fun i p t =>
        (frontier i).canAttach_iff_of_singleton (hsingleton i) p t }
  intro i
  apply Subtype.ext
  rw [T.attachState_val, hraw i.castSucc, hraw i.succ]
  exact (P.state_succ_raw i).symm

/-- Rebuild target forcedness by transporting the source uniqueness proof
through deletion-only inventory surgery.

The target inventory must be a subset of the source inventory, while every
scheduled source tile must remain stocked.  This theorem intentionally does
not apply to an inventory extension with fresh tiles. -/
def rebuild_of_subset
    {S T : System d Label} {N : ℕ}
    (P : ForcedPrefix S N)
    (stateT : Fin (N + 1) → T.State)
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    (hraw : ∀ i, (stateT i).1 = (P.state i).1)
    (hsubset : T.tileSet ⊆ S.tileSet)
    (hkeep : ∀ i : Fin N, P.tile i ∈ T.tileSet) :
    ForcedPrefix T N := by
  let legalT : ∀ i : Fin N,
      T.CanAttach (stateT i.castSucc) (P.pos i) (P.tile i) :=
    fun i => System.canAttach_of_same_raw
      (S := S) (T := T) hlaw htemperature
      (hraw i.castSucc) (hkeep i) (P.legal i)
  refine
    { state := stateT
      pos := P.pos
      tile := P.tile
      legal := legalT
      next := ?_
      unique := ?_ }
  · intro i
    apply Subtype.ext
    rw [T.attachState_val, hraw i.castSucc, hraw i.succ]
    exact (P.state_succ_raw i).symm
  · intro i p t
    constructor
    · intro hattach
      exact (P.unique i p t).mp
        (System.canAttach_to_source_of_subset
          (S := S) (T := T) hlaw htemperature
          (hraw i.castSucc) hsubset hattach)
    · rintro ⟨rfl, rfl⟩
      exact legalT i

end ForcedPrefix
end ATAM
end Tile

#check Tile.ATAM.System.replayPlacement
#check Tile.ATAM.System.canAttach_of_same_raw
#check Tile.ATAM.System.canAttach_to_source_of_subset
#check Tile.ATAM.System.PlacementRun.replay_same_raw
#check Tile.ATAM.ForcedPrefix.replayPlacementRun
#check Tile.ATAM.ForcedPrefix.rebuild_of_frontiers
#check Tile.ATAM.ForcedPrefix.rebuild_of_subset

#print axioms Tile.ATAM.System.canAttach_of_same_raw
#print axioms Tile.ATAM.System.canAttach_to_source_of_subset
#print axioms Tile.ATAM.System.PlacementRun.replay_same_raw
#print axioms Tile.ATAM.ForcedPrefix.replayPlacementRun
#print axioms Tile.ATAM.ForcedPrefix.rebuild_of_frontiers
#print axioms Tile.ATAM.ForcedPrefix.rebuild_of_subset
