/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRunRelabeling
public import Tile.Checker.ReceiverExtension

@[expose] public section


/-!
# Exact transport through relabeling and additive inventory extension

`SystemRelabeling` already transports legal states, attachments, one-step
production, and explicit placement runs between systems whose used glues are
injectively renamed. `System.extendInventory` already lifts old states and old
runs after more physical tiles are admitted. `BoundaryExtensionSeal` is the
existing full-inventory condition that prevents those new tiles from creating
new temperature-one attachments at a named state.

This file only composes those APIs. It does not define another glue map, another
frontier notion, or another receiver checker. The final theorem is deliberately
state-local: an exact source frontier transports to the relabeled enlarged
system when the existing boundary seal is discharged for that state.
-/

set_option autoImplicit false

namespace Tile
namespace Checker

open Tile.ATAM

universe u v

variable {d : ℕ}
  {LabelA : Type u} {LabelB : Type v}
  [DecidableEq LabelA] [DecidableEq LabelB]
  {S : System d LabelA} {T : System d LabelB}

/-- Relabel one legal source state and then regard it as a state of an additive
extension of the relabeled system. The raw assembly is changed only by the
checked glue relabeling. -/
def relabelLiftState (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    (state : S.State) : (T.extendInventory added).State :=
  T.liftState added (rho.relabelState state)

@[simp]
theorem relabelLiftState_val (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    (state : S.State) :
    (relabelLiftState rho added state).1 = rho.relabelAssembly state.1 := rfl

@[simp]
theorem relabelLiftState_seedState (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB))) :
    relabelLiftState rho added S.seedState =
      (T.extendInventory added).seedState := by
  unfold relabelLiftState
  rw [rho.relabelState_seedState]
  apply Subtype.ext
  rfl

/-- Relabel one chronological placement and then lift it to the enlarged
inventory. Its lattice position is unchanged. -/
def relabelLiftPlacement (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    (placement : S.Placement) : (T.extendInventory added).Placement :=
  T.liftPlacement added (rho.relabelPlacement placement)

@[simp]
theorem relabelLiftPlacement_position (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    (placement : S.Placement) :
    (relabelLiftPlacement rho added placement).position = placement.position := rfl

@[simp]
theorem relabelLiftPlacement_tile (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    (placement : S.Placement) :
    (relabelLiftPlacement rho added placement).tile =
      rho.relabelTile placement.tile := rfl

/-- Exact attachment reflection for a genuine source-inventory candidate.
The forward direction is `SystemRelabeling.canAttach_relabelState`; the reverse
direction uses the existing inverse relabeling and the used-face round trip.
The source-inventory premise is the precise boundary at which that round trip
is valid. -/
theorem canAttach_relabelState_iff_of_mem
    (rho : SystemRelabeling S T) (before : S.State)
    (position : Geometry.Position d)
    {tile : TileType d (GluePort LabelA)} (htile : tile ∈ S.tileSet) :
    T.CanAttach (rho.relabelState before) position (rho.relabelTile tile) ↔
      S.CanAttach before position tile := by
  constructor
  · intro htarget
    have hback := rho.symm.canAttach_relabelState htarget
    have htileBack :
        rho.symm.relabelTile (rho.relabelTile tile) = tile := by
      change rho.invGlueMap.relabelTile (rho.relabelTile tile) = tile
      exact rho.invGlueMap_relabelTile_relabelTile
        (S.facesUsed_of_mem_tileSet htile)
    rw [rho.symm_relabelState_relabelState before, htileBack] at hback
    exact hback
  · exact rho.canAttach_relabelState

/-- Every old legal attachment survives the two-stage transport: first exact
relabeling, then additive inventory extension. -/
theorem canAttach_relabelLift
    (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)}
    (enabled : S.CanAttach before position tile) :
    (T.extendInventory added).CanAttach
      (relabelLiftState rho added before) position (rho.relabelTile tile) :=
  T.canAttach_lift added (rho.canAttach_relabelState enabled)

/-- For a candidate already in the source inventory, additive extension cannot
change attachment legality. New tiles may create additional candidates, but
they cannot alter the threshold calculation of this old candidate because the
state, glue physics, and temperature are unchanged. -/
theorem canAttach_relabelLift_iff_of_mem
    (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    (before : S.State) (position : Geometry.Position d)
    {tile : TileType d (GluePort LabelA)} (htile : tile ∈ S.tileSet) :
    (T.extendInventory added).CanAttach
        (relabelLiftState rho added before) position (rho.relabelTile tile) ↔
      S.CanAttach before position tile := by
  constructor
  · intro hextended
    have hbase :
        T.CanAttach (rho.relabelState before) position
          (rho.relabelTile tile) := by
      refine ⟨?_, hextended.2⟩
      rw [rho.tileSet_eq]
      exact Finset.mem_image_of_mem _ htile
    exact (canAttach_relabelState_iff_of_mem rho before position htile).mp hbase
  · exact canAttach_relabelLift rho added

/-- Relabel-and-lift commutes with the canonical legal state produced by one
source attachment. -/
theorem relabelLiftState_attachState
    (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)}
    (enabled : S.CanAttach before position tile) :
    relabelLiftState rho added (S.attachState before position tile enabled) =
      (T.extendInventory added).attachState
        (relabelLiftState rho added before) position (rho.relabelTile tile)
        (canAttach_relabelLift rho added enabled) := by
  apply Subtype.ext
  rw [(T.extendInventory added).attachState_val]
  simp only [relabelLiftState_val, S.attachState_val,
    rho.relabelAssembly_place]

/-- Source-facing `OneStep` transports through the same relabel-and-enlarge
map. This is about the real legal state relation, not raw support. -/
theorem oneStep_relabelLiftState
    (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    {before after : S.State} (hstep : S.OneStep before after) :
    (T.extendInventory added).OneStep
      (relabelLiftState rho added before)
      (relabelLiftState rho added after) := by
  rcases rho.oneStep_relabelState hstep with
    ⟨position, tile, htile, hvacant, hafter⟩
  refine ⟨position, tile, Finset.mem_union_left added htile, ?_, ?_⟩
  · simpa only [relabelLiftState_val,
      SystemRelabeling.relabelState_val] using hvacant
  · simpa only [relabelLiftState_val,
      SystemRelabeling.relabelState_val] using hafter

/-- Finite source production transports step by step through the same map. -/
theorem finiteProduces_relabelLiftState
    (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    {before after : S.State} (hproduce : S.FiniteProduces before after) :
    (T.extendInventory added).FiniteProduces
      (relabelLiftState rho added before)
      (relabelLiftState rho added after) := by
  change Relation.ReflTransGen S.OneStep before after at hproduce
  change Relation.ReflTransGen (T.extendInventory added).OneStep _ _
  induction hproduce with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact ih.tail (oneStep_relabelLiftState rho added hstep)

/-- A complete explicit placement run transports by the already proved
relabeling and inventory-lift theorems. The map on the placement list is the
literal composition of those two maps. -/
theorem placementRun_relabelLiftInventory
    (rho : SystemRelabeling S T)
    (added : Finset (TileType d (GluePort LabelB)))
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    (T.extendInventory added).PlacementRun
      (relabelLiftState rho added before)
      (placements.map (relabelLiftPlacement rho added))
      (relabelLiftState rho added finish) := by
  have relabeled := System.PlacementRun.relabel rho run
  have lifted := System.PlacementRun.liftInventory T added relabeled
  have hfun : relabelLiftPlacement rho added =
      fun placement => T.liftPlacement added (rho.relabelPlacement placement) :=
    rfl
  simpa only [relabelLiftState, hfun, List.map_map, Function.comp_def]
    using lifted

/-- Exact whole-inventory frontier transport under the repository's existing
no-cross-bond seal.

The source frontier is exact over every source inventory tile. Relabeling is
injective on every used glue and therefore reflects attachment for every image
candidate. `BoundaryExtensionSeal` then invokes the existing
`canAttach_extendInventory_iff` theorem, which rules out every genuinely added
candidate by scanning all occupied faces of the named state. -/
theorem exactFrontier_relabelLift
    (rho : SystemRelabeling S T)
    (hsourceTemperature : S.temperature = 1)
    (before : S.State)
    (carrier : Finset (Geometry.Position d))
    (added : Finset (TileType d (GluePort LabelB)))
    (hconfined : ∀ position ∈ before.1.support, position ∈ carrier)
    (hseal : BoundaryExtensionSeal T (rho.relabelState before) carrier added)
    (expectedPosition : Geometry.Position d)
    (expectedTile : TileType d (GluePort LabelA))
    (hexpected : expectedTile ∈ S.tileSet)
    (hfrontier : ∀ position : Geometry.Position d,
      ∀ tile : TileType d (GluePort LabelA),
        S.CanAttach before position tile ↔
          position = expectedPosition ∧ tile = expectedTile)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort LabelB)) :
    (T.extendInventory added).CanAttach
        (relabelLiftState rho added before) position tile ↔
      position = expectedPosition ∧ tile = rho.relabelTile expectedTile := by
  have htargetTemperature : T.temperature = 1 :=
    rho.temperature_eq.trans hsourceTemperature
  have htargetConfined :
      ∀ p ∈ (rho.relabelState before).1.support, p ∈ carrier := by
    intro p hp
    change p ∈ (rho.relabelAssembly before.1).support at hp
    rw [rho.relabelAssembly_support before.1] at hp
    exact hconfined p hp
  rw [relabelLiftState,
    canAttach_extendInventory_iff T htargetTemperature
      (rho.relabelState before) carrier added htargetConfined hseal
      position tile]
  constructor
  · intro htarget
    have himage : tile ∈ S.tileSet.image rho.relabelTile := by
      rw [← rho.tileSet_eq]
      exact htarget.1
    rcases Finset.mem_image.mp himage with
      ⟨sourceTile, hsourceTile, htile⟩
    subst tile
    have hsourceAttach : S.CanAttach before position sourceTile :=
      (canAttach_relabelState_iff_of_mem
        rho before position hsourceTile).mp htarget
    have hclass := (hfrontier position sourceTile).mp hsourceAttach
    exact ⟨hclass.1, congrArg rho.relabelTile hclass.2⟩
  · rintro ⟨rfl, rfl⟩
    have hsourceAttach : S.CanAttach before position expectedTile :=
      (hfrontier position expectedTile).mpr ⟨rfl, rfl⟩
    exact rho.canAttach_relabelState ⟨hexpected, hsourceAttach.2⟩

end Checker
end Tile

#check Tile.Checker.relabelLiftState
#check Tile.Checker.canAttach_relabelState_iff_of_mem
#check Tile.Checker.canAttach_relabelLift
#check Tile.Checker.canAttach_relabelLift_iff_of_mem
#check Tile.Checker.oneStep_relabelLiftState
#check Tile.Checker.finiteProduces_relabelLiftState
#check Tile.Checker.placementRun_relabelLiftInventory
#check Tile.Checker.exactFrontier_relabelLift

#print axioms Tile.Checker.canAttach_relabelState_iff_of_mem
#print axioms Tile.Checker.canAttach_relabelLift_iff_of_mem
#print axioms Tile.Checker.oneStep_relabelLiftState
#print axioms Tile.Checker.placementRun_relabelLiftInventory
#print axioms Tile.Checker.exactFrontier_relabelLift
