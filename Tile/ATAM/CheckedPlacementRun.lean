/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRun

@[expose] public section


/-!
# Reflected finite placement runs

An explicit placement list has two independent finite obligations: every tile
belongs to the system inventory, and every chronological raw placement passes
the local `EnabledAt` test.  Their conjunction is exactly the existence of a
genuine `PlacementRun` from the supplied system state.

The checker contains no state-valued transition function and no run witness.
Its soundness theorem reconstructs each `CanAttach` through the public system
semantics.
-/

set_option autoImplicit false

namespace Tile.ATAM.System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Finite physical inventory used by an explicit placement list. -/
def placementTileSet (S : System d Label)
    (placements : List S.Placement) :
    Finset (TileType d (GluePort Label)) :=
  (placements.map Placement.tile).toFinset

@[simp]
theorem placementTileSet_cons (S : System d Label)
    (placement : S.Placement) (rest : List S.Placement) :
    placementTileSet S (placement :: rest) =
      insert placement.tile (placementTileSet S rest) := by
  simp [placementTileSet]

/-- Executable local attachment test without inventory membership. -/
def rawEnabledAtB (S : System d Label)
    (before : RawAssembly d (GluePort Label))
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : Bool :=
  decide (before position = none) &&
    decide (S.temperature ≤
      attachmentStrength S.glue.interactionLaw before position tile)

@[simp]
theorem rawEnabledAtB_eq_true_iff (S : System d Label)
    (before : RawAssembly d (GluePort Label))
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    rawEnabledAtB S before position tile = true ↔
      EnabledAt S.temperature S.glue.interactionLaw before position tile := by
  simp [rawEnabledAtB, EnabledAt, Configuration.Vacant]

/-- Check only the raw local chronology.  Inventory membership is deliberately
kept in the separate `placementTileSet` subset test. -/
def rawChronologyB (S : System d Label) :
    RawAssembly d (GluePort Label) → List S.Placement → Bool
  | _, [] => true
  | before, placement :: rest =>
      rawEnabledAtB S before placement.position placement.tile &&
      rawChronologyB S
        (before.place placement.position placement.tile) rest

/-- Static stock and the reflected raw chronology reconstruct a genuine
finite placement run. -/
theorem rawChronologyB_sound
    (S : System d Label) {start : S.State}
    {placements : List S.Placement}
    (hstock : placementTileSet S placements ⊆ S.tileSet)
    (hchronology : rawChronologyB S start.1 placements = true) :
    ∃ finish : S.State, S.PlacementRun start placements finish := by
  induction placements generalizing start with
  | nil => exact ⟨start, PlacementRun.nil start⟩
  | cons placement rest ih =>
      have hparts :
          rawEnabledAtB S start.1 placement.position placement.tile = true ∧
            rawChronologyB S
              (start.1.place placement.position placement.tile) rest = true := by
        simpa only [rawChronologyB, Bool.and_eq_true] using hchronology
      have htile : placement.tile ∈ S.tileSet := by
        apply hstock
        rw [placementTileSet_cons]
        exact Finset.mem_insert_self _ _
      have hrestStock : placementTileSet S rest ⊆ S.tileSet := by
        intro tile htileRest
        apply hstock
        rw [placementTileSet_cons]
        exact Finset.mem_insert_of_mem htileRest
      have henabledAt :
          EnabledAt S.temperature S.glue.interactionLaw start.1
            placement.position placement.tile :=
        (rawEnabledAtB_eq_true_iff S start.1
          placement.position placement.tile).mp hparts.1
      have hattach :
          S.CanAttach start placement.position placement.tile :=
        ⟨htile, henabledAt⟩
      have htailChronology :
          rawChronologyB S
            (S.attachState start placement.position placement.tile hattach).1
            rest = true := by
        rw [S.attachState_val]
        exact hparts.2
      rcases ih hrestStock htailChronology with ⟨finish, htail⟩
      exact ⟨finish, PlacementRun.cons hattach htail⟩

/-- Every genuine run passes the raw chronological checker. -/
theorem rawChronologyB_complete
    (S : System d Label) {start finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) :
    rawChronologyB S start.1 placements = true := by
  induction run with
  | nil => rfl
  | @cons before finish placement rest enabled tail ih =>
      simp only [rawChronologyB, Bool.and_eq_true]
      refine ⟨(rawEnabledAtB_eq_true_iff S before.1
        placement.position placement.tile).mpr enabled.2, ?_⟩
      rw [← S.attachState_val before placement.position placement.tile enabled]
      exact ih

/-- Every genuine run's finite physical stock is contained in the system
inventory. -/
theorem placementTileSet_subset_tileSet
    (S : System d Label) {start finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) :
    placementTileSet S placements ⊆ S.tileSet := by
  intro tile htile
  simp only [placementTileSet, List.mem_toFinset, List.mem_map] at htile
  rcases htile with ⟨placement, hplacement, rfl⟩
  exact run.tile_mem S hplacement

/-- The two finite checks characterize existence of the exact genuine run. -/
theorem checkedPlacementRun_iff
    (S : System d Label) (start : S.State)
    (placements : List S.Placement) :
    placementTileSet S placements ⊆ S.tileSet ∧
        rawChronologyB S start.1 placements = true ↔
      ∃ finish : S.State, S.PlacementRun start placements finish := by
  constructor
  · rintro ⟨hstock, hchronology⟩
    exact rawChronologyB_sound S hstock hchronology
  · rintro ⟨finish, run⟩
    exact ⟨placementTileSet_subset_tileSet S run,
      rawChronologyB_complete S run⟩

end Tile.ATAM.System

/-! ## Probes -/

#check Tile.ATAM.System.placementTileSet
#check Tile.ATAM.System.rawEnabledAtB
#check Tile.ATAM.System.rawEnabledAtB_eq_true_iff
#check Tile.ATAM.System.rawChronologyB
#check Tile.ATAM.System.rawChronologyB_sound
#check Tile.ATAM.System.rawChronologyB_complete
#check Tile.ATAM.System.placementTileSet_subset_tileSet
#check Tile.ATAM.System.checkedPlacementRun_iff

#print axioms Tile.ATAM.System.rawChronologyB_sound
#print axioms Tile.ATAM.System.rawChronologyB_complete
#print axioms Tile.ATAM.System.checkedPlacementRun_iff
