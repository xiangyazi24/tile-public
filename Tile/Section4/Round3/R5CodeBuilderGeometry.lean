/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5Witness

@[expose] public section


/-!
# Canonical geometry of code-indexed R5 data

The code size determines the R5 scale, race centre and SELECT site positions.
This constructor fixes those fields definitionally. The emitted seed program,
decoder tables and their semantic certificates remain explicit inputs until
their concrete producers are built.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CodeBuilderGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.R5Witness

variable {L : Type} [DecidableEq L]

/-- Fill every geometric field of `R5CodeData` from the actual code length. -/
def ofCanonicalGeometry
    (platform : TilePlatform 3 L) (index : PlatformTileIndex platform)
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (program : ProgramData) (seedValid : program.SeedValid index 1)
    (seedOf : TileType 3 (GluePort L) → Option (TileType 2 (GluePort code.Label)))
    (sideOf : TileType 3 (GluePort L) → Option (Fin 4))
    (IsTake IsPass : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop)
    (take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ)
    (seed_names : ∀ τ t, seedOf τ = some t → t ∈ (code.system hcode).tileSet) :
    R5CodeData platform index code hcode where
  n := code.tiles.length
  scale := ReprR5.blockScale code.tiles.length
  scale_eq := rfl
  program := program
  seedValid := seedValid
  center := ReprR5.centerOff code.tiles.length
  seedOf := seedOf
  sideOf := sideOf
  entryCount := fun _ => R5SelectSites.siteCount code.tiles.length
  entryCount_eq := fun _ => rfl
  station := R5SelectSites.station code.tiles.length
  station_coe := by intros; rfl
  IsTake := IsTake
  IsPass := IsPass
  take_not_pass := take_not_pass
  station_ne_center := by
    intro d k hk
    exact R5SelectSites.station_ne_center code.tiles.length d k hk
  seed_names := seed_names

/-- The centre and SELECT geometry are fixed by construction, without a
separate alignment hypothesis from a consumer of the code data. -/
theorem geometry_exact
    (platform : TilePlatform 3 L) (index : PlatformTileIndex platform)
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (program : ProgramData) (seedValid : program.SeedValid index 1)
    (seedOf : TileType 3 (GluePort L) → Option (TileType 2 (GluePort code.Label)))
    (sideOf : TileType 3 (GluePort L) → Option (Fin 4))
    (IsTake IsPass : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop)
    (take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ)
    (seed_names : ∀ τ t, seedOf τ = some t → t ∈ (code.system hcode).tileSet) :
    let D := ofCanonicalGeometry platform index code hcode program seedValid
      seedOf sideOf IsTake IsPass take_not_pass seed_names
    D.n = code.tiles.length ∧
    D.scale = ReprR5.blockScale code.tiles.length ∧
    D.center = ReprR5.centerOff code.tiles.length ∧
    D.entryCount = (fun _ => R5SelectSites.siteCount code.tiles.length) ∧
    D.station = R5SelectSites.station code.tiles.length := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms ofCanonicalGeometry
#print axioms geometry_exact

end Tile.Section4.Round3.R5CodeBuilderGeometry
