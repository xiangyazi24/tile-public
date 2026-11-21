/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.Witness

@[expose] public section


/-!
# Canonical geometry of code-indexed R5 data

The code size determines the R5 scale, race centre and SELECT site positions.
This constructor fixes those fields definitionally. The emitted seed program,
decoder tables and their semantic certificates remain explicit inputs until
their concrete producers are built.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Model.Witness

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
  scale := Tile.Construction.Model.Repr.blockScale code.tiles.length
  scale_eq := rfl
  program := program
  seedValid := seedValid
  center := Tile.Construction.Model.Repr.centerOff code.tiles.length
  seedOf := seedOf
  sideOf := sideOf
  entryCount := fun _ => Tile.Construction.Select.Sites.siteCount code.tiles.length
  entryCount_eq := fun _ => rfl
  station := Tile.Construction.Select.Sites.station code.tiles.length
  station_coe := by intros; rfl
  IsTake := IsTake
  IsPass := IsPass
  take_not_pass := take_not_pass
  station_ne_center := by
    intro d k hk
    exact Tile.Construction.Select.Sites.station_ne_center code.tiles.length d k hk
  seed_names := seed_names

#print axioms ofCanonicalGeometry

end Tile.Construction.Seed.CodeBuilderGeometry
