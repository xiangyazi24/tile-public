/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.CodeBuilderGeometry

@[expose] public section


/-!
# R5 decoder table interface

This record isolates the finite race/SELECT data required by `R5CodeData`.
It has no default instance: the final common-label platform, its race claim
tiles and SELECT take/pass classes must supply the fields. The geometric
code-data wrapper consumes the record without adding geometric hypotheses.
-/

set_option autoImplicit false

namespace Tile.Construction.Model.CodeBuilderTables

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Model.Witness

variable {L : Type} [DecidableEq L]

/-- The actual centre and SELECT classifier tables, when installed on one
common platform label alphabet. -/
structure R5DecodeTables (code : CanonicalTargetCode 2) (hcode : code.Valid) where
  seedOf : TileType 3 (GluePort L) → Option (TileType 2 (GluePort code.Label))
  sideOf : TileType 3 (GluePort L) → Option (Fin 4)
  IsTake : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop
  IsPass : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop
  take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ
  seed_names : ∀ τ t, seedOf τ = some t → t ∈ (code.system hcode).tileSet

/-- Assemble code data from supplied emitted seed data and actual decoder
tables; only the size-dependent geometry is filled by this wrapper. -/
def R5DecodeTables.toCodeData {platform : TilePlatform 3 L}
    (index : PlatformTileIndex platform)
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    (D : R5DecodeTables (L := L) code hcode)
    (program : ProgramData) (seedValid : program.SeedValid index 1) :
    R5CodeData platform index code hcode :=
  Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry platform index code hcode program
      seedValid
    D.seedOf D.sideOf D.IsTake D.IsPass D.take_not_pass D.seed_names

#print axioms R5DecodeTables.toCodeData

end Tile.Construction.Model.CodeBuilderTables
