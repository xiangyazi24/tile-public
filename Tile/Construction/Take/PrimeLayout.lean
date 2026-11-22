/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.Prime
public import Tile.Construction.Native.StringDecodeTables
public import Tile.Construction.Take.LastNative

@[expose] public section


/-! Additive native prime tables, code data and representation. The installed
platform, raw seed, geometry and positional candidate reader are preserved. -/
set_option autoImplicit false
namespace Tile.Construction.Take.PrimeLayout
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Model.CodeBuilderTables
open Tile.Construction.Model.Witness
open Tile.Construction.Native.CommitDecoder

/-- The native table with only TAKE narrowed, at the source index sideIdx d. -/
noncomputable def primeDecodeTables (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) :
    R5DecodeTables (L := String) code hcode :=
  { Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode hseed with
    IsTake := fun d k τ => Tile.Construction.Take.Prime.TakePrime
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
    take_not_pass := fun d k τ =>
      Tile.Construction.Take.Prime.takePrime_not_pass (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) k τ }

/-- Keep the actual native seed data and geometry, replacing only TAKE. -/
noncomputable def primeCodeData (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1)
    (scalePred : ℕ) (decoder : List (Option ℕ)) :
    R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  { Tile.Construction.Take.LastNative.ND code hcode hseed scalePred decoder with
    IsTake := (primeDecodeTables code hcode hseed).IsTake
    take_not_pass := (primeDecodeTables code hcode hseed).take_not_pass }

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The two objects share the actual native raw simulator seed. -/
theorem prime_seed_eq :
    (primeCodeData code hcode hseed scalePred decoder).simulator.seed =
      (Tile.Construction.Take.LastNative.ND code hcode hseed scalePred decoder).simulator.seed :=
          rfl

#check primeDecodeTables
#print axioms primeDecodeTables
#print axioms primeCodeData
#print axioms prime_seed_eq
end Tile.Construction.Take.PrimeLayout
