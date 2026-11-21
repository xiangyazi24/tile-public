/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CompilerSeedCertificate
import Tile.Simulation.ProgramDecoderCertificate

/-!
# Combined reflected certificates for compiler outputs

`CompilerSeedCertificate` reflects the exact emitted seed.  The decoder
checker separately reflects `ProgramData.DecoderValid`.  This file combines
those two finite certificate families over the literal compiler map.

For each admissible target code, seed validity and decoder validity are then
derived.  The only remaining mathematical field of `ProgramAdequate` is the
full `Simulates` proposition for the exact representation and exact initialized
system.  Computability of the first-order compile map remains a separate input
only when constructing `ExecutableCompiler`.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

variable {simulatorDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}

/-- Reflected seed and decoder certificates for every literal output of one
compiler data map. -/
structure CompilerProgramCertificate
    {targetDim : ℕ}
    (index : PlatformTileIndex platform)
    (compile : CanonicalTargetCode targetDim → ProgramData)
    (admissible : CanonicalTargetCode targetDim → Prop)
    extends CompilerSeedCertificate index compile admissible where
  decoderCheckB_eq_true : ∀ code, admissible code →
    ProgramData.decoderCheckB (compile code) index code = true

namespace CompilerProgramCertificate

variable {targetDim : ℕ}
  {index : PlatformTileIndex platform}
  {compile : CanonicalTargetCode targetDim → ProgramData}
  {admissible : CanonicalTargetCode targetDim → Prop}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}

/-- Seed validity is inherited from the reflected seed family. -/
theorem seedValid
    (certificates : CompilerProgramCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (compile code).SeedValid index 1 :=
  certificates.toCompilerSeedCertificate.seedValid code hadmissible

/-- Decoder validity is constructed by the finite mixed-radix checker. -/
theorem decoderValid
    (certificates : CompilerProgramCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (compile code).DecoderValid index code :=
  ProgramData.decoderCheckB_sound (compile code) index code
    (certificates.decoderCheckB_eq_true code hadmissible)

/-- The exact initialized system of the exact emitted program. -/
def system
    (certificates : CompilerProgramCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    System simulatorDim SimulatorLabel :=
  certificates.toCompilerSeedCertificate.system code hadmissible

@[simp]
theorem system_seed
    (certificates : CompilerProgramCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.system code hadmissible).seed =
      (compile code).decodeSeed index := rfl

@[simp]
theorem system_temperature
    (certificates : CompilerProgramCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.system code hadmissible).temperature = 1 := rfl

/-- With both finite checks reflected, full target simulation is the only
remaining proof needed for `ProgramAdequate`. -/
theorem toProgramAdequate
    (certificates : CompilerProgramCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code)
    (hcode : code.Valid)
    (simulates :
      Simulates
        ((compile code).representation index code
          (certificates.decoderValid code hadmissible))
        slice
        (certificates.system code hadmissible)
        (code.system hcode)) :
    ProgramAdequate platform index 1 (Nat.zero_lt_succ 0)
      slice code hcode (compile code) :=
  certificates.toCompilerSeedCertificate.toProgramAdequate
    code hadmissible hcode
      (certificates.decoderValid code hadmissible) simulates

/-- Construct the existing executable compiler.  Finite seed and decoder
obligations come from this certificate; compile-map computability and exact
full simulation remain explicit. -/
def toExecutableCompiler
    (certificates : CompilerProgramCertificate index compile admissible)
    (compileComputable : Computable compile)
    (simulates : ∀ code (hadmissible : admissible code)
        (hcode : code.Valid),
      Simulates
        ((compile code).representation index code
          (certificates.decoderValid code hadmissible))
        slice
        (certificates.system code hadmissible)
        (code.system hcode)) :
    ExecutableCompiler platform index 1 (Nat.zero_lt_succ 0)
      slice admissible :=
  certificates.toCompilerSeedCertificate.toExecutableCompiler
    compileComputable certificates.decoderValid simulates

@[simp]
theorem toExecutableCompiler_compile
    (certificates : CompilerProgramCertificate index compile admissible)
    (compileComputable : Computable compile)
    (simulates : ∀ code (hadmissible : admissible code)
        (hcode : code.Valid),
      Simulates
        ((compile code).representation index code
          (certificates.decoderValid code hadmissible))
        slice
        (certificates.system code hadmissible)
        (code.system hcode)) :
    (certificates.toExecutableCompiler compileComputable simulates).compile =
      compile := rfl

end CompilerProgramCertificate
end Simulation
end Tile
