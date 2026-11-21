/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.ProgramSeedCertificate
import Tile.Simulation.ExecutableCompiler

/-!
# Compiler-side reflected seed certificates

This file factors temperature-one seed validity out of executable compiler
correctness without changing the compiler's first-order output map.

`CertifiedProgramSeed` packages one exact `ProgramData`, one finite parent
certificate, and successful reflection for exactly those data.  It exposes the
resulting `ProgramData.SeedValid index 1`, the exact initialized system, its four
definitional data equations, and the existing `TilePlatform.ProgramsAt`
witness.

`CompilerSeedCertificate` lifts this pointwise package over the literal
compiler map.  Its seed-certificate family discharges only
`ProgramAdequate.seedValid`.  The constructor `toProgramAdequate` keeps the two
remaining fields explicit: decoder validity and the exact full `Simulates`
proposition.  Representation range is derived from decoder validity and is not
promoted to an extra premise.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

variable {simulatorDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}

/-! ## 1. One exact emitted program and its finite parent certificate -/

/-- One literal emitted program, its finite parent certificate, and successful
reflection for exactly that pair. -/
structure CertifiedProgramSeed
    (index : PlatformTileIndex platform) where
  program : ProgramData
  certificate : ProgramSeedCertificate simulatorDim
  checkB_eq_true : certificate.checkB program index = true

namespace CertifiedProgramSeed

variable {index : PlatformTileIndex platform}

/-- Successful reflection supplies exactly temperature-one seed validity. -/
theorem seedValid (certified : CertifiedProgramSeed index) :
    certified.program.SeedValid index 1 :=
  ProgramSeedCertificate.checkB_sound certified.certificate
    certified.program index certified.checkB_eq_true

/-- The exact initialized system of the packaged program. -/
def system (certified : CertifiedProgramSeed index) :
    System simulatorDim SimulatorLabel :=
  certified.program.system index 1 (Nat.zero_lt_succ 0)
    certified.seedValid

/-- No alternate system is selected by the package. -/
@[simp]
theorem system_eq_programSystem (certified : CertifiedProgramSeed index) :
    certified.system =
      certified.program.system index 1 (Nat.zero_lt_succ 0)
        certified.seedValid := rfl

@[simp]
theorem system_glue (certified : CertifiedProgramSeed index) :
    certified.system.glue = platform.glue := rfl

@[simp]
theorem system_tileSet (certified : CertifiedProgramSeed index) :
    certified.system.tileSet = platform.tileSet := rfl

@[simp]
theorem system_temperature (certified : CertifiedProgramSeed index) :
    certified.system.temperature = 1 := rfl

@[simp]
theorem system_seed (certified : CertifiedProgramSeed index) :
    certified.system.seed = certified.program.decodeSeed index := rfl

/-- The exact existing platform-programming witness for the exact initialized
system. -/
theorem system_programsAt (certified : CertifiedProgramSeed index) :
    platform.ProgramsAt 1 certified.system :=
  certified.program.system_programsAt index 1 (Nat.zero_lt_succ 0)
    certified.seedValid

end CertifiedProgramSeed

/-! ## 2. A certificate family over the literal compiler output map -/

/-- Reflected seed certificates for the exact values emitted by one fixed data
map.  `compile` is a parameter, not a replaceable field: the only emitted
proof-relevant data stored here are finite parent certificates. -/
structure CompilerSeedCertificate
    {targetDim : ℕ}
    (index : PlatformTileIndex platform)
    (compile : CanonicalTargetCode targetDim → ProgramData)
    (admissible : CanonicalTargetCode targetDim → Prop) where
  seedCertificate :
    CanonicalTargetCode targetDim → ProgramSeedCertificate simulatorDim
  checkB_eq_true : ∀ code, admissible code →
    (seedCertificate code).checkB (compile code) index = true

namespace CompilerSeedCertificate

variable {targetDim : ℕ}
  {index : PlatformTileIndex platform}
  {compile : CanonicalTargetCode targetDim → ProgramData}
  {admissible : CanonicalTargetCode targetDim → Prop}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}

/-- Pointwise packaging names the exact value `compile code`; it performs no
interpretation and chooses no alternate program. -/
def certifiedProgram
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    CertifiedProgramSeed index where
  program := compile code
  certificate := certificates.seedCertificate code
  checkB_eq_true := certificates.checkB_eq_true code hadmissible

@[simp]
theorem certifiedProgram_program
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.certifiedProgram code hadmissible).program =
      compile code := rfl

@[simp]
theorem certifiedProgram_certificate
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.certifiedProgram code hadmissible).certificate =
      certificates.seedCertificate code := rfl

/-- The successful reflected check, exposed at one exact compiler input. -/
theorem checkB_eq_true_at
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.seedCertificate code).checkB (compile code) index = true :=
  certificates.checkB_eq_true code hadmissible

/-- The only `ProgramAdequate` field discharged by the reflected family. -/
theorem seedValid
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (compile code).SeedValid index 1 :=
  (certificates.certifiedProgram code hadmissible).seedValid

/-- The exact initialized system of the exact emitted program. -/
def system
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    System simulatorDim SimulatorLabel :=
  (compile code).system index 1 (Nat.zero_lt_succ 0)
    (certificates.seedValid code hadmissible)

@[simp]
theorem system_eq_programSystem
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    certificates.system code hadmissible =
      (compile code).system index 1 (Nat.zero_lt_succ 0)
        (certificates.seedValid code hadmissible) := rfl

@[simp]
theorem system_glue
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.system code hadmissible).glue = platform.glue := rfl

@[simp]
theorem system_tileSet
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.system code hadmissible).tileSet = platform.tileSet := rfl

@[simp]
theorem system_temperature
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.system code hadmissible).temperature = 1 := rfl

@[simp]
theorem system_seed
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    (certificates.system code hadmissible).seed =
      (compile code).decodeSeed index := rfl

/-- The existing exact `ProgramsAt` witness, specialized to the emitted
program and reflected seed proof. -/
theorem system_programsAt
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code) :
    platform.ProgramsAt 1 (certificates.system code hadmissible) :=
  (compile code).system_programsAt index 1 (Nat.zero_lt_succ 0)
    (certificates.seedValid code hadmissible)

/-! ## 3. Exact remaining adequacy obligations -/

/-- Range containment is a consequence of decoder validity.  It is deliberately
not an additional premise of the adequacy constructor. -/
theorem representation_rangeIn
    (_certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (decoderValid : (compile code).DecoderValid index code) :
    ((compile code).representation index code decoderValid).RangeIn
      code.tileFinset :=
  (compile code).representation_rangeIn index code decoderValid

/-- Fill only `ProgramAdequate.seedValid` from reflection.  The two fields that
remain are stated as their concrete current propositions:

* `decoderValid`, about the exact table in `compile code`;
* `simulates`, about the exact deterministic representation and initialized
  system.

No decoder, range, dynamics, or target-correctness fact is hidden in a record
hypothesis for the final result. -/
theorem toProgramAdequate
    (certificates : CompilerSeedCertificate index compile admissible)
    (code : CanonicalTargetCode targetDim)
    (hadmissible : admissible code)
    (hcode : code.Valid)
    (decoderValid : (compile code).DecoderValid index code)
    (simulates :
      Simulates
        ((compile code).representation index code decoderValid)
        slice
        (certificates.system code hadmissible)
        (code.system hcode)) :
    ProgramAdequate platform index 1 (Nat.zero_lt_succ 0)
      slice code hcode (compile code) := by
  exact
    { seedValid := certificates.seedValid code hadmissible
      decoderValid := decoderValid
      simulates := simulates }

/-! ## 4. Constructor for the existing executable compiler interface -/

/-- Build the current `ExecutableCompiler` interface without changing its
first-order data map.  Seed validity comes from the reflected family; the
computability proof, decoder validity, and exact target simulation remain
separate explicit inputs. -/
def toExecutableCompiler
    (certificates : CompilerSeedCertificate index compile admissible)
    (compileComputable : Computable compile)
    (decoderValid : ∀ code, admissible code →
      (compile code).DecoderValid index code)
    (simulates : ∀ code (hadmissible : admissible code)
        (hcode : code.Valid),
      Simulates
        ((compile code).representation index code
          (decoderValid code hadmissible))
        slice
        (certificates.system code hadmissible)
        (code.system hcode)) :
    ExecutableCompiler platform index 1 (Nat.zero_lt_succ 0)
      slice admissible where
  compile := compile
  compile_computable := compileComputable
  correct code hadmissible hcode :=
    certificates.toProgramAdequate code hadmissible hcode
      (decoderValid code hadmissible)
      (simulates code hadmissible hcode)

/-- Regression against reintroducing a compiler-selected code or interpreter:
the executable compiler's data map is definitionally the original literal
`compile`. -/
@[simp]
theorem toExecutableCompiler_compile
    (certificates : CompilerSeedCertificate index compile admissible)
    (compileComputable : Computable compile)
    (decoderValid : ∀ code, admissible code →
      (compile code).DecoderValid index code)
    (simulates : ∀ code (hadmissible : admissible code)
        (hcode : code.Valid),
      Simulates
        ((compile code).representation index code
          (decoderValid code hadmissible))
        slice
        (certificates.system code hadmissible)
        (code.system hcode)) :
    (certificates.toExecutableCompiler compileComputable
      decoderValid simulates).compile = compile := rfl

end CompilerSeedCertificate

/-! ## 5. Focused signature and axiom audits -/

#check CertifiedProgramSeed.checkB_eq_true
#check CertifiedProgramSeed.seedValid
#check CertifiedProgramSeed.system
#check CertifiedProgramSeed.system_glue
#check CertifiedProgramSeed.system_tileSet
#check CertifiedProgramSeed.system_temperature
#check CertifiedProgramSeed.system_seed
#check CertifiedProgramSeed.system_programsAt

#check CompilerSeedCertificate.seedCertificate
#check CompilerSeedCertificate.checkB_eq_true_at
#check CompilerSeedCertificate.seedValid
#check CompilerSeedCertificate.system
#check CompilerSeedCertificate.system_programsAt
#check CompilerSeedCertificate.representation_rangeIn
#check CompilerSeedCertificate.toProgramAdequate
#check CompilerSeedCertificate.toExecutableCompiler
#check CompilerSeedCertificate.toExecutableCompiler_compile

#print axioms CertifiedProgramSeed.seedValid
#print axioms CertifiedProgramSeed.system_programsAt
#print axioms CompilerSeedCertificate.seedValid
#print axioms CompilerSeedCertificate.system_programsAt
#print axioms CompilerSeedCertificate.representation_rangeIn
#print axioms CompilerSeedCertificate.toProgramAdequate
#print axioms CompilerSeedCertificate.toExecutableCompiler
#print axioms CompilerSeedCertificate.toExecutableCompiler_compile

end Simulation
end Tile
