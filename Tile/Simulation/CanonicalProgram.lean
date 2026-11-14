/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.ProgramData

@[expose] public section


/-!
# Data-determined pointwise adequacy of a compiled program

This module ties the runtime layers together.  `ProgramAdequate` is the
Prop-valued statement that one concrete program — first-order numerals and
finite lists decoded through the fixed platform numbering — is semantically
correct for one canonical target code: its seed is valid, its decoder table is
valid, and the
*exact deterministic projections* (initialized simulator, packaged table
representation) satisfy the source's full Definition 2.4 simulation of the
exactly decoded target system.

`ProgramAdequate.toPointwise` then produces the repository's existing
`PointwiseSimulation` object, and the accompanying simp theorems read back
every component of that object definitionally: the scale is `program.scale`,
the simulator is `program.system …` with seed exactly `program.decodeSeed`,
the representation is `program.representation …` with decoder exactly
`program.decodeBlock`.  No existential simulator, scale, seed,
representation, or interpreter appears anywhere in the bridge — this is what
structurally rules out the `ProgramCode := Unit` loophole of the legacy
`CompiledUniversalAt` shell, whose unrestricted proof-valued `interpret`
field could re-derive all semantic data from the target by classical choice.

This module deliberately does *not* define the executable compiler structure,
its computability clauses, or relabeling coverage of a semantic target
class; those are the next construction layers on top of this bridge.  The
name `ProgramAdequate` is distinct from the repository's existing
`CanonicalPointwiseSimulation` (`FiniteSeedLift.lean`), which serves the
finite-seed lift and is neither reused nor shadowed here.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

/-- Semantic adequacy of one runtime program for one canonical target code,
relative to the fixed platform, its numbering, an advertised positive
temperature, and a coordinate slice.  The proposition bundles exactly:

* `seedValid` — the program seed decodes to a legal stable simulator seed;
* `decoderValid` — the decoder table is complete, in-range, and monotone;
* `simulates` — the exact deterministic projections (the initialized system
  `program.system …` and the packaged table representation
  `program.representation …`) fully simulate the exactly decoded target
  `code.system hcode` at scale `program.scale`.

All three fields are propositions about fixed functions of the data; the
later fields consume the earlier witnesses only to *state* the projections,
and packaging proof irrelevance makes the choice of witness immaterial. -/
structure ProgramAdequate {simulatorDim targetDim : ℕ}
    {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (program : ProgramData) : Prop where
  seedValid : program.SeedValid index temperature
  decoderValid : program.DecoderValid index code
  simulates :
    Simulates (program.representation index code decoderValid) slice
      (program.system index temperature htemperature seedValid)
      (code.system hcode)

namespace ProgramAdequate

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform}
  {temperature : ℕ} {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {code : CanonicalTargetCode targetDim} {hcode : code.Valid}
  {program : ProgramData}

/-- The data-determined pointwise semantic package: an adequate program
yields the repository's `PointwiseSimulation` for the packaged target, built
exclusively from the deterministic projections of the program data.  Every
component is read back definitionally by the simp theorems below; nothing is
chosen by an interpreter or an existential. -/
def toPointwise
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    PointwiseSimulation platform temperature slice (code.packed hcode) where
  scale := program.scale
  simulator := program.system index temperature htemperature adequate.seedValid
  programmed :=
    program.system_programsAt index temperature htemperature adequate.seedValid
  representation := program.representation index code adequate.decoderValid
  simulates := adequate.simulates

/-- The pointwise package is proof-irrelevant in the adequacy witness. -/
theorem toPointwise_proofIrrel
    (adequate adequate' : ProgramAdequate platform index temperature
      htemperature slice code hcode program) :
    adequate.toPointwise = adequate'.toPointwise := rfl

@[simp]
theorem toPointwise_scale
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.scale = program.scale := rfl

@[simp]
theorem toPointwise_simulator
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.simulator =
      program.system index temperature htemperature adequate.seedValid := rfl

/-- The packaged simulator's raw seed is exactly the decoded program seed. -/
@[simp]
theorem toPointwise_simulator_seed
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.simulator.seed = program.decodeSeed index := (rfl)

@[simp]
theorem toPointwise_representation
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.representation =
      program.representation index code adequate.decoderValid := rfl

/-- The packaged representation's local decoder is exactly the deterministic
table projection `decodeBlock`. -/
@[simp]
theorem toPointwise_representation_decode
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.representation.decode =
      program.decodeBlock index code := rfl

/-- The packaged target system is exactly the decoded canonical target. -/
@[simp]
theorem toPointwise_target_system :
    (code.packed hcode).system = code.system hcode := rfl

/-- Range containment travels along the bridge: the packaged representation
ranges in the decoded target inventory.  This is derivable from decoder
validity alone, which is why `ProgramAdequate` carries no separate `RangeIn`
field. -/
theorem toPointwise_representation_rangeIn
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.representation.RangeIn code.tileFinset :=
  program.representation_rangeIn index code adequate.decoderValid

end ProgramAdequate

end Simulation
end Tile
