/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality
import Mathlib.Computability.Partrec

/-!
# A finite-code shell for intrinsic universality

`PointwiseUniversalAt` deliberately forgets the source definition's
computability clause.  This module adds a weaker finite-code shell used by the
negative results: target and output types are `Primcodable`, and Mathlib's
`Computable` predicate certifies the map between their codes.

This shell is not sufficient to certify the paper's positive computability
claim.  Its unrestricted proof-valued `interpret` function receives the target
code again, so a constant `Unit` output can still be interpreted by classical
choice as a different semantic program for each target.  Likewise,
`CoversClass` uses literal equality of heterogeneous packed systems and cannot
serve as canonical coverage up to relabeling.  A positive reconstruction must
instead compile concrete first-order data for the scale, finite seed, and
block decoder, use deterministic semantic projections of exactly that data,
and transport canonical finite target syntax across a proved relabeling
equivalence.

The negative results use only the theorem that every instance of this weak
shell is pointwise universal.  Their negations therefore apply a fortiori to
every future data-determined executable compiler and do not depend on a particular
serialization of tile systems.
-/

namespace Tile
namespace Simulation

universe u

/-- A finite-code presentation of target systems with literal decoded
semantics.  Codes live in `Type` because the paper's compiler consumes finite
strings.  This low-level structure does not quotient arbitrary semantic target
systems by glue or tile relabeling. -/
structure TargetPresentation (targetDim : ℕ) where
  Code : Type
  codePrimcodable : Primcodable Code
  target : Code → PackedSystem.{0} targetDim
  admissible : Code → Prop

namespace TargetPresentation

instance {targetDim : ℕ} (presentation : TargetPresentation targetDim) :
    Primcodable presentation.Code :=
  presentation.codePrimcodable

/-- A presentation covers a semantic target class when every class member has
at least one admissible finite code.  Equality is equality of packed systems,
so no silent relabeling is hidden in this bridge.  A future quotient-by-
relabeling presentation must prove a separate simulation transport theorem. -/
def CoversClass {targetDim : ℕ}
    (presentation : TargetPresentation targetDim)
    (targetClass : PackedSystem.{0} targetDim → Prop) : Prop :=
  ∀ target, targetClass target →
    ∃ code : presentation.Code,
      presentation.admissible code ∧ presentation.target code = target

end TargetPresentation

/-- A weak finite-output compiler shell together with a proof-valued semantic
interpreter.

The structure is adequate for negative reductions to pointwise universality,
but not for the positive compiler theorem: its fields do not force
`ProgramCode` to encode the target-dependent scale, seed, or representation,
and `interpret` may recover all of that data noncomputably from `code`. -/
structure CompiledUniversalAt
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type u}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (presentation : TargetPresentation targetDim) where
  ProgramCode : Type
  programPrimcodable : Primcodable ProgramCode
  compile : presentation.Code → ProgramCode
  compile_computable :
    @Computable presentation.Code ProgramCode
      presentation.codePrimcodable programPrimcodable compile
  interpret : (code : presentation.Code) → ProgramCode →
    Option (PointwiseSimulation platform temperature slice
      (presentation.target code))
  correct : ∀ code, presentation.admissible code →
    ∃ program : PointwiseSimulation platform temperature slice
        (presentation.target code),
      interpret code (compile code) = some program

namespace CompiledUniversalAt

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type u}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {temperature : ℕ}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {presentation : TargetPresentation targetDim}

/-- The weak shell can be populated by a constant unit-valued compiler from
purely pointwise semantic existence.

This construction is the formal counterexample to reading
`CompiledUniversalAt` as an executable positive theorem.  The only computable
map below returns `()`.  All target-dependent scale, seed, representation, and
simulation data are selected afterward by the unrestricted `interpret` field.
No corresponding construction is possible for the future data-determined interface,
whose output type exposes those finite data and whose semantic projections are
fixed functions of the output. -/
noncomputable def ofPointwiseChoice
    (hexists : ∀ code, presentation.admissible code →
      Nonempty (PointwiseSimulation platform temperature slice
        (presentation.target code))) :
    CompiledUniversalAt platform temperature slice presentation := by
  classical
  exact
    { ProgramCode := Unit
      programPrimcodable := inferInstance
      compile := fun _ => ()
      compile_computable := Computable.const ()
      interpret := fun code _ =>
        if hadmissible : presentation.admissible code then
          some (Classical.choice (hexists code hadmissible))
        else
          none
      correct := by
        intro code hadmissible
        refine ⟨Classical.choice (hexists code hadmissible), ?_⟩
        simp [hadmissible] }

/-- Forget the executable code and interpreter at one admissible target code.
The output is the exact pointwise semantic object consumed by negative
simulation theorems. -/
theorem pointwiseAtCode
    (compiler : CompiledUniversalAt platform temperature slice presentation)
    (code : presentation.Code) (hadmissible : presentation.admissible code) :
    Nonempty (PointwiseSimulation platform temperature slice
      (presentation.target code)) := by
  rcases compiler.correct code hadmissible with ⟨program, _⟩
  exact ⟨program⟩

/-- The elementary compiler-to-semantics bridge promised by the negative
architecture.  It uses only shell correctness and literal class coverage; the
theorem does not assert that the emitted code computes the simulator data. -/
theorem pointwiseUniversalAt
    (compiler : CompiledUniversalAt platform temperature slice presentation)
    {targetClass : PackedSystem.{0} targetDim → Prop}
    (covers : presentation.CoversClass targetClass) :
    PointwiseUniversalAt.{0, u} platform temperature slice targetClass := by
  intro target htarget
  rcases covers target htarget with ⟨code, hadmissible, hdecode⟩
  subst target
  exact compiler.pointwiseAtCode code hadmissible

end CompiledUniversalAt

/-- The weak finite-code shell bundled with literal coverage of a semantic
target class.  Negative theorems quantify over this deliberately broad premise;
a positive compiler will require a stronger data-determined output and
coverage up to proved relabeling. -/
structure CompiledUniversalForClass
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type u}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (targetClass : PackedSystem.{0} targetDim → Prop) where
  presentation : TargetPresentation targetDim
  covers : presentation.CoversClass targetClass
  compiler : CompiledUniversalAt platform temperature slice presentation

namespace CompiledUniversalForClass

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type u}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {temperature : ℕ}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {targetClass : PackedSystem.{0} targetDim → Prop}

/-- Every weak compiled shell supplies the pointwise semantic family.  Hence a
negative result for this conclusion also excludes every stronger data-determined
compiler interface. -/
theorem pointwiseUniversalAt
    (universal : CompiledUniversalForClass platform temperature slice
      targetClass) :
    PointwiseUniversalAt.{0, u} platform temperature slice targetClass :=
  universal.compiler.pointwiseUniversalAt universal.covers

end CompiledUniversalForClass
end Simulation
end Tile
