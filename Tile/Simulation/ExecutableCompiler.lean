/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.RelabelTarget
public import Mathlib.Computability.Partrec

@[expose] public section


/-!
# The executable compiler interface

This module replaces the legacy proof-valued compiler loophole
(`CompiledUniversalAt`, populated by `ProgramCode := Unit` and a classical
interpreter) with a data-level interface.  An `ExecutableCompiler` contains
exactly three things:

* a literal first-order data map `compile : CanonicalTargetCode targetDim →
  ProgramData` — no compiler-chosen `Code` type, no `ProgramCode` field;
* `compile_computable : Computable compile`, Mathlib's computability notion
  over the `Primcodable` instances of the two fixed first-order carriers.
  This is a genuine executability certificate, not the remark that a Lean
  `def` reduces; its *proof* may of course use classical logic, and proof-
  level axiom dependencies are reported separately from runtime evaluation;
* `correct`, which names the emitted value **exactly**: for every admissible
  valid code, `ProgramAdequate … code hcode (compile code)`.  There is no
  interpreter that rereads the code, no existential simulator, scale, seed,
  or representation, and no proof-selected output — `ProgramAdequate`'s
  fields are propositions about the deterministic projections of the exact
  first-order program data that `compile` emits.

Combined with semantic coverage up to relabeling (`CoversUpTo`), any
instance yields fixed-platform pointwise universality for the covered class:
the compiled package simulates the decoded canonical target exactly, and the
target-side relabel transport carries every clause of Definition 2.4 to the
semantic target while the simulator, scale, slice, seed, and platform stay
fixed.

**Boundary of this turn.**  This module defines and proves the *generic
interface only*.  It does not construct an `ExecutableCompiler` instance:
the concrete fixed platform, its tile inventory, and the Section 4 physical
producer that would populate `compile` and discharge `correct` remain open
construction obligations of the campaign.  Conversely, nothing here claims
that an arbitrary *semantic* map `System → CanonicalTargetCode` is
computable: canonical-syntax compiler correctness (this interface) and
semantic coverage up to relabeling (`CoversUpTo`, a pure existence
statement) are deliberately separate.
-/

namespace Tile
namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform} {temperature : ℕ}
  {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {admissible : CanonicalTargetCode targetDim → Prop}

/-- An executable compiler for one fixed platform, numbering,
temperature, and slice, over an admissibility predicate on canonical target
codes.

The input and output types are the fixed first-order carriers of the
foundation layer; `compile_computable` is Mathlib's `Computable` for the
literal `compile` map; and `correct` produces `ProgramAdequate` for the
exact emitted value `compile code` — the seed validity, decoder validity,
and full Definition 2.4 simulation of the deterministic projections of that
program data.  No unrestricted interpreter and no proof-selected output can occur:
every semantic object in the conclusion is a fixed function of
`compile code`, the platform numbering, and the input code. -/
structure ExecutableCompiler (platform : TilePlatform simulatorDim SimulatorLabel)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (admissible : CanonicalTargetCode targetDim → Prop) where
  compile : CanonicalTargetCode targetDim → ProgramData
  compile_computable : Computable compile
  correct : ∀ code, admissible code → ∀ hcode : code.Valid,
    ProgramAdequate platform index temperature htemperature slice code hcode
      (compile code)

namespace ExecutableCompiler

/-- The compiled pointwise semantic package at one admissible valid code:
the data-determined `PointwiseSimulation` of the exactly decoded canonical
target, built from the deterministic projections of `compile code`. -/
def toPointwise
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    PointwiseSimulation platform temperature slice (code.packed hcode) :=
  (compiler.correct code hadmissible hcode).toPointwise

/-- Readback regression: the packaged scale is exactly the scale of the
emitted program value. -/
theorem toPointwise_scale
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    (compiler.toPointwise code hadmissible hcode).scale =
      (compiler.compile code).scale := rfl

/-- Readback regression: the packaged simulator's raw seed is exactly the
decoded seed of the emitted program value. -/
theorem toPointwise_simulator_seed
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    (compiler.toPointwise code hadmissible hcode).simulator.seed =
      (compiler.compile code).decodeSeed index := rfl

/-- Readback regression: the packaged local block decoder is exactly the
table projection of the emitted program value. -/
theorem toPointwise_representation_decode
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    (code : CanonicalTargetCode targetDim) (hadmissible : admissible code)
    (hcode : code.Valid) :
    (compiler.toPointwise code hadmissible hcode).representation.decode =
      (compiler.compile code).decodeBlock index code := rfl

/-- Readback regression: the compiler's data map carries Mathlib's
`Computable` certificate by its field, not by any reduction remark. -/
theorem compile_computable'
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible) : Computable compiler.compile :=
  compiler.compile_computable

/-- The compiler theorem shape: an executable compiler together with
semantic coverage up to relabeling yields fixed-platform pointwise
universality for the covered class.  Each class member is the relabeled
decode of an admissible valid code; the compiled package simulates that
decoded target exactly, and the target-side relabel transport carries full
`Simulates` to the semantic member while the simulator, scale, slice, seed,
and platform stay fixed.

This is the generic composition only.  It asserts nothing about the still
unconstructed Section 4 physical compiler instance, and it does not claim
computability of any semantic `System → CanonicalTargetCode` map — coverage
is consumed as a pure existence statement. -/
theorem coversUpTo_pointwiseUniversalAt
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (hcovers : CoversUpTo admissible targetClass) :
    PointwiseUniversalAt platform temperature slice targetClass := by
  intro target htarget
  obtain ⟨code, hcode, hadmissible, ⟨rho⟩⟩ := hcovers target htarget
  exact ⟨(compiler.toPointwise code hadmissible hcode).relabelTarget rho
    (ProgramAdequate.toPointwise_representation_rangeIn
      (compiler.correct code hadmissible hcode))⟩

end ExecutableCompiler

end Simulation
end Tile
