/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Definitions
import Tile.MW17.Lemmas.F11Pump
import Tile.Simulation.ExecutableCompiler
import Tile.Negative.Universality3D

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Source-facing interfaces for MW17

Checked 2026-11-11 (controller, realplane stage): 11 theorems, standard axioms. the controller added
the three negations against the literal Definition A.6.

`MW17.Pump.pumpW` is the list-level transcription of the closed-form word in
MW17 Definition 2.4.  The maintained semantic pumpability interface is instead
stated over `TypedPath.pumpWord`; that is the word used by
`Tile.MRW20.Pumpable` and by the exact omega-production theorem
`Tile.MRW20.pumpsAt_iff_produced`.

MW17 Definition A.6 quantifies arbitrary programming functions.  We first
package that literal quantifier by one dependent function returning the scale,
programmed seed/system, representation, and full simulation certificate.
`MW17ExecutableIntrinsicUniversalAt` is a strictly stronger repository-facing
version: one computable compiler on canonical target codes, together with
semantic coverage of the requested target class up to checked relabeling.
-/

namespace Tile.Negative.PaperInterfaces

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Simulation

universe u v

/-! ## Definition 2.6: pumpability -/

section Pumpability

variable {Label : Type u} [DecidableEq Label]

/-- MW17 Definition 2.6 in the finite typed-path interface used by the
formalization.  As in the printed sentence, the source path is understood to
be producible at its use site.  The proposition itself says that some
admissible `i < j` has an infinite pump word which is a seed-anchored typed
ray and whose exact seed omega-production contains precisely the seed and the
ray.

The exact-limit conjunct is the formal counterpart of the explanatory
paragraph after Definition 2.6: every pumped node is present and every point
outside the pump word agrees with the original seed. -/
def MW17Pumpable (S : System 2 Label)
    (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  ∃ i j, ∃ (hij : i < j) (hj : j < P.nodes.length),
    ∃ parent : Node 2 (GluePort Label),
      ∃ Q : TypedRay 2 S.glue.interactionLaw,
        Q.node = P.pumpWord i j hij hj ∧
          RayAnchored S S.seedState parent Q ∧
            ∃ beta : S.State, S.OmegaProduces S.seedState beta ∧
              (∀ n, beta.1 (Q.node n).1 = some (Q.node n).2) ∧
                ∀ x, (∀ n, (Q.node n).1 ≠ x) → beta.1 x = S.seed x

/-- The literal semantic form of Definition 2.6 is equivalent, at temperature
one, to the repository pumpability predicate consumed by the maintained path
library. -/
theorem mw17_pumpable_iff_repository_pumpable
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    (P : TypedPath 2 S.glue.interactionLaw) :
    MW17Pumpable S P ↔ Tile.MRW20.Pumpable S P := by
  constructor
  · rintro ⟨i, j, hij, hj, hproduced⟩
    exact ⟨i, j, hij, hj,
      (Tile.MRW20.pumpsAt_iff_produced
        S htemperature P i j hij hj).mpr hproduced⟩
  · rintro ⟨i, j, hij, hj, hpumps⟩
    exact ⟨i, j, hij, hj,
      (Tile.MRW20.pumpsAt_iff_produced
        S htemperature P i j hij hj).mp hpumps⟩

end Pumpability

/-! ## Definition A.6: intrinsic universality -/

section Universality

variable {simulatorDim targetDim : ℕ}
variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]

/-- Literal MW17 Definition A.6 at the repository's semantic interface.

The subtype is the class `C`.  Its single dependent programming function
bundles the paper's two arbitrary functions `R` and `S`, together with the
per-target scale and the proof that the emitted initialized fixed-platform
system fully simulates the target.  No computability claim is added here,
because none occurs in the printed Definition A.6. -/
def MW17IntrinsicUniversalAt
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ) (_htemperature : 0 < temperature)
    (slice : Tile.Blocks.SliceEmbedding targetDim simulatorDim)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  Nonempty
    (∀ target : {target : PackedSystem.{u} targetDim // targetClass target},
      PointwiseSimulation platform temperature slice target.1)

/-- Forget the arbitrary source-level programming function and retain one
simulation witness for each target. -/
theorem mw17_intrinsic_universal_at_pointwise
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ} {htemperature : 0 < temperature}
    {slice : Tile.Blocks.SliceEmbedding targetDim simulatorDim}
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (h : MW17IntrinsicUniversalAt platform temperature htemperature
      slice targetClass) :
    PointwiseUniversalAt platform temperature slice targetClass := by
  rcases h with ⟨program⟩
  intro target htarget
  exact ⟨program ⟨target, htarget⟩⟩

/-- Stronger executable canonical-code realization of the programming
interface requested in the question.

`ExecutableCompiler.compile` is the single computable first-order map whose
`ProgramData` projections determine the scale, simulator seed, and local
representation table.  `correct` certifies full simulation for the exact
emitted value.  `CoversUpTo` says that every semantic target in the class is a
checked relabeling of an admissible valid canonical code. -/
def MW17ExecutableIntrinsicUniversalAt
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (slice : Tile.Blocks.SliceEmbedding targetDim simulatorDim)
    (admissible : CanonicalTargetCode targetDim → Prop)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  Nonempty
      (ExecutableCompiler platform index temperature htemperature
        slice admissible) ∧
    CoversUpTo admissible targetClass

/-- Executable canonical-code intrinsic universality forgets to the pointwise
semantic interface for the same platform, temperature, slice, and target
class. -/
theorem mw17_executable_intrinsic_universal_at_pointwise
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {index : PlatformTileIndex platform}
    {temperature : ℕ} {htemperature : 0 < temperature}
    {slice : Tile.Blocks.SliceEmbedding targetDim simulatorDim}
    {admissible : CanonicalTargetCode targetDim → Prop}
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (h : MW17ExecutableIntrinsicUniversalAt platform index temperature
      htemperature slice admissible targetClass) :
    PointwiseUniversalAt platform temperature slice targetClass := by
  rcases h.1 with ⟨compiler⟩
  exact compiler.coversUpTo_pointwiseUniversalAt h.2

end Universality

/-! ## Computable-form negative corollaries -/

section NegativeCorollaries

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]

/-- MW17 Theorem 1.1, executable canonical-code form. -/
theorem not_mw17_theorem_one_executable_intrinsic_universal
    (platform : TilePlatform 2 SimulatorLabel)
    (index : PlatformTileIndex platform)
    (admissible : CanonicalTargetCode 2 → Prop) :
    ¬ MW17ExecutableIntrinsicUniversalAt platform index 1 Nat.one_pos
      (Tile.Blocks.SliceEmbedding.sameDimension 2) admissible
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  fun h => _root_.MW17.thm_1_1.{u, v} platform
    (mw17_executable_intrinsic_universal_at_pointwise h)

/-- MPSTWW14 Conjecture 1.4, through its MW17 resolution, with finite seed
written explicitly. -/
theorem not_conjecture_one_four_executable_intrinsic_universal
    (platform : TilePlatform 2 SimulatorLabel)
    (index : PlatformTileIndex platform)
    (admissible : CanonicalTargetCode 2 → Prop) :
    ¬ MW17ExecutableIntrinsicUniversalAt platform index 1 Nat.one_pos
      (Tile.Blocks.SliceEmbedding.sameDimension 2) admissible
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  fun h => Tile.Negative.conjecture_1_4.{u, v} platform
    (mw17_executable_intrinsic_universal_at_pointwise h)

/-- The same Conjecture 1.4 negation for the native temperature-one class. -/
theorem not_conjecture_one_four_temperature_one_executable_intrinsic_universal
    (platform : TilePlatform 2 SimulatorLabel)
    (index : PlatformTileIndex platform)
    (admissible : CanonicalTargetCode 2 → Prop) :
    ¬ MW17ExecutableIntrinsicUniversalAt platform index 1 Nat.one_pos
      (Tile.Blocks.SliceEmbedding.sameDimension 2) admissible
      (TemperatureOneATAM.{u} (d := 2)) :=
  fun h => Tile.Negative.conjecture_1_4_temperatureOne.{u, v} platform
    (mw17_executable_intrinsic_universal_at_pointwise h)

/-- MPSTWW14 Theorem 1.1, executable canonical-code form. -/
theorem not_mpstww_theorem_one_executable_intrinsic_universal
    (platform : TilePlatform 2 SimulatorLabel)
    (index : PlatformTileIndex platform)
    (admissible : CanonicalTargetCode 2 → Prop) :
    ¬ MW17ExecutableIntrinsicUniversalAt platform index 1 Nat.one_pos
      (Tile.Blocks.SliceEmbedding.sameDimension 2) admissible
      (AllATAM : PackedSystem.{0} 2 → Prop) :=
  fun h => Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim2 platform
    (mw17_executable_intrinsic_universal_at_pointwise h)

/-- MPSTWW14 Theorem 1.2, executable canonical-code form under the repository's
conservative typed cross-dimensional clean-mapping repair. -/
theorem not_mpstww_theorem_two_executable_intrinsic_universal
    (platform : TilePlatform 3 SimulatorLabel)
    (index : PlatformTileIndex platform)
    (admissible : CanonicalTargetCode 2 → Prop) :
    ¬ MW17ExecutableIntrinsicUniversalAt platform index 1 Nat.one_pos
      Tile.Blocks.SliceEmbedding.plane2In3 admissible
      (AllATAM : PackedSystem.{0} 2 → Prop) :=
  fun h => Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3 platform
    (mw17_executable_intrinsic_universal_at_pointwise h)

/-- MW17 Theorem 1.1 against the literal Definition A.6 (arbitrary programming functions). -/
theorem not_mw17_theorem_one_intrinsic_universal
    (platform : TilePlatform 2 SimulatorLabel) :
    ¬ MW17IntrinsicUniversalAt platform 1 Nat.one_pos
      (Tile.Blocks.SliceEmbedding.sameDimension 2)
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  fun h => _root_.MW17.thm_1_1.{u, v} platform (mw17_intrinsic_universal_at_pointwise h)

/-- MPSTWW14 Conjecture 1.4 against the literal Definition A.6. -/
theorem not_conjecture_one_four_intrinsic_universal
    (platform : TilePlatform 2 SimulatorLabel) :
    ¬ MW17IntrinsicUniversalAt platform 1 Nat.one_pos
      (Tile.Blocks.SliceEmbedding.sameDimension 2)
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  fun h => Tile.Negative.conjecture_1_4.{u, v} platform (mw17_intrinsic_universal_at_pointwise h)

/-- The temperature-one-class form of Conjecture 1.4 against the literal Definition A.6. -/
theorem not_conjecture_one_four_temperature_one_intrinsic_universal
    (platform : TilePlatform 2 SimulatorLabel) :
    ¬ MW17IntrinsicUniversalAt platform 1 Nat.one_pos
      (Tile.Blocks.SliceEmbedding.sameDimension 2)
      (TemperatureOneATAM.{u} (d := 2)) :=
  fun h => Tile.Negative.conjecture_1_4_temperatureOne.{u, v} platform
    (mw17_intrinsic_universal_at_pointwise h)

end NegativeCorollaries

end Tile.Negative.PaperInterfaces
