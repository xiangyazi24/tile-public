/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Negative.Capstone2D
import Tile.Simulation.IntrinsicUniversality
import Tile.Witness.T18.Properties
import Tile.MW17.CapB_Thm11

/-!
# Two-dimensional intrinsic-universality corollaries

The hard geometric statement has already been isolated in
`not_simulates_T18_of_temperatureOne`: no two-dimensional temperature-one TAS
simulates the explicit T18 witness.  The paper's Theorem 1.1 and its
locally-consistent result now need only the logical observation that an alleged
fixed platform universal for a class must, in particular, supply a simulator
for that one member. The locally-consistent result is Theorem 1.4 in the
published SODA article and Theorem 1.5 in the longer authors'/arXiv edition.

We prove the stronger pointwise versions.  `PointwiseUniversalAt` forgets the
computability restriction on the source's seed/representation compilers, so a
platform failing here certainly cannot be intrinsically universal in the
paper's stronger sense.
-/

namespace Tile
namespace Negative

open ATAM
open Simulation

universe u v

/-- The paper's concrete T18 witness as a member of a heterogeneous target
class.  No relabeling or normalization is hidden in this packaging. -/
def t18PackedSystem : PackedSystem.{0} 2 where
  Label := Witness.T18.Glue
  labelDecidableEq := inferInstance
  system := Witness.T18.system

/-- Theorem 1.1 witness membership: T18 is an aTAM target. -/
@[simp]
theorem t18PackedSystem_allATAM :
    AllATAM t18PackedSystem :=
  trivial

/-- Theorem 1.5 witness membership. The target-class fact used for the locally consistent
corollary is the independently proved exact-threshold and mismatch-free audit
of all finite and omega T18 productions. -/
theorem t18PackedSystem_locallyConsistent :
    LocallyConsistentATAM t18PackedSystem :=
  Witness.T18.system_locallyConsistent

/-- Strong semantic form of the two-dimensional Theorem 1.1: no fixed
two-dimensional temperature-one platform can even pointwise simulate every
two-dimensional aTAM system.  Requiring computable compiler outputs can only
make the universality premise stronger, so the printed theorem follows. -/
theorem not_pointwiseUniversalAt_temperatureOne_dim2
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2) AllATAM := by
  intro huniversal
  rcases huniversal t18PackedSystem t18PackedSystem_allATAM with ⟨program⟩
  exact not_simulates_T18_of_temperatureOne program.simulator program.scale
    program.representation program.programmed.temperatureOne program.simulates

/-- Two-dimensional simulator form of the locally-consistent negative result
(published Theorem 1.4; long-edition Theorem 1.5). The same one-witness
specialization applies because T18 is locally consistent. -/
theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2) LocallyConsistentATAM := by
  intro huniversal
  rcases huniversal t18PackedSystem t18PackedSystem_locallyConsistent with
    ⟨program⟩
  exact not_simulates_T18_of_temperatureOne program.simulator program.scale
    program.representation program.programmed.temperatureOne program.simulates

/-- Theorem 1.5 with the target temperature explicitly fixed to two.
The fixed T18 witness belongs to this restricted locally consistent class. -/
theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim2
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2)
      (fun target => LocallyConsistentATAM target ∧
        target.system.temperature = 2) := by
  intro huniversal
  rcases huniversal t18PackedSystem
    ⟨t18PackedSystem_locallyConsistent, Witness.T18.system_temperature⟩ with
    ⟨program⟩
  exact not_simulates_T18_of_temperatureOne program.simulator program.scale
    program.representation program.programmed.temperatureOne program.simulates


/-- Meunier–Woods resolves Conjecture 1.4: no fixed planar temperature-one
platform pointwise simulates every temperature-one target with an arbitrary
finite seed.  Target and simulator labels range over independent universes. -/
theorem conjecture_1_4
    {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : TilePlatform 2 SimulatorLabel) :
    ¬PointwiseUniversalAt.{u, v} platform 1
      (Blocks.SliceEmbedding.sameDimension 2)
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  _root_.MW17.thm_1_1.{u, v} platform

/-- The same negative result for the native temperature-one class: every
standard aTAM system already carries a finite seed. -/
theorem conjecture_1_4_temperatureOne
    {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : TilePlatform 2 SimulatorLabel) :
    ¬PointwiseUniversalAt.{u, v} platform 1
      (Blocks.SliceEmbedding.sameDimension 2)
      (TemperatureOneATAM.{u} (d := 2)) := by
  intro huniversal
  apply conjecture_1_4.{u, v} platform
  intro target htarget
  exact huniversal target ((finiteSeedTemperatureOneATAM_iff target).mp htarget)

end Negative
end Tile

#print axioms Tile.Negative.conjecture_1_4
#print axioms Tile.Negative.conjecture_1_4_temperatureOne
