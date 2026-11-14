/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Negative.ThreeD.Capstone
import Tile.Negative.Universality2D

/-!
# Three-dimensional intrinsic-universality corollaries

`ThreeD.not_simulates_T18_of_temperatureOne_dim3` refutes every
three-dimensional temperature-one simulation of the explicit planar T18
witness.  An alleged fixed three-dimensional platform universal for all aTAM
systems, or for all locally consistent systems, must in particular simulate
that witness.  The corollaries below make this one-target specialization
explicit at the pointwise semantic interface.

The negative theorem is proved under the library's conservative typed repair
of the paper's ill-typed cross-dimensional clean-mapping formula. These are
therefore certified repaired forms of the paper's Theorem 1.2 and its
locally-consistent result (published Theorem 1.4; long-edition Theorem 1.5),
not claims that the printed formula literally implies macro-height confinement.
-/

namespace Tile
namespace Negative

open ATAM
open Simulation

universe u v

/-- Strong semantic form of Theorem 1.2: no fixed three-dimensional
temperature-one platform can even pointwise simulate every two-dimensional
aTAM target. The fixed planar T18 target supplies the contradiction.

Uses P4 simulator-grid face-neighbour fuzz, the conservative cross-dimensional
clean-mapping convention in ERRATA.md P4. -/
theorem not_pointwiseUniversalAt_temperatureOne_dim3
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3 AllATAM := by
  intro huniversal
  rcases huniversal t18PackedSystem t18PackedSystem_allATAM with ⟨program⟩
  exact ThreeD.not_simulates_T18_of_temperatureOne_dim3 program.simulator
    program.scale program.representation program.programmed.temperatureOne
    program.simulates

/-- Theorem 1.5, three-dimensional simulator form for locally consistent
targets. T18 supplies the locally consistent witness. Uses P4 simulator-grid
face-neighbour fuzz, the cross-dimensional clean-mapping convention in
ERRATA.md P4. -/
theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim3
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3 LocallyConsistentATAM := by
  intro huniversal
  rcases huniversal t18PackedSystem t18PackedSystem_locallyConsistent with
    ⟨program⟩
  exact ThreeD.not_simulates_T18_of_temperatureOne_dim3 program.simulator
    program.scale program.representation program.programmed.temperatureOne
    program.simulates

/-- Theorem 1.5 with the target temperature explicitly fixed to two.
The fixed T18 witness belongs to this restricted locally consistent class.
Uses P4 simulator-grid face-neighbour fuzz, the cross-dimensional clean-mapping
convention in ERRATA.md P4. -/
theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3
      (fun target => LocallyConsistentATAM target ∧
        target.system.temperature = 2) := by
  intro huniversal
  rcases huniversal t18PackedSystem
    ⟨t18PackedSystem_locallyConsistent, Witness.T18.system_temperature⟩ with
    ⟨program⟩
  exact ThreeD.not_simulates_T18_of_temperatureOne_dim3 program.simulator program.scale
    program.representation program.programmed.temperatureOne program.simulates

/-- Theorem 1.6: the fixed planar T18 system has temperature two and resists
all temperature-one simulators in both dimensions, with arbitrary simulator
label universes, finite seeds, positive scales, and valid representations.
The 3D conclusion uses P4 simulator-grid face-neighbour fuzz, the conservative
cross-dimensional clean-mapping convention in ERRATA.md P4. -/
theorem exists_temperatureTwo_target_not_simulated_dim2_dim3 :
    ∃ target : System 2 Witness.T18.Glue,
      target = Witness.T18.system ∧ target.temperature = 2 ∧
      (∀ {Label : Type u} [DecidableEq Label]
        (S : System 2 Label) (scale : ℕ+)
        (R : Blocks.Representation 2 2 scale
          (TileType 2 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R (Blocks.SliceEmbedding.sameDimension 2) S target) ∧
      (∀ {Label : Type v} [DecidableEq Label]
        (S : System 3 Label) (scale : ℕ+)
        (R : Blocks.Representation 3 2 scale
          (TileType 3 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R Blocks.SliceEmbedding.plane2In3 S target) := by
  refine ⟨Witness.T18.system, rfl, Witness.T18.system_temperature, ?_, ?_⟩
  · intro Label _ S scale R htemperature
    exact not_simulates_T18_of_temperatureOne S scale R htemperature
  · intro Label _ S scale R htemperature
    exact ThreeD.not_simulates_T18_of_temperatureOne_dim3 S scale R htemperature

end Negative
end Tile
