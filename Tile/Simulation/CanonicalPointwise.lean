/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalReseed
public import Tile.Simulation.FiniteSeedLift

@[expose] public section


/-!
# Packaging global canonical fibers as a pointwise simulation

A global canonical simulation certificate already proves the complete
`Simulates` relation.  A compatible reseeding invariant supplies the one
strictly stronger construction fact needed after choosing a representative:
canonical checkpoints remain cofinal inside the future interval of that
representative.

This file packages those two facts without asking for a second simulation
proof or a preselected source function.  Global fiber inhabitedness gives a
representative separately for each target-producible state, and
`CanonicalReseedInvariant.tailBasis` restricts the same fiber family to its
descendants.  This is a semantic bridge only.  The fixed-platform compiler
must still compute the scale, initialized simulator, and representation that
index the two certificates.
-/

namespace Tile
namespace Simulation

open ATAM

universe u v

namespace CanonicalPointwiseSimulation

/-! ## Certificate packaging -/

/-- Build the canonical pointwise package from one fixed-platform witness,
one global canonical certificate, and the interval invariant for the same
fiber family.

The ordinary simulation field is derived from `certificate`; it is not an
independent premise.  The canonical-tail field uses only global inhabitedness
and the interval restriction theorem, so it introduces no scheduler,
fairness, or computable-choice claim. -/
def ofCertificate
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {target : PackedSystem.{u} targetDim}
    {scale : ℕ+}
    {simulator : System simulatorDim SimulatorLabel}
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))}
    (programmed : platform.ProgramsAt temperature simulator)
    (certificate : CanonicalSimulationCertificate
      R slice simulator target.system)
    (invariant : CanonicalReseedInvariant
      R slice simulator target.system certificate.fibers) :
    CanonicalPointwiseSimulation platform temperature slice target where
  pointwise := {
    scale := scale
    simulator := simulator
    programmed := programmed
    representation := R
    simulates := certificate.simulates }
  canonicalTail := by
    intro alpha halpha
    rcases certificate.fibers.inhabited alpha halpha with
      ⟨source, hsource⟩
    exact ⟨⟨source, invariant.tailBasis halpha hsource⟩⟩

/-! ## Data projections -/

/-- The packaged scale is exactly the scale indexing the representation. -/
@[simp]
theorem ofCertificate_scale
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {target : PackedSystem.{u} targetDim}
    {scale : ℕ+}
    {simulator : System simulatorDim SimulatorLabel}
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))}
    (programmed : platform.ProgramsAt temperature simulator)
    (certificate : CanonicalSimulationCertificate
      R slice simulator target.system)
    (invariant : CanonicalReseedInvariant
      R slice simulator target.system certificate.fibers) :
    (ofCertificate programmed certificate invariant).pointwise.scale = scale :=
  rfl

/-- The packaged simulator is the system certified by the construction. -/
@[simp]
theorem ofCertificate_simulator
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {target : PackedSystem.{u} targetDim}
    {scale : ℕ+}
    {simulator : System simulatorDim SimulatorLabel}
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))}
    (programmed : platform.ProgramsAt temperature simulator)
    (certificate : CanonicalSimulationCertificate
      R slice simulator target.system)
    (invariant : CanonicalReseedInvariant
      R slice simulator target.system certificate.fibers) :
    (ofCertificate programmed certificate invariant).pointwise.simulator =
      simulator :=
  rfl

/-- The packaged representation is exactly the decoder certified globally. -/
@[simp]
theorem ofCertificate_representation
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {target : PackedSystem.{u} targetDim}
    {scale : ℕ+}
    {simulator : System simulatorDim SimulatorLabel}
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))}
    (programmed : platform.ProgramsAt temperature simulator)
    (certificate : CanonicalSimulationCertificate
      R slice simulator target.system)
    (invariant : CanonicalReseedInvariant
      R slice simulator target.system certificate.fibers) :
    (ofCertificate programmed certificate invariant).pointwise.representation =
      R :=
  rfl

end CanonicalPointwiseSimulation

end Simulation
end Tile
