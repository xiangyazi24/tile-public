/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.MacrostepInputs

/-!
# The seed entry point, at the strength actually needed

`MacrostepInputs` asks for an origin-pinned seed and a target seed occupying the
origin, and derives from them that the seed is fully decoded.  That derivation
is sound, but the hypothesis is stronger than the field it feeds, and the
repository already contains a proof that it can be too strong:
`RuntimeCommitScanSpineSeedFootprint.not_originPinned` refutes
`Blocks.OriginPinned` for the compiled scan-spine seed, which occupies the north
child macroblock as well as the origin.  A reduction whose hypothesis is
refutable for a seed the project actually builds is a reduction that seed cannot
use.

What the certificate needs is only that the seed be a legal normal form: every
occupied macroblock decodes.  A seed occupying several macroblocks is fine as
long as each of them decodes.  `macrostepOfQuiescentSeed` takes exactly that,
and takes the other nine inputs unchanged.

`MacrostepInputs.toMacrostep` is then one instance of it, obtained by the
origin-pinned route, and `toMacrostep_eq` records that they are the same datum
rather than two parallel entry points.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- **The macrostep datum from a quiescent seed.**  The seed hypothesis is the
field itself, not a sufficient condition for it. -/
def macrostepOfQuiescentSeed
    (temperature : 1 ≤ simulator.temperature)
    (rangeIn : Blocks.Representation.RangeIn R target.tileSet)
    (seed_decodes : R.represented slice simulator.seed = target.seed)
    (seed_quiescent : R.FullyDecoded slice simulator.seed)
    (decode_empty : R.decode (fun _ => none) = none)
    (launch : OrientedLaunchDiscipline R slice simulator)
    (build : BuildOneBlock R slice simulator target)
    (erasure : ErasureIsAProduction R slice simulator)
    (commit : Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice
      simulator target)
    (live : OpenFrontierIsLive R slice simulator target) :
    RepresentationMacrostep.Macrostep R slice simulator target where
  rangeIn := rangeIn
  quiescent := fun s => R.FullyDecoded slice s.1
  seed_decodes := seed_decodes
  seed_quiescent := seed_quiescent
  oneStep_progress := by
    intro alpha beta halpha hstep source hsource hQ hdecode
    exact oneStep_progress_of_buildOneBlock build halpha hstep hsource hQ hdecode
  quiescent_limit := by
    intro initial chain hstage finish hfinish
    exact fullyDecoded_quiescent_limit chain hstage finish hfinish
  core_projection := by
    intro source realization hsource hQ hproduces
    exact core_projection_of_erasure decode_empty erasure hsource hQ hproduces
  paper_commit_sound := commit
  clean :=
    mapsCleanly_of_producible (launch.freshBlockBacked temperature)
      seed_quiescent.supportConfined
  terminal_sound := by
    intro source hsource hterminal
    exact terminal_sound_of_openFrontier
      (Tile.Section4.Paper.Simulation.representedImageSound_of_paperOneStepCommitSound
        ⟨target.seedState, target.seed_producible, seed_decodes.symm⟩ commit)
      live source hsource hterminal

/-- The frozen structure's entry point is one instance of this one. -/
theorem toMacrostep_eq (I : MacrostepInputs R slice simulator target) :
    I.toMacrostep = macrostepOfQuiescentSeed I.temperature I.rangeIn
      I.seed_decodes I.seedFullyDecoded I.decode_empty I.launch I.build
      I.erasure I.commit I.live := rfl

/-- **And therefore the canonical simulation certificate, from a quiescent
seed.** -/
def certificateOfQuiescentSeed
    (temperature : 1 ≤ simulator.temperature)
    (rangeIn : Blocks.Representation.RangeIn R target.tileSet)
    (seed_decodes : R.represented slice simulator.seed = target.seed)
    (seed_quiescent : R.FullyDecoded slice simulator.seed)
    (decode_empty : R.decode (fun _ => none) = none)
    (launch : OrientedLaunchDiscipline R slice simulator)
    (build : BuildOneBlock R slice simulator target)
    (erasure : ErasureIsAProduction R slice simulator)
    (commit : Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice
      simulator target)
    (live : OpenFrontierIsLive R slice simulator target) :
    CanonicalSimulationCertificate R slice simulator target :=
  (macrostepOfQuiescentSeed temperature rangeIn seed_decodes seed_quiescent
    decode_empty launch build erasure commit live).certificate

end Simulation
end Tile

namespace Tile.Simulation
#check macrostepOfQuiescentSeed
#check toMacrostep_eq
#check certificateOfQuiescentSeed

#print axioms macrostepOfQuiescentSeed
#print axioms toMacrostep_eq
#print axioms certificateOfQuiescentSeed
end Tile.Simulation
