/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.BuildOneBlock
import Tile.Simulation.FrontierLiveness
import Tile.Simulation.OrientedLaunch

/-!
# The generic layer, closed

`Macrostep` has ten fields.  This file assembles all ten from inputs that are
either data about the construction or statements about what it physically does,
with no remaining generic mathematics between them.  It exists to *prove* that
claim rather than assert it: if some field still needed a general theorem, this
file would not compile.

What an instance owes, and nothing else:

* `rangeIn` -- the decoder answers inside the target inventory;
* `seed_decodes` -- the simulator seed decodes to the target seed, with the seed
  origin-pinned and the target seed occupying the origin;
* `decode_empty` -- an empty macroblock decodes to nothing;
* `launch` -- the oriented boundary census and the causal order behind it;
* `build` -- one empty macroblock can be grown into a decoded one;
* `erasure` -- the undecoded blocks can be left out and put back;
* `commit` -- every placement is decoder-neutral or one legal target step;
* `live` -- an open target frontier keeps the simulator alive.

Everything else in the certificate now follows: quiescence is
`Blocks.Representation.FullyDecoded`, the seed is quiescent because the origin
block decodes, quiescence survives limits because both its halves are monotone,
the core below a realization is the erasure of its undecoded blocks, the target
cell of the next step has an empty macroblock so the construction never has to
reason about a decided race, clean mapping comes from the census, and terminal
soundness is liveness plus image soundness.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type*} {TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- Everything a construction owes, and nothing a general theory can supply. -/
structure MacrostepInputs
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- The simulator runs at temperature one, or above. -/
  temperature : 1 ≤ simulator.temperature
  /-- Decoded tiles are target inventory tiles. -/
  rangeIn : Blocks.Representation.RangeIn R target.tileSet
  /-- The seed decodes to the target seed. -/
  seed_decodes : R.represented slice simulator.seed = target.seed
  /-- The seed occupies one macroblock, the origin's. -/
  seed_originPinned : Blocks.OriginPinned scale simulator.seed
  /-- The target seed occupies the origin. -/
  target_seed_origin :
    (Geometry.Position.origin : Geometry.Position targetDim) ∈ target.seed.support
  /-- An empty macroblock decodes to nothing. -/
  decode_empty : R.decode (fun _ => none) = none
  /-- The oriented boundary census and the causal order behind it. -/
  launch : OrientedLaunchDiscipline R slice simulator
  /-- One empty macroblock can be grown into a decoded one. -/
  build : BuildOneBlock R slice simulator target
  /-- The undecoded blocks can be left out and put back. -/
  erasure : ErasureIsAProduction R slice simulator
  /-- Every placement is decoder-neutral or one legal target step. -/
  commit : Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice simulator target
  /-- An open target frontier keeps the simulator alive. -/
  live : OpenFrontierIsLive R slice simulator target

namespace MacrostepInputs

variable
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- The seed is fully decoded. -/
theorem seedFullyDecoded (I : MacrostepInputs R slice simulator target) :
    R.FullyDecoded slice simulator.seed :=
  fullyDecoded_seed_of_decodes (target := target) I.seed_originPinned I.seed_decodes
    I.target_seed_origin

/-- Hence confined, which is the base case of clean mapping. -/
theorem seedConfined (I : MacrostepInputs R slice simulator target) :
    R.SupportConfined slice simulator.seed :=
  I.seedFullyDecoded.supportConfined

/-- Clean mapping for every producible state. -/
theorem cleanly (I : MacrostepInputs R slice simulator target) :
    ∀ source : simulator.State, simulator.Producible source →
      R.MapsCleanly slice source.1 :=
  I.launch.mapsCleanly_of_producible I.temperature I.seedConfined

/-- Confinement for every producible state, the form the field wants. -/
theorem confined (I : MacrostepInputs R slice simulator target) :
    ∀ source : simulator.State, simulator.Producible source →
      R.SupportConfined slice source.1 :=
  supportConfined_of_producible (I.launch.freshBlockBacked I.temperature)
    I.seedConfined

/-- The decoded-seed witness. -/
theorem seedWitness (I : MacrostepInputs R slice simulator target) :
    ConstructiveImageSound.DecodedSeedWitness R slice simulator target :=
  ⟨target.seedState, target.seed_producible, I.seed_decodes.symm⟩

/-- Image soundness, from the commit field alone. -/
theorem imageSound (I : MacrostepInputs R slice simulator target) :
    ∀ source : simulator.State, simulator.Producible source →
      target.RawProducible (R.represented slice source.1) :=
  Tile.Section4.Paper.Simulation.representedImageSound_of_paperOneStepCommitSound
    I.seedWitness I.commit

/-- **All ten fields.** -/
def toMacrostep [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]
    (I : MacrostepInputs R slice simulator target) :
    RepresentationMacrostep.Macrostep R slice simulator target where
  rangeIn := I.rangeIn
  quiescent := fun s => R.FullyDecoded slice s.1
  seed_decodes := I.seed_decodes
  seed_quiescent := I.seedFullyDecoded
  oneStep_progress := by
    intro alpha beta halpha hstep source hsource hQ hdecode
    exact oneStep_progress_of_buildOneBlock I.build halpha hstep hsource hQ hdecode
  quiescent_limit := by
    intro initial chain hstage finish hfinish
    exact fullyDecoded_quiescent_limit chain hstage finish hfinish
  core_projection := by
    intro source realization hsource hQ hproduces
    exact core_projection_of_erasure I.decode_empty I.erasure hsource hQ hproduces
  paper_commit_sound := I.commit
  clean := I.cleanly
  terminal_sound := by
    intro source hsource hterminal
    exact terminal_sound_of_openFrontier I.imageSound I.live source hsource hterminal

/-- **And therefore the canonical simulation certificate.** -/
def certificate [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]
    (I : MacrostepInputs R slice simulator target) :
    CanonicalSimulationCertificate R slice simulator target :=
  I.toMacrostep.certificate

end MacrostepInputs

end Simulation
end Tile

namespace Tile.Simulation
#check MacrostepInputs
#check MacrostepInputs.toMacrostep
#check MacrostepInputs.certificate

#print axioms MacrostepInputs.seedFullyDecoded
#print axioms MacrostepInputs.cleanly
#print axioms MacrostepInputs.imageSound
#print axioms MacrostepInputs.toMacrostep
#print axioms MacrostepInputs.certificate
end Tile.Simulation
