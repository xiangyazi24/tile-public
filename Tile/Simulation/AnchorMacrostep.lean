/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.AnchorCore
public import Tile.Simulation.AnchorWalkback
public import Tile.Simulation.BuildOneBlock
public import Tile.Simulation.FrontierLiveness
public import Tile.Simulation.OrientedLaunch

@[expose] public section


/-!
# The macrostep layer on the corrected normal form

Roots 1666 to 1674 built the certificate's generic layer on
`Blocks.Representation.FullyDecoded`.  Root 1676 refuted that normal form
against the seed this repository actually compiles, and replaced it by
`Blocks.Representation.AnchorDecoded`.  This file rebuilds the layer, and it is
the version the construction can use.

Only two fields change shape.

`oneStep_progress` now hands the construction a *vacant anchor* rather than an
empty macroblock.  That is the exact version and also the useful one: when a
target step places a tile at `y`, the block at `y` is not empty -- its parent
has already built an input superside there -- but its centre is unclaimed, so
no race has been decided and the construction may grow whichever tile the target
step names.

`core_projection` uses the anchor erasure of root 1677, which deletes only the
anchors of undecoded blocks and leaves every input superside standing.

The remaining eight fields are unchanged, and the assembly below shows that
nothing else in the layer depended on the discarded normal form.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {anchor : Blocks.Offset simulatorDim scale}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-! ## 1. One target step, from a vacant anchor -/

/-- **The construction obligation, with the unclaimed centre supplied.** -/
def AnchorBuildOneBlock
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ (alpha : target.State), target.Producible alpha →
    ∀ (y : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel)),
      target.CanAttach alpha y t →
      ∀ (source : simulator.State), simulator.Producible source →
        R.AnchorDecoded slice anchor source.1 →
        R.represented slice source.1 = alpha.1 →
        source.1 (Blocks.cellOf scale (slice.embed y) anchor) = none →
          ∃ finish : simulator.State,
            simulator.FiniteProduces source finish ∧
              R.AnchorDecoded slice anchor finish.1 ∧
                R.represented slice finish.1 = alpha.1.place y t

/-- **The anchor of the next target cell is unclaimed.**  The whole value of the
normal form for this field, and a theorem rather than a hypothesis. -/
theorem vacant_anchor_of_canAttach
    {alpha : target.State} {y : Geometry.Position targetDim}
    {t : TileType targetDim (GluePort TargetLabel)}
    (hattach : target.CanAttach alpha y t)
    {source : simulator.State}
    (hquiescent : R.AnchorDecoded slice anchor source.1)
    (hdecode : R.represented slice source.1 = alpha.1) :
    source.1 (Blocks.cellOf scale (slice.embed y) anchor) = none := by
  refine hquiescent.vacant_anchor_of_not_represented ?_
  rw [hdecode]
  exact hattach.2.1

/-- **`oneStep_progress` on the corrected normal form.** -/
theorem anchor_oneStep_progress
    (hbuild : AnchorBuildOneBlock R slice anchor simulator target)
    {alpha beta : target.State} (halpha : target.Producible alpha)
    (hstep : target.OneStep alpha beta)
    {source : simulator.State} (hsource : simulator.Producible source)
    (hquiescent : R.AnchorDecoded slice anchor source.1)
    (hdecode : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
      R.AnchorDecoded slice anchor finish.1 ∧
        R.represented slice finish.1 = beta.1 := by
  obtain ⟨y, t, hattach, rfl⟩ :=
    (target.oneStep_iff_exists_canAttach alpha beta).mp hstep
  obtain ⟨finish, hproduces, hfinishQ, hfinishDecode⟩ :=
    hbuild alpha halpha y t hattach source hsource hquiescent hdecode
      (vacant_anchor_of_canAttach hattach hquiescent hdecode)
  refine ⟨finish, hproduces, hfinishQ, ?_⟩
  rw [hfinishDecode, target.attachState_val alpha y t hattach]

/-! ## 2. Quiescence survives a block chain -/

theorem anchorDecoded_quiescent_limit
    {initial : simulator.State} (chain : simulator.FiniteBlockChain initial)
    (hstage : ∀ n, R.AnchorDecoded slice anchor (chain.boundary n).1)
    (finish : simulator.State) (hfinish : finish.1 = chain.limitRaw) :
    R.AnchorDecoded slice anchor finish.1 := by
  rw [hfinish]
  exact Blocks.Representation.anchorDecoded_limit R slice anchor
    chain.toOmegaChain hstage

/-! ## 3. The ten fields -/

/-- **The macrostep datum on the corrected normal form.**

The temperature hypothesis is gone.  It was there only to turn the tile-type
indexed launch class into the position-level one; with the position-level
residual taken directly, no field of the macrostep mentions the temperature. -/
def macrostepAtAnchor
    [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]
    (rangeIn : Blocks.Representation.RangeIn R target.tileSet)
    (seed_decodes : R.represented slice simulator.seed = target.seed)
    (seed_quiescent : R.AnchorDecoded slice anchor simulator.seed)
    (clean : ∀ source : simulator.State, simulator.Producible source →
      R.MapsCleanly slice source.1)
    (build : AnchorBuildOneBlock R slice anchor simulator target)
    (erasure : AnchorCoreExists R slice anchor simulator)
    (commit : Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice
      simulator target)
    (live : OpenFrontierIsLive R slice simulator target) :
    RepresentationMacrostep.Macrostep R slice simulator target where
  rangeIn := rangeIn
  quiescent := fun s => R.AnchorDecoded slice anchor s.1
  seed_decodes := seed_decodes
  seed_quiescent := seed_quiescent
  oneStep_progress := by
    intro alpha beta halpha hstep source hsource hQ hdecode
    exact anchor_oneStep_progress build halpha hstep hsource hQ hdecode
  quiescent_limit := by
    intro initial chain hstage finish hfinish
    exact anchorDecoded_quiescent_limit chain hstage finish hfinish
  core_projection := by
    intro source realization hsource hQ hproduces
    exact erasure source realization hsource hQ hproduces
  paper_commit_sound := commit
  clean := clean
  terminal_sound := by
    intro source hsource hterminal
    exact terminal_sound_of_openFrontier
      (Tile.Section4.Paper.Simulation.representedImageSound_of_paperOneStepCommitSound
        ⟨target.seedState, target.seed_producible, seed_decodes.symm⟩ commit)
      live source hsource hterminal

/-- **The stronger, physical entry point.**  A confined seed plus the
position-level launch residual (`OrientedLaunchDiscipline` implies it) is
enough to build the direct clean-mapping obligation `macrostepAtAnchor` wants;
this is the natural construction-level route, kept as an adapter rather than
folded into the semantic core. -/
def macrostepAtAnchor_of_bondedLaunch
    [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]
    (rangeIn : Blocks.Representation.RangeIn R target.tileSet)
    (seed_decodes : R.represented slice simulator.seed = target.seed)
    (seed_quiescent : R.AnchorDecoded slice anchor simulator.seed)
    (seed_confined : R.SupportConfined slice simulator.seed)
    (launch : FreshBlockBondedToDecoded R slice simulator)
    (build : AnchorBuildOneBlock R slice anchor simulator target)
    (erasure : AnchorCoreExists R slice anchor simulator)
    (commit : Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice
      simulator target)
    (live : OpenFrontierIsLive R slice simulator target) :
    RepresentationMacrostep.Macrostep R slice simulator target :=
  macrostepAtAnchor rangeIn seed_decodes seed_quiescent
    (mapsCleanly_of_producible (freshBlockBacked_of_bonded launch) seed_confined)
    build erasure commit live

/-- **And the certificate.** -/
def certificateAtAnchor
    [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]
    (rangeIn : Blocks.Representation.RangeIn R target.tileSet)
    (seed_decodes : R.represented slice simulator.seed = target.seed)
    (seed_quiescent : R.AnchorDecoded slice anchor simulator.seed)
    (clean : ∀ source : simulator.State, simulator.Producible source →
      R.MapsCleanly slice source.1)
    (build : AnchorBuildOneBlock R slice anchor simulator target)
    (erasure : AnchorCoreExists R slice anchor simulator)
    (commit : Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice
      simulator target)
    (live : OpenFrontierIsLive R slice simulator target) :
    CanonicalSimulationCertificate R slice simulator target :=
  (macrostepAtAnchor rangeIn seed_decodes seed_quiescent
    clean build erasure commit live).certificate

/-- **The certificate, from the stronger physical route.** -/
def certificateAtAnchor_of_bondedLaunch
    [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]
    (rangeIn : Blocks.Representation.RangeIn R target.tileSet)
    (seed_decodes : R.represented slice simulator.seed = target.seed)
    (seed_quiescent : R.AnchorDecoded slice anchor simulator.seed)
    (seed_confined : R.SupportConfined slice simulator.seed)
    (launch : FreshBlockBondedToDecoded R slice simulator)
    (build : AnchorBuildOneBlock R slice anchor simulator target)
    (erasure : AnchorCoreExists R slice anchor simulator)
    (commit : Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice
      simulator target)
    (live : OpenFrontierIsLive R slice simulator target) :
    CanonicalSimulationCertificate R slice simulator target :=
  (macrostepAtAnchor_of_bondedLaunch rangeIn seed_decodes seed_quiescent
    seed_confined launch build erasure commit live).certificate

end Simulation
end Tile

namespace Tile.Simulation
#check AnchorBuildOneBlock
#check vacant_anchor_of_canAttach
#check macrostepAtAnchor
#check macrostepAtAnchor_of_bondedLaunch
#check certificateAtAnchor
#check certificateAtAnchor_of_bondedLaunch

#print axioms vacant_anchor_of_canAttach
#print axioms anchor_oneStep_progress
#print axioms anchorDecoded_quiescent_limit
#print axioms macrostepAtAnchor
#print axioms macrostepAtAnchor_of_bondedLaunch
#print axioms certificateAtAnchor
#print axioms certificateAtAnchor_of_bondedLaunch
end Tile.Simulation
