/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.SidedBuild

/-!
# The race only has to be run on a side that actually supports the attachment

`SidedBuildStages.race` quantifies over every occupied neighbour of a vacant
target cell.  Its only consumer does not.

`SidedBuildStages.anchorBuildOneBlock` obtains its side from
`exists_supportingSide_of_canAttach`, which hands back four things: the
direction, the neighbour's tile, the neighbour's *positive contribution* to the
tile being attached, and the occupancy.  It then passes three of them to `race`
and throws the positive contribution away, only to hand it to `select`
immediately afterwards.

So the free form asks a construction to schedule a launch across a side that
need not bind at all -- a race the aTAM's dynamics can never be asked to run,
because no attachment at that cell is ever supported from there.  That is not a
harder theorem about the same construction; it is a theorem about transitions
the consumer cannot request.  Section 4.2.5 is explicit on the point in the
other direction too: a side whose encoded word is all `n` "terminates before it
starts to build a corresponding input superside", so a faithful construction
does *not* run the protocol on an unsupported side.

This file supplies the parallel record whose `race` keeps the premise, and the
assembler that threads it.  Nothing in `SidedBuildStages` is touched: the free
record and its assembler stay exactly as they are, and a construction that can
prove the stronger race still gets the build clause through the old route.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM
open Blocks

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

/-- **One macrostep, with the winning side named and required to support the
attachment.**  Identical to `SidedBuildStages` except that `race` may assume the
attachment it is racing for, and that the named side positively contributes to
it. -/
structure SupportedSidedBuildStages
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- `LaunchedFrom e y s`: in `s`, the macroblock over `y` has been started by
  the neighbour in direction `e`. -/
  LaunchedFrom : Geometry.Direction targetDim → Geometry.Position targetDim →
    simulator.State → Prop
  /-- **Supported race completeness.**  From a checkpoint, a decoded neighbour
  that *positively binds* a tile into a vacant target cell can be scheduled to
  launch that cell.  The unsupported sides the free form also quantified over
  are gone. -/
  race : ∀ (alpha : target.State), target.Producible alpha →
    ∀ (y : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel))
      (e : Geometry.Direction targetDim)
      (neighbourTile : TileType targetDim (GluePort TargetLabel)),
      target.CanAttach alpha y t →
      0 < contribution target.glue.interactionLaw alpha.1 y t e →
      alpha.1 (Geometry.Position.translate e.step y) = some neighbourTile →
      ∀ source : simulator.State, simulator.Producible source →
        R.AnchorDecoded slice anchor source.1 →
        R.represented slice source.1 = alpha.1 →
          ∃ launched : simulator.State,
            simulator.FiniteProduces source launched ∧
              R.AnchorDecoded slice anchor launched.1 ∧
                R.represented slice launched.1 = alpha.1 ∧
                  LaunchedFrom e y launched
  /-- **Selection completeness.**  Unchanged: a block launched from a side can
  commit to any target tile the glue across that side permits. -/
  select : ∀ (alpha : target.State) (y : Geometry.Position targetDim)
    (t : TileType targetDim (GluePort TargetLabel))
    (e : Geometry.Direction targetDim),
    target.CanAttach alpha y t →
    0 < contribution target.glue.interactionLaw alpha.1 y t e →
    ∀ launched : simulator.State, simulator.Producible launched →
      R.AnchorDecoded slice anchor launched.1 →
      R.represented slice launched.1 = alpha.1 →
      LaunchedFrom e y launched →
        ∃ finish : simulator.State,
          simulator.FiniteProduces launched finish ∧
            R.AnchorDecoded slice anchor finish.1 ∧
              R.represented slice finish.1 = alpha.1.place y t

namespace SupportedSidedBuildStages

/-- **The build obligation, from the supported race and the selection.**  The
same assembly as `SidedBuildStages.anchorBuildOneBlock`, with the positive
contribution threaded into the race instead of discarded. -/
theorem anchorBuildOneBlock (htemperature : 1 ≤ target.temperature)
    (D : SupportedSidedBuildStages R slice anchor simulator target) :
    AnchorBuildOneBlock R slice anchor simulator target := by
  intro alpha halpha y t hattach source hsource hQ hdecode _
  obtain ⟨e, neighbourTile, hpositive, hneighbour⟩ :=
    exists_supportingSide_of_canAttach htemperature hattach
  obtain ⟨launched, hreach, hlaunchedQ, hlaunchedDecode, hlaunched⟩ :=
    D.race alpha halpha y t e neighbourTile hattach hpositive hneighbour
      source hsource hQ hdecode
  obtain ⟨finish, hrun, hfinishQ, hfinishDecode⟩ :=
    D.select alpha y t e hattach hpositive launched
      (System.Produces.trans simulator hsource (Or.inl hreach))
      hlaunchedQ hlaunchedDecode hlaunched
  exact ⟨finish, hreach.trans hrun, hfinishQ, hfinishDecode⟩

/-- **The free race is a supported race.**  A construction that already proved
the stronger form loses nothing by moving to this record. -/
def ofSidedBuildStages
    (D : SidedBuildStages R slice anchor simulator target) :
    SupportedSidedBuildStages R slice anchor simulator target where
  LaunchedFrom := D.LaunchedFrom
  race := by
    intro alpha halpha y t e neighbourTile hattach _hpositive hneighbour
    exact D.race alpha halpha y e neighbourTile hneighbour hattach.2.1
  select := D.select

end SupportedSidedBuildStages

end Simulation
end Tile

namespace Tile.Simulation
#check SupportedSidedBuildStages
#check SupportedSidedBuildStages.anchorBuildOneBlock
#check SupportedSidedBuildStages.ofSidedBuildStages
end Tile.Simulation
