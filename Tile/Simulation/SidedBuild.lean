/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.BuildStages
import Tile.Simulation.FreshBlockBond

/-!
# The build obligation is a race and a selection

`AnchorBuildStages` cuts the build residual at the handoff but leaves the
interface predicate free.  Section 4 says what the interface is, and the reading
has a consequence the free form hides.

The construction's candidate list is indexed by the represented parent tile and
the *oriented side*: after a macrotile commits, its output computation copies,
out of the carried encoding of the target tile set, the row for the tile it
selected and the side it is building.  The selection row of the child then reads
only the list of the side whose probe won the centre.  So a macrotile does not
choose from the union of what its neighbours offer; it chooses from one
neighbour's offer, and the target's nondeterminism is realized by *which*
neighbour wins.

That makes the build obligation two obligations with a side in between.

* **Race completeness.**  From a checkpoint, a decoded neighbour that bonds
  toward a vacant target cell can be scheduled to launch it -- i.e. every
  supporting side can win.  This is where the aTAM's free scheduler does the
  work, and it is the clause the paper states as a mechanism and never
  discharges.
* **Selection completeness.**  A block launched from a given side can commit to
  any target tile the glue across that side permits.  This is the selection row,
  and it is close to definitional from the encoding.

At temperature one `CanAttach` already hands over the side, so the two compose
with nothing left between them.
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

/-- **One macrostep, with the winning side named.** -/
structure SidedBuildStages
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- `LaunchedFrom e y s`: in `s`, the macroblock over `y` has been started by
  the neighbour in direction `e`, and that neighbour's side is the one whose
  probe will win. -/
  LaunchedFrom : Geometry.Direction targetDim → Geometry.Position targetDim →
    simulator.State → Prop
  /-- **Race completeness.**  From a checkpoint, a decoded neighbour that bonds
  toward a vacant target cell can be scheduled to launch it.  The image does not
  move and the checkpoint is not left, because the child does not decode until
  its own selection completes. -/
  race : ∀ (alpha : target.State), target.Producible alpha →
    ∀ (y : Geometry.Position targetDim) (e : Geometry.Direction targetDim)
      (neighbourTile : TileType targetDim (GluePort TargetLabel)),
      alpha.1 (Geometry.Position.translate e.step y) = some neighbourTile →
      alpha.1 y = none →
      ∀ source : simulator.State, simulator.Producible source →
        R.AnchorDecoded slice anchor source.1 →
        R.represented slice source.1 = alpha.1 →
          ∃ launched : simulator.State,
            simulator.FiniteProduces source launched ∧
              R.AnchorDecoded slice anchor launched.1 ∧
                R.represented slice launched.1 = alpha.1 ∧
                  LaunchedFrom e y launched
  /-- **Selection completeness.**  A block launched from a side can commit to
  any target tile the glue across that side permits. -/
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

namespace SidedBuildStages

/-- **The build obligation, from the race and the selection.**  At temperature
one `CanAttach` supplies the side, so nothing sits between them. -/
theorem anchorBuildOneBlock (htemperature : 1 ≤ target.temperature)
    (D : SidedBuildStages R slice anchor simulator target) :
    AnchorBuildOneBlock R slice anchor simulator target := by
  intro alpha halpha y t hattach source hsource hQ hdecode _
  obtain ⟨e, neighbourTile, hpositive, hneighbour⟩ :=
    exists_supportingSide_of_canAttach htemperature hattach
  obtain ⟨launched, hreach, hlaunchedQ, hlaunchedDecode, hlaunched⟩ :=
    D.race alpha halpha y e neighbourTile hneighbour hattach.2.1 source hsource hQ hdecode
  obtain ⟨finish, hrun, hfinishQ, hfinishDecode⟩ :=
    D.select alpha y t e hattach hpositive launched
      (System.Produces.trans simulator hsource (Or.inl hreach))
      hlaunchedQ hlaunchedDecode hlaunched
  exact ⟨finish, hreach.trans hrun, hfinishQ, hfinishDecode⟩

/-- The side-indexed cut refines the free one. -/
def toAnchorBuildStages (htemperature : 1 ≤ target.temperature)
    (D : SidedBuildStages R slice anchor simulator target) :
    AnchorBuildStages R slice anchor simulator target where
  Launched := fun y t s => ∃ e : Geometry.Direction targetDim,
    D.LaunchedFrom e y s ∧
      0 < contribution target.glue.interactionLaw (R.represented slice s.1) y t e
  handoff := by
    intro alpha halpha y t hattach source hsource hQ hdecode
    obtain ⟨e, neighbourTile, hpositive, hneighbour⟩ :=
      exists_supportingSide_of_canAttach htemperature hattach
    obtain ⟨launched, hreach, hlaunchedQ, hlaunchedDecode, hlaunched⟩ :=
      D.race alpha halpha y e neighbourTile hneighbour hattach.2.1 source hsource hQ hdecode
    refine ⟨launched, hreach, hlaunchedQ, hlaunchedDecode, e, hlaunched, ?_⟩
    rw [hlaunchedDecode]
    exact hpositive
  commit := by
    intro alpha halpha y t hattach launched hlaunched hQ hdecode hmark
    obtain ⟨e, hfrom, hpositive⟩ := hmark
    rw [hdecode] at hpositive
    exact D.select alpha y t e hattach hpositive launched hlaunched hQ hdecode hfrom

end SidedBuildStages

end Simulation
end Tile

namespace Tile.Simulation
#check SidedBuildStages
#check SidedBuildStages.anchorBuildOneBlock

#print axioms SidedBuildStages.anchorBuildOneBlock
#print axioms SidedBuildStages.toAnchorBuildStages
end Tile.Simulation
