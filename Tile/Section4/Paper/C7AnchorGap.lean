/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Paper.C7TraceSilence
import Tile.Simulation.FrontierFromBuild

/-!
# The gap clause, and the two ways a platform can discharge it

`Simulation.AnchorGapIsLive` asks that every producible state whose anchor is
*not* decoded admits an attachment.  It is the local non-deadlock residual: the
only thing `Simulation.openFrontierIsLive_of_build` still needs once the build
clause is in hand.

There are exactly two shapes of discharge, and this file supplies both halves of
the cheap one.

* The **vacuous** route: show that every producible state *is* anchor-decoded.
  Then the premise never fires and no attachment has to be produced.  This is the
  only route available to a platform whose compiled system does not run, because
  such a platform has no attachment to offer.
* The **live** route: exhibit the attachment.  That is the expensive one and it
  belongs to a platform with a real protocol.

`anchorGapIsLive_of_allDecoded` is the vacuous route in one line.  The rest of
the file supplies what a sealed or nearly-sealed platform needs to feed it: the
compiled seed is anchor-decoded (`CompilerC7.seed_anchorDecoded`, repackaged at
the simulator's own seed state), and anchor-decodedness survives any placement
the compiled reader cannot hear.

That second lemma is the one with content.  The anchor cell of block `q` *is*
the first disjunct of `C7TraceSilence.TraceSample`, so a placement that no block
samples is simultaneously invisible to the represented image and invisible to
every anchor cell.  Both halves of `AnchorDecoded` therefore transfer unchanged.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Paper
namespace C7AnchorGap

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Section4.Paper.GridLayout

/-! ## 1. The vacuous route, in general -/

section Generic

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type} [DecidableEq SimulatorLabel]

/-- **A platform all of whose producible states decode has the gap for free.**
No attachment is ever demanded, because the premise of `AnchorGapIsLive` is
never met.  This is the whole of the clause for a system that cannot run. -/
theorem anchorGapIsLive_of_allDecoded
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (simulator : System simulatorDim SimulatorLabel)
    (hall : ∀ st : simulator.State, simulator.Producible st →
      R.AnchorDecoded slice anchor st.1) :
    AnchorGapIsLive R slice anchor simulator :=
  fun st hst hnot => absurd (hall st hst) hnot

end Generic

/-! ## 2. The compiled seed decodes, at the simulator's own seed state -/

variable (P : PlatformSpec) (code : CanonicalTargetCode 2)

/-- **The compiled seed is a normal form**, restated at
`PaperCommitResidual.simulator`.  `ProgramData.system_seed` is `rfl`, so this is
`CompilerC7.seed_anchorDecoded` with the packaging removed. -/
theorem seedState_anchorDecoded
    (hadm : CompilerC7.Admissible code) (hcode : code.Valid) :
    (PaperCommitResidual.representation P code).AnchorDecoded GridLayout.slice
      (CompilerC7.c7Anchor P code)
      (PaperCommitResidual.simulator P code).seedState.1 :=
  CompilerC7.seed_anchorDecoded P code hadm hcode

/-! ## 3. A placement the reader cannot hear preserves the normal form -/

/-- **Anchor-decodedness is silent too.**  The anchor cell of block `q` is the
centre cell `absCell (nT code) q (centerCell (nT code))`, which is the first
disjunct of `C7TraceSilence.TraceSample`.  So a placement no block samples
leaves every anchor cell and the whole represented image exactly as they were,
and `AnchorDecoded` transfers cell by cell. -/
theorem anchorDecoded_place_of_not_sample
    (raw : RawAssembly 3 (GluePort P.Label))
    (p : Position 3) (tile : PlatformSpec.Tile' P)
    (havoid : ∀ q : Position 2, ¬ C7TraceSilence.TraceSample code q p)
    (h : (PaperCommitResidual.representation P code).AnchorDecoded
      GridLayout.slice (CompilerC7.c7Anchor P code) raw) :
    (PaperCommitResidual.representation P code).AnchorDecoded GridLayout.slice
      (CompilerC7.c7Anchor P code) (raw.place p tile) := by
  intro y hy
  rw [C7TraceSilence.represented_place_eq_of_not_sample P code raw p tile havoid]
  refine h y ?_
  have hne : p ≠ absCell (CompilerC7.nT code) y (centerCell (CompilerC7.nT code)) := by
    intro hEq
    exact havoid y (Or.inl hEq)
  rw [CompilerC7.seed_anchor_cell P code raw y]
  rw [CompilerC7.seed_anchor_cell P code (raw.place p tile) y] at hy
  rwa [Configuration.place_of_ne raw tile (Ne.symm hne)] at hy

end C7AnchorGap
end Paper
end Section4
end Tile

namespace Tile.Section4.Paper.C7AnchorGap
#check anchorGapIsLive_of_allDecoded
#check seedState_anchorDecoded
#check anchorDecoded_place_of_not_sample
end Tile.Section4.Paper.C7AnchorGap
