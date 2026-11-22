/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.C7AnchorGap

/-!
# The gap clause, turned toward the construction

`Simulation.AnchorGapIsLive` quantifies over every producible state and asks,
whenever the anchor is not decoded, for *some* legal attachment anywhere.  Read
at the compiled program that premise is sharp: the anchor cell of block `y` is
the block's centre cell, so a state falsifying `AnchorDecoded` is a state in
which some block has a written centre and does not yet decode.

That is exactly the window between §4.2.3 and §4.2.5 -- the probe has won the
centre, the selection row has not finished -- and in that window the row is
mid-flight, so the assembly is not stuck.
`Tile.Construction.Seed.C7AnchorGap.anchorGapIsLive_of_allDecoded` takes the other route and closes
the premise as impossible; its own docstring says that is the clause for a system that cannot run.
This file takes the running route instead, and states the obligation the running route owes:

  a block whose centre is written and which does not yet decode
  has a legal attachment somewhere.

Nothing here is a new claim about the construction.  It is the negation of
`AnchorDecoded` unfolded once, so that what the clause asks is stated in the
construction's own vocabulary: a started block is never stuck.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.C7GapReduction

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-- **A started block is never stuck.**  If block `y`'s centre cell is written
and block `y` does not yet decode, the assembly has a legal attachment. -/
def StartedBlockHasFrontier : Prop :=
  ∀ st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State,
    (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).Producible st →
    ∀ y : Position 2,
      st.1 (absCell (Tile.Construction.Seed.CompilerC7.nT code) y
          (centerCell (Tile.Construction.Seed.CompilerC7.nT code)))
        ≠ none →
      (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
          Tile.Construction.Encoding.GridLayout.slice
          st.1 y = none →
        ∃ (cell : Position 3) (tile : TileType 3 (GluePort P.Label)),
          (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).CanAttach st cell tile

/-- **The gap clause, from the running route.**  One unfolding of the negation
of `AnchorDecoded`, and one rewrite of the anchor cell into the centre cell. -/
theorem anchorGapIsLive_of_startedBlockHasFrontier
    (h : StartedBlockHasFrontier P code) :
    AnchorGapIsLive (Tile.Construction.Seed.CompiledCommitSoundness.representation P code)
      Tile.Construction.Encoding.GridLayout.slice (Tile.Construction.Seed.CompilerC7.c7Anchor P
          code)
      (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code) := by
  intro st hst hnot
  rw [Blocks.Representation.AnchorDecoded] at hnot
  push Not at hnot
  obtain ⟨y, hocc, hdec⟩ := hnot
  refine h st hst y ?_ hdec
  rwa [Tile.Construction.Seed.CompilerC7.seed_anchor_cell P code st.1 y] at hocc

end Tile.Construction.Seed.C7GapReduction
