/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.C7GapReduction

/-!
# A claimed centre with no reading is not a checkpoint

There is a counterexample schema that any careful reader of §4.2 will reach for
when looking at the selection clause, and it deserves a theorem rather than a
paragraph.

The schema.  Let target position `y` be empty and have two occupied neighbours,
across `e` and `e'`.  At temperature one a target tile `t` may bind the
`e`-neighbour and not the `e'`-neighbour.  Now build a simulator state in which
both neighbouring supertiles are decoded and have emitted their output
supersides, so block `y` has input supersides on both sides; let the probe from
side `e'` win the centre race (arXiv:1304.1679v2, §4.2.3, printed p. 29) and
stop before its selection row finishes.  §4.2.5 (printed p. 33) says a supertile
whose selection is incomplete represents empty space, so this state still
represents the same target assembly.  But the losing side cannot take the centre
back (§4.2.3, printed p. 31), and `t` is marked `n` on the winner's candidate
list (Figure 13, printed p. 28), so no continuation ever reads `t` at `y`.

The schema is real about the paper's dynamics.  It is not a counterexample to
anything this development asks, and the reason is one word in the clause's
hypotheses: `AnchorDecoded`.  The C7 anchor cell of a block *is* its centre cell
(`Tile.Construction.Seed.CompilerC7.seed_anchor_cell`), so an anchor-decoded configuration is
exactly one in which no block has a claimed centre and no reading.  The schema's state
is the negation of that, and every build clause in this development asks for its
source and its launched state to be anchor-decoded.

That is also why the checkpoint is the right notion and not an accident of
bookkeeping.  Definition 2.3 of the paper (printed pp. 11-12) does not ask every
producible assembly representing `alpha` to keep every future of `alpha`; it
selects a family of representatives and asks the futures of those, with every
other realization required only to be downstream of one.  `AnchorDecoded` is
this development's concrete choice of that family: a state that has not yet
committed a block halfway.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.C7CommitmentFreshness

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-- **The anchor cell is the centre cell.**  An anchor-decoded configuration
reads every block whose centre is claimed. -/
theorem decoded_of_centre_occupied
    (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State)
    (hQ : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).AnchorDecoded
      Tile.Construction.Encoding.GridLayout.slice (Tile.Construction.Seed.CompilerC7.c7Anchor P
          code) st.1)
    (y : Position 2)
    (hocc : st.1 (absCell (Tile.Construction.Seed.CompilerC7.nT code) y
      (centerCell (Tile.Construction.Seed.CompilerC7.nT code))) ≠ none) :
    (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice
      st.1 y ≠ none := by
  refine hQ y ?_
  rwa [Tile.Construction.Seed.CompilerC7.seed_anchor_cell P code st.1 y]

/-- **The counterexample schema is not a checkpoint.**  A state in which some
block's centre is claimed while the block still reads empty fails the very
hypothesis every build clause of this development asks of its launched state. -/
theorem not_anchorDecoded_of_claimed_undecoded
    (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State) (y : Position 2)
    (hocc : st.1 (absCell (Tile.Construction.Seed.CompilerC7.nT code) y
      (centerCell (Tile.Construction.Seed.CompilerC7.nT code))) ≠ none)
    (hundec : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 y = none) :
    ¬ (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).AnchorDecoded
      Tile.Construction.Encoding.GridLayout.slice (Tile.Construction.Seed.CompilerC7.c7Anchor P
          code) st.1 := fun hQ =>
  decoded_of_centre_occupied P code st hQ y hocc hundec

/-- **The centre of an undecoded block is vacant at a checkpoint.**  This is the
freshness the selection clause needs: at an anchor-decoded launched state, a
block that reads empty has not yet raced. -/
theorem centre_vacant_of_undecoded
    (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State)
    (hQ : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).AnchorDecoded
      Tile.Construction.Encoding.GridLayout.slice (Tile.Construction.Seed.CompilerC7.c7Anchor P
          code) st.1)
    (y : Position 2)
    (hundec : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 y = none) :
    st.1 (absCell (Tile.Construction.Seed.CompilerC7.nT code) y
      (centerCell (Tile.Construction.Seed.CompilerC7.nT code))) = none := by
  by_contra hocc
  exact decoded_of_centre_occupied P code st hQ y hocc hundec

end Tile.Construction.Seed.C7CommitmentFreshness
