/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.TraceCommitBinds
import Tile.Construction.Seed.CompilerC7
import Tile.Construction.Encoding.GridLayout

/-!
# The paper event theorem at the compiled program, and its one residual

Everything in `Tile.Construction.Seed.TraceCommitBinds` is stated for an abstract program whose
decoder table is a compiled trace table.  The paper's own program is such a program:
`Tile.Construction.Seed.CompilerC7.compile` is literally
`Tile.Construction.Seed.TraceDecoder.traceProgram` of `Tile.Construction.Seed.CompilerC7.readers`,
so the agreement hypothesis is `rfl`.

Instantiating there gives the campaign's target in the form it will finally be
used: for any platform spec and any valid temperature-one code, the paper's
one-step commit soundness for the exact compiled simulator and the exact
compiled representation follows from one statement about that platform,
`PaperCompleteRowBinds`.

That statement is not proved here.  It is the residual, and it says what the
construction owes: a completed selection row names a candidate that positively
binds a tile id the neighbouring block already decodes to.

## What is *not* part of the residual

Four things a reader might expect to owe here are already discharged upstream,
and the residual should not be restated to include them.

* **Coverage of every first decode.**  A guarded rule "if the block has a centre
  owner and a completed selection then the selected tile binds" says nothing at a
  first decode that arises some other way, so coverage is a genuinely separate
  implication -- but it is proved, not assumed:
  `Tile.Construction.Seed.TraceCommitSound.commitAttachable_of_traceCommitAttachable` factors
  `traceDecode` through `Option.bind`, so a block that reads at all has a centre
  owner and that owner's completed selection.  The owner is quantified over the
  whole owner type, so no branch of the decoder can bypass the rule.
* **Only one block changes.**  `Tile.Blocks.represented_place_changes_at_most_one` is
  unconditional: placing one tile changes the reading of at most one target
  cell.  That is what turns "this block newly reads `t`, and `t` attaches" into
  the paper's one-target-step alternative.
* **An existing reading is never disturbed.**  `represented_mono` gives it, and
  `RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable` uses it
  to locate the changed cell.
* **The target attachment itself.**  `CanonicalTargetAttach.canAttach_of_positivelyBinds`
  turns one positively binding decoded neighbour into a legal temperature-one
  target attachment; no second neighbour is needed and none is assumed.

## What the guards mean

The centre owner and the selection are read in the state **after** the step, not
before: the placement being audited may be the one that supplies the owner, and
a pre-state guard would miss exactly that event.  The "no reading before" guard
is on the state before.  `selectionComplete` is a *value* completion -- a
committed, readable selected index -- not completion of every cell of the
physical row, and not completion of the macroblock; substituting the stronger
predicate would leave the early first decodes uncovered, and they cannot be
recovered later because the block no longer reads `none`.  The conclusion names
the neighbour's reading in the state **before** the step: a neighbour that only
decodes afterwards is not a witness.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CompiledCommitSoundness

open Tile.ATAM
open Tile.Simulation
open Tile.Construction.Seed.TraceDecoder

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-- The compiled paper simulator: the platform's whole inventory, at temperature
one, seeded by the compiled seed supertile. -/
def simulator : System 3 P.Label :=
  (Tile.Construction.Seed.CompilerC7.compile P code).system P.index 1 Nat.one_pos
    (Tile.Construction.Seed.CompilerC7.seedValid P code)

/-- The compiled paper representation: the compiled trace table, packaged. -/
def representation :
    Blocks.Representation 3 2 (Tile.Construction.Seed.CompilerC7.compile P code).scale
      (TileType 3 (GluePort P.Label)) (TileType 2 (GluePort code.Label)) :=
  (Tile.Construction.Seed.CompilerC7.compile P code).representation P.index code
    (Tile.Construction.Seed.CompilerC7.decoderValid P code)

/-- **The residual of the paper event theorem**: `CompleteRowBinds` at the
compiled program.  A placement that gives a block a centre owner and that
owner's completed selection row, where the block had no reading before, selects
a candidate that positively binds a tile id the neighbour across its slot
already decodes to. -/
def PaperCompleteRowBinds : Prop :=
  Tile.Construction.Seed.TraceCommitBinds.CompleteRowBinds
      (program := Tile.Construction.Seed.CompilerC7.compile P code)
    (Tile.Construction.Seed.CompilerC7.readers P code)
        (Tile.Construction.Seed.CompilerC7.decoderValid P code)
    Tile.Construction.Encoding.GridLayout.slice (simulator P code)

/-- The compiled program's table is the compiled trace table of its own
readers.  Stated through `traceProgram_decoder` rather than by `rfl`, which
forces `whnf` into the table's `List.ofFn`. -/
theorem compile_decoder :
    (Tile.Construction.Seed.CompilerC7.compile P code).decoder =
      traceRows P.index (Tile.Construction.Seed.CompilerC7.compile P code).scale
        (Tile.Construction.Seed.CompilerC7.readers P code) :=
  Tile.Construction.Seed.TraceDecoder.traceProgram_decoder P.index
      (Tile.Construction.Seed.CompilerC7.scalePred code)
    (Tile.Construction.Seed.CompilerC7.readers P code)
        (Tile.Construction.Seed.CompilerC7.seedPlacements P code)

/-- **The paper event theorem for the exact compiled pair, from the residual
alone.** -/
theorem paperOneStepCommitSound_of_residual (hcode : code.Valid)
    (htemp : code.temperature = 1) (h : PaperCompleteRowBinds P code) :
    Tile.Simulation.Simulation.PaperOneStepCommitSound
      (representation P code) Tile.Construction.Encoding.GridLayout.slice (simulator P code)
      (code.system hcode) :=
  Tile.Construction.Seed.TraceCommitBinds.paperOneStepCommitSound_of_completeRowBinds
    (program := Tile.Construction.Seed.CompilerC7.compile P code)
        (Tile.Construction.Seed.CompilerC7.readers P code)
    (Tile.Construction.Seed.CompilerC7.decoderValid P code)
        Tile.Construction.Encoding.GridLayout.slice (simulator P code)
    (compile_decoder P code) hcode htemp h

end Tile.Construction.Seed.CompiledCommitSoundness

namespace Tile.Construction.Seed.CompiledCommitSoundness
#print axioms simulator
#print axioms representation
#print axioms PaperCompleteRowBinds
#print axioms paperOneStepCommitSound_of_residual
end Tile.Construction.Seed.CompiledCommitSoundness
