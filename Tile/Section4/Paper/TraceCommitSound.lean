/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Paper.TraceDecoder
import Tile.Simulation.RepresentationCommitSound

/-!
# The commit obligation as the trace readers see it

`Tile.Simulation.RepresentationCommitSound` leaves one obligation for an
arbitrary block representation: a placement that resolves a block from
undecoded to a target tile names a tile attachable there.  The compiled paper
program's representation is a trace table, and `TraceDecoder.decodeBlock_trace`
says that table is extensionally the trace window — the centre owner bound to
that owner's completed selection row.

So for the compiled program the obligation can be stated in the compiler's own
vocabulary, with the anonymous target tile replaced by the two readings that
produce it: `TraceCommitAttachable`.  A block commits exactly when the centre
names an owner and that owner's selection row is complete, and what the
construction has to prove is that the selected candidate attaches beside its
neighbour in the target.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Paper
namespace TraceCommitSound

open Tile.ATAM
open Tile.Simulation
open Tile.Section4.Paper.TraceDecoder

universe v

variable {d targetDim : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode targetDim} {Side : Type}
  {program : ProgramData}

/-- **The commit obligation in the compiler's vocabulary.**  A placement that
gives a block a centre owner together with that owner's completed selection row,
where the block had no complete reading before, selects a candidate that
attaches at that block in every producible target state carrying the
before-image. -/
def TraceCommitAttachable (R : TraceReaders index program.scale code Side)
    (hvalid : program.DecoderValid index code)
    (slice : Blocks.SliceEmbedding targetDim d)
    (simulator : System d Label) (target : System targetDim code.Label) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.OneStepEvent before after →
    simulator.Producible before →
    ∀ (x : Geometry.Position targetDim) (owner : Side)
      (j : Fin code.tiles.length),
      traceDecode R (Blocks.extract program.scale before.1 (slice.embed x))
          = none →
      R.centerOwner (Blocks.extract program.scale after.1 (slice.embed x))
          = some owner →
      R.selectionComplete (Blocks.extract program.scale after.1 (slice.embed x))
          owner = some j →
      ∀ alpha : target.State, target.Producible alpha →
        alpha.1 = (program.representation index code hvalid).represented
            slice before.1 →
          target.CanAttach alpha x (decodedTile code j)

/-- The compiled representation decodes a block exactly as the trace window
does. -/
theorem represented_eq_trace (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    (hvalid : program.DecoderValid index code)
    (slice : Blocks.SliceEmbedding targetDim d)
    (c : Configuration (Geometry.Position d) (TileType d (GluePort Label)))
    (x : Geometry.Position targetDim) :
    (program.representation index code hvalid).represented slice c x =
      (traceDecode R (Blocks.extract program.scale c (slice.embed x))).map
        (decodedTile code) := by
  rw [Blocks.Representation.represented_apply, ProgramData.representation_decode]
  exact decodeBlock_trace R hrows _

/-- **The generic commit obligation follows from the trace one.**  Composing
with `RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable`
gives the paper's one-step commit soundness for the compiled program from a
statement written entirely in centre-owner and selection-row terms. -/
theorem commitAttachable_of_traceCommitAttachable
    (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    (hvalid : program.DecoderValid index code)
    (slice : Blocks.SliceEmbedding targetDim d)
    (simulator : System d Label) (target : System targetDim code.Label)
    (h : TraceCommitAttachable R hvalid slice simulator target) :
    RepresentationCommitSound.CommitAttachable
      (program.representation index code hvalid) slice simulator target := by
  intro before after event hbefore x t hnone hsome alpha halpha hdecode
  rw [represented_eq_trace R hrows hvalid slice before.1 x, Option.map_eq_none_iff]
    at hnone
  rw [represented_eq_trace R hrows hvalid slice after.1 x,
    Option.map_eq_some_iff] at hsome
  obtain ⟨j, hj, hjt⟩ := hsome
  rw [traceDecode, Option.bind_eq_some_iff] at hj
  obtain ⟨owner, howner, hsel⟩ := hj
  rw [← hjt]
  exact h event hbefore x owner j hnone howner hsel alpha halpha hdecode

/-- **Paper one-step commit soundness of the compiled trace program**, from the
trace-level obligation alone. -/
theorem paperOneStepCommitSound_of_traceCommitAttachable
    (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    (hvalid : program.DecoderValid index code)
    (slice : Blocks.SliceEmbedding targetDim d)
    (simulator : System d Label) (target : System targetDim code.Label)
    (h : TraceCommitAttachable R hvalid slice simulator target) :
    Tile.Section4.Paper.Simulation.PaperOneStepCommitSound
      (program.representation index code hvalid) slice simulator target :=
  RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable
    (program.representation index code hvalid) slice simulator target
    (commitAttachable_of_traceCommitAttachable R hrows hvalid slice simulator
      target h)

/-- The block content of `x` in a simulator state.  (Lived in `TraceCommitCases`
until 2026-09-15; moved here so that the commit obligation can be stated without
importing the centre-last/row-last case split.) -/
abbrev blockAt (slice : Blocks.SliceEmbedding targetDim d) (simulator : System d Label)
    (st : simulator.State) (x : Geometry.Position targetDim) :
    Blocks.Content d program.scale (TileType d (GluePort Label)) :=
  Blocks.extract program.scale st.1 (slice.embed x)

end TraceCommitSound
end Paper
end Section4
end Tile

namespace Tile.Section4.Paper.TraceCommitSound
#print axioms TraceCommitAttachable
#print axioms represented_eq_trace
#print axioms commitAttachable_of_traceCommitAttachable
#print axioms paperOneStepCommitSound_of_traceCommitAttachable
end Tile.Section4.Paper.TraceCommitSound
