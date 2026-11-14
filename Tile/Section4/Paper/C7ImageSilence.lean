/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Paper.C7RaceFactorization
import Tile.Section4.K7.BlockLocality

/-!
# Keeping the represented image still while the tiles move

The parent-output obligation isolated in `C7RaceFactorization` has one field
that is not about geometry at all: the run that writes a parent's output must
leave the represented target image exactly where it was.  That is a statement
about a whole finite production, and proving it directly for each construction
would be hopeless.  This file reduces it, once and for all, to a local check on
a single placement.

Three layers.

* The compiled representation *is* the trace decoder, so if every sampled block
  reads the same trace before and after, the represented image is unchanged.
* One placement can only disturb its own block: every target coordinate whose
  embedded block is not the placement's owner block reads exactly what it read
  before.  So the check on a placement is local to one block.
* An induction along a finite production, carried by any invariant closed under
  locally silent steps, lifts the local check to the whole run.

What is left after this is the inventory question: which placements are locally
silent.  That is where a platform's own tile families enter, and nothing here
assumes anything about them.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Paper
namespace C7ImageSilence

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Section4.Paper.TraceDecoder

variable (P : PlatformSpec) (code : CanonicalTargetCode 2)

/-! ## 1. Equal trace readings everywhere means an equal image -/

/-- **The image is the trace reading.**  If every sampled block reads the same
trace in two configurations, the two represent the same target assembly. -/
theorem represented_eq_of_traceReadings_eq
    {c d : Configuration (Position 3) (TileType 3 (GluePort P.Label))}
    (htrace : ∀ x : Position 2,
      traceDecode (CompilerC7.readers P code)
          (Blocks.extract (CompilerC7.compile P code).scale d
            (GridLayout.slice.embed x))
        = traceDecode (CompilerC7.readers P code)
          (Blocks.extract (CompilerC7.compile P code).scale c
            (GridLayout.slice.embed x))) :
    (PaperCommitResidual.representation P code).represented GridLayout.slice d
      = (PaperCommitResidual.representation P code).represented
          GridLayout.slice c := by
  funext x
  rw [C7RaceFactorization.representation_eq,
    TraceCommitSound.represented_eq_trace
      (program := CompilerC7.compile P code) (index := P.index) (code := code)
      (R := CompilerC7.readers P code)
      (hrows := PaperCommitResidual.compile_decoder P code)
      (hvalid := CompilerC7.decoderValid P code)
      (slice := GridLayout.slice) (c := d) (x := x),
    TraceCommitSound.represented_eq_trace
      (program := CompilerC7.compile P code) (index := P.index) (code := code)
      (R := CompilerC7.readers P code)
      (hrows := PaperCommitResidual.compile_decoder P code)
      (hvalid := CompilerC7.decoderValid P code)
      (slice := GridLayout.slice) (c := c) (x := x)]
  exact congrArg (fun z => z.map (decodedTile code)) (htrace x)

/-! ## 2. A placement is only ever heard by its own block -/

/-- **Locally silent at a cell.**  The placement of `tile` at `p` does not change
the trace reading of the block `p` belongs to.  Blocks other than that one are
not mentioned, because a placement cannot reach them. -/
def OwnerTraceNeutral
    (c : Configuration (Position 3) (TileType 3 (GluePort P.Label)))
    (p : Position 3) (tile : TileType 3 (GluePort P.Label)) : Prop :=
  ∀ x : Position 2,
    Blocks.blockIndex (CompilerC7.compile P code).scale p
        = GridLayout.slice.embed x →
      traceDecode (CompilerC7.readers P code)
          (Blocks.extract (CompilerC7.compile P code).scale (c.place p tile)
            (GridLayout.slice.embed x))
        = traceDecode (CompilerC7.readers P code)
          (Blocks.extract (CompilerC7.compile P code).scale c
            (GridLayout.slice.embed x))

/-- **One locally silent placement leaves the whole image alone.**  Outside the
placement's own block the reading is untouched by block locality; inside it, the
hypothesis says so. -/
theorem represented_place_eq_of_ownerTraceNeutral
    {c : Configuration (Position 3) (TileType 3 (GluePort P.Label))}
    {p : Position 3} {tile : TileType 3 (GluePort P.Label)}
    (hneutral : OwnerTraceNeutral P code c p tile) :
    (PaperCommitResidual.representation P code).represented GridLayout.slice
        (c.place p tile)
      = (PaperCommitResidual.representation P code).represented
          GridLayout.slice c := by
  refine represented_eq_of_traceReadings_eq P code (fun x => ?_)
  by_cases hblock : Blocks.blockIndex (CompilerC7.compile P code).scale p
      = GridLayout.slice.embed x
  · exact hneutral x hblock
  · exact congrArg _ (Blocks.extract_place_of_blockIndex_ne
      (CompilerC7.compile P code).scale c p tile (GridLayout.slice.embed x)
      hblock)

/-! ## 3. From one placement to a whole run -/

/-- **Carrying the invariant along a run.**  The working form of the induction:
a locally silent run both preserves the image and re-establishes the invariant
at its end, so the two halves can feed each other step by step. -/
theorem represented_eq_and_inv_of_finiteProduces
    (Inv : (PaperCommitResidual.simulator P code).State → Prop)
    (hstep : ∀ (st : (PaperCommitResidual.simulator P code).State)
      (p : Position 3) (t : TileType 3 (GluePort P.Label))
      (h : (PaperCommitResidual.simulator P code).CanAttach st p t),
      Inv st → OwnerTraceNeutral P code st.1 p t ∧
        Inv ((PaperCommitResidual.simulator P code).attachState st p t h))
    {before after : (PaperCommitResidual.simulator P code).State}
    (hinv : Inv before)
    (hprod : (PaperCommitResidual.simulator P code).FiniteProduces before after) :
    ((PaperCommitResidual.representation P code).represented GridLayout.slice
        after.1
      = (PaperCommitResidual.representation P code).represented
          GridLayout.slice before.1) ∧ Inv after := by
  change Relation.ReflTransGen (PaperCommitResidual.simulator P code).OneStep
    before after at hprod
  induction hprod with
  | refl => exact ⟨rfl, hinv⟩
  | @tail middle finish _hprefix hlast ih =>
      obtain ⟨himage, hinvmid⟩ := ih
      obtain ⟨p, t, hattach, hfinish⟩ :=
        ((PaperCommitResidual.simulator P code).oneStep_iff_exists_canAttach
          middle finish).mp hlast
      obtain ⟨hneutral, hnext⟩ := hstep middle p t hattach hinvmid
      subst hfinish
      refine ⟨?_, hnext⟩
      rw [(PaperCommitResidual.simulator P code).attachState_val,
        represented_place_eq_of_ownerTraceNeutral P code hneutral]
      exact himage

/-- **The image is still at the end of a locally silent run.**  The invariant is
arbitrary: any predicate that survives a step and guarantees that step is
locally silent will do, which is how a construction supplies its own phase
information without this file knowing anything about it. -/
theorem represented_eq_of_finiteProduces
    (Inv : (PaperCommitResidual.simulator P code).State → Prop)
    (hstep : ∀ (st : (PaperCommitResidual.simulator P code).State)
      (p : Position 3) (t : TileType 3 (GluePort P.Label))
      (h : (PaperCommitResidual.simulator P code).CanAttach st p t),
      Inv st → OwnerTraceNeutral P code st.1 p t ∧
        Inv ((PaperCommitResidual.simulator P code).attachState st p t h))
    {before after : (PaperCommitResidual.simulator P code).State}
    (hinv : Inv before)
    (hprod : (PaperCommitResidual.simulator P code).FiniteProduces before after) :
    (PaperCommitResidual.representation P code).represented GridLayout.slice
        after.1
      = (PaperCommitResidual.representation P code).represented
          GridLayout.slice before.1 :=
  (represented_eq_and_inv_of_finiteProduces P code Inv hstep hinv hprod).1

end C7ImageSilence
end Paper
end Section4
end Tile
