/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.C7RaceFactorization
import Tile.Blocks.BlockLocalityRegression

/-!
# Keeping the represented image still while the tiles move

The parent-output obligation isolated in `Tile.Construction.Seed.C7RaceFactorization` has one field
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

namespace Tile.Construction.Seed.C7ImageSilence

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Seed.TraceDecoder

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-! ## 1. Equal trace readings everywhere means an equal image -/

/-- **The image is the trace reading.**  If every sampled block reads the same
trace in two configurations, the two represent the same target assembly. -/
theorem represented_eq_of_traceReadings_eq
    {c d : Configuration (Position 3) (TileType 3 (GluePort P.Label))}
    (htrace : ∀ x : Position 2,
      traceDecode (Tile.Construction.Seed.CompilerC7.readers P code)
          (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale d
            (Tile.Construction.Encoding.GridLayout.slice.embed x))
        = traceDecode (Tile.Construction.Seed.CompilerC7.readers P code)
          (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale c
            (Tile.Construction.Encoding.GridLayout.slice.embed x))) :
    (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice d
      = (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
          Tile.Construction.Encoding.GridLayout.slice c := by
  funext x
  rw [Tile.Construction.Seed.C7RaceFactorization.representation_eq,
    Tile.Construction.Seed.TraceCommitSound.represented_eq_trace
      (program := Tile.Construction.Seed.CompilerC7.compile P code) (index := P.index)
          (code := code)
      (R := Tile.Construction.Seed.CompilerC7.readers P code)
      (hrows := Tile.Construction.Seed.CompiledCommitSoundness.compile_decoder P code)
      (hvalid := Tile.Construction.Seed.CompilerC7.decoderValid P code)
      (slice := Tile.Construction.Encoding.GridLayout.slice) (c := d) (x := x),
    Tile.Construction.Seed.TraceCommitSound.represented_eq_trace
      (program := Tile.Construction.Seed.CompilerC7.compile P code) (index := P.index)
          (code := code)
      (R := Tile.Construction.Seed.CompilerC7.readers P code)
      (hrows := Tile.Construction.Seed.CompiledCommitSoundness.compile_decoder P code)
      (hvalid := Tile.Construction.Seed.CompilerC7.decoderValid P code)
      (slice := Tile.Construction.Encoding.GridLayout.slice) (c := c) (x := x)]
  exact congrArg (fun z => z.map (decodedTile code)) (htrace x)

/-! ## 2. A placement is only ever heard by its own block -/

/-- **Locally silent at a cell.**  The placement of `tile` at `p` does not change
the trace reading of the block `p` belongs to.  Blocks other than that one are
not mentioned, because a placement cannot reach them. -/
def OwnerTraceNeutral
    (c : Configuration (Position 3) (TileType 3 (GluePort P.Label)))
    (p : Position 3) (tile : TileType 3 (GluePort P.Label)) : Prop :=
  ∀ x : Position 2,
    Blocks.blockIndex (Tile.Construction.Seed.CompilerC7.compile P code).scale p
        = Tile.Construction.Encoding.GridLayout.slice.embed x →
      traceDecode (Tile.Construction.Seed.CompilerC7.readers P code)
          (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale (c.place p tile)
            (Tile.Construction.Encoding.GridLayout.slice.embed x))
        = traceDecode (Tile.Construction.Seed.CompilerC7.readers P code)
          (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale c
            (Tile.Construction.Encoding.GridLayout.slice.embed x))

/-- **One locally silent placement leaves the whole image alone.**  Outside the
placement's own block the reading is untouched by block locality; inside it, the
hypothesis says so. -/
theorem represented_place_eq_of_ownerTraceNeutral
    {c : Configuration (Position 3) (TileType 3 (GluePort P.Label))}
    {p : Position 3} {tile : TileType 3 (GluePort P.Label)}
    (hneutral : OwnerTraceNeutral P code c p tile) :
    (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice
        (c.place p tile)
      = (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
          Tile.Construction.Encoding.GridLayout.slice c := by
  refine represented_eq_of_traceReadings_eq P code (fun x => ?_)
  by_cases hblock : Blocks.blockIndex (Tile.Construction.Seed.CompilerC7.compile P code).scale p
      = Tile.Construction.Encoding.GridLayout.slice.embed x
  · exact hneutral x hblock
  · exact congrArg _ (Blocks.extract_place_of_blockIndex_ne
      (Tile.Construction.Seed.CompilerC7.compile P code).scale c p tile
          (Tile.Construction.Encoding.GridLayout.slice.embed x)
      hblock)

/-! ## 3. From one placement to a whole run -/

/-- **Carrying the invariant along a run.**  The working form of the induction:
a locally silent run both preserves the image and re-establishes the invariant
at its end, so the two halves can feed each other step by step. -/
theorem represented_eq_and_inv_of_finiteProduces
    (Inv : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State → Prop)
    (hstep : ∀ (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State)
      (p : Position 3) (t : TileType 3 (GluePort P.Label))
      (h : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).CanAttach st p t),
      Inv st → OwnerTraceNeutral P code st.1 p t ∧
        Inv ((Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).attachState st p t
            h))
    {before after : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State}
    (hinv : Inv before)
    (hprod : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).FiniteProduces before
        after) :
    ((Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice
        after.1
      = (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
          Tile.Construction.Encoding.GridLayout.slice before.1) ∧ Inv after := by
  change Relation.ReflTransGen (Tile.Construction.Seed.CompiledCommitSoundness.simulator P
      code).OneStep
    before after at hprod
  induction hprod with
  | refl => exact ⟨rfl, hinv⟩
  | @tail middle finish _hprefix hlast ih =>
      obtain ⟨himage, hinvmid⟩ := ih
      obtain ⟨p, t, hattach, hfinish⟩ :=
        ((Tile.Construction.Seed.CompiledCommitSoundness.simulator P
            code).oneStep_iff_exists_canAttach
          middle finish).mp hlast
      obtain ⟨hneutral, hnext⟩ := hstep middle p t hattach hinvmid
      subst hfinish
      refine ⟨?_, hnext⟩
      rw [(Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).attachState_val,
        represented_place_eq_of_ownerTraceNeutral P code hneutral]
      exact himage

/-- **The image is still at the end of a locally silent run.**  The invariant is
arbitrary: any predicate that survives a step and guarantees that step is
locally silent will do, which is how a construction supplies its own phase
information without this file knowing anything about it. -/
theorem represented_eq_of_finiteProduces
    (Inv : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State → Prop)
    (hstep : ∀ (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State)
      (p : Position 3) (t : TileType 3 (GluePort P.Label))
      (h : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).CanAttach st p t),
      Inv st → OwnerTraceNeutral P code st.1 p t ∧
        Inv ((Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).attachState st p t
            h))
    {before after : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State}
    (hinv : Inv before)
    (hprod : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).FiniteProduces before
        after) :
    (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice
        after.1
      = (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
          Tile.Construction.Encoding.GridLayout.slice before.1 :=
  (represented_eq_and_inv_of_finiteProduces P code Inv hstep hinv hprod).1

end Tile.Construction.Seed.C7ImageSilence
