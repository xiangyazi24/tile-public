/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.C7BuildStages
import Tile.Construction.Seed.TraceCommitSound

/-!
# Factoring the parent-output half of the C7 build stage

`Tile/Construction/Seed/Tile.Construction.Seed.C7BuildStages.lean` reduces the build clause of the
top theorem to two propositions about a platform: `raceCompleteness`, which finishes
a decoded parent's output and exposes the facing child's input superside without
changing the represented image, and `selectionCompleteness`, which runs the
child's own computation.  Neither is proved there, and neither follows from the
abstract platform record: the record deliberately leaves the transducer, probe
and selection dynamics to the gadget layer.

What *does* follow from the record, and from the compiler's own geometry, is
everything in `raceCompleteness`'s conclusion except one existence statement.
This file separates the two.  Three facts are generic -- true at every
`PlatformSpec`, provable from the compiler and the block geometry alone:

* every planar direction is the inward direction of exactly one compass side;
* a target cell that the compiled representation already reads is a decoded
  parent, because the representation *is* the trace decoder;
* if the parent block's physical output family is occupied, then the facing
  child block's whole input superside is occupied -- this is the seam law of the
  side frames, the same coordinate computation the seed instance already uses.

The remaining content is packaged as `ParentOutputWitness`: a finite production
of the *one* compiled system that leaves the anchor decoded, leaves the
represented image untouched, and ends with the parent's output family present.
That is the tile-level refinement, and it is what a witness platform has to
supply; nothing in the abstract record can give it.

`launchedFrom_of_parentOutput` then assembles the three generic facts and one
witness into the exact `Tile.Construction.Seed.C7BuildStages.launchedFrom` that `raceCompleteness`
concludes with.  So the parent half of the build stage is now a single named
obligation instead of a compound one.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.C7RaceFactorization

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout
open Tile.Construction.Encoding.TileSetEncoder

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-! ## 1. Every planar direction is one compass side, seen from the child -/

/-- A direction points from a child block to the parent on side `s`. -/
def FacesDirection (e : Direction 2) (s : Side4) : Prop :=
  e = (Side4.dir s).opposite

theorem exists_side_facing (e : Direction 2) : ∃ s : Side4, FacesDirection e s := by
  obtain ⟨axis, sign⟩ := e
  fin_cases axis <;> cases sign <;>
    first
      | exact ⟨.N, rfl⟩
      | exact ⟨.E, rfl⟩
      | exact ⟨.S, rfl⟩
      | exact ⟨.W, rfl⟩

/-- Crossing from the child to the parent and back out along the parent's own
side returns to the child block. -/
theorem parent_step_back (y : Position 2) {e : Direction 2} {s : Side4}
    (hs : FacesDirection e s) :
    Position.translate e.step y + (Side4.dir s).step = y := by
  rw [FacesDirection] at hs
  subst hs
  funext i
  simp [Position.translate_apply, Direction.step_opposite]

/-! ## 2. A represented parent is a decoded parent -/

/-- The compiled paper representation, spelled in the compiler's own vocabulary. -/
theorem representation_eq :
    Tile.Construction.Seed.CompiledCommitSoundness.representation P code
      = (Tile.Construction.Seed.CompilerC7.compile P code).representation P.index code
          (Tile.Construction.Seed.CompilerC7.decoderValid P code) := rfl

/-- **The compiled representation is the trace decoder.**  So a target cell the
representation already reads has a nonempty trace reading, which is exactly what
`Tile.Construction.Seed.C7BuildStages.parentDecoded` asks for.  No dynamics enter. -/
theorem parentDecoded_of_represented
    (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State) (q : Position 2)
    (t : TileType 2 (GluePort code.Label))
    (h : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice st.1 q = some t) :
    Tile.Construction.Seed.C7BuildStages.parentDecoded P code q st := by
  rw [representation_eq, Tile.Construction.Seed.TraceCommitSound.represented_eq_trace
    (program := Tile.Construction.Seed.CompilerC7.compile P code) (index := P.index) (code := code)
    (R := Tile.Construction.Seed.CompilerC7.readers P code)
    (hrows := Tile.Construction.Seed.CompiledCommitSoundness.compile_decoder P code)
    (hvalid := Tile.Construction.Seed.CompilerC7.decoderValid P code)
    (slice := Tile.Construction.Encoding.GridLayout.slice) (c := st.1) (x := q)] at h
  intro hnone
  have h' : Option.map (Tile.Construction.Seed.TraceDecoder.decodedTile code)
      (Tile.Construction.Seed.TraceDecoder.traceDecode (Tile.Construction.Seed.CompilerC7.readers P
          code)
        (Tile.Construction.Seed.C7BuildStages.c7BlockAt P code st q)) = some t := h
  rw [hnone] at h'
  simp at h'

/-! ## 3. The parent's output family is the child's input superside -/

/-- Every entry of side `s`'s physical output row of the block at `b` is
occupied.  This is an endpoint predicate only: it names no producer. -/
def OutputSupersidePresent (b : Position 2) (s : Side4)
    (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State) : Prop :=
  ∀ j : Fin (Tile.Construction.Seed.CompilerC7.nT code),
    st.1 (Tile.Construction.Encoding.GridLayout.absCell (Tile.Construction.Seed.CompilerC7.nT code)
        b
      (Tile.Construction.Encoding.GridLayout.outCell (Tile.Construction.Seed.CompilerC7.nT code) s
          j)) ≠ none

/-- **The parent-output / child-input seam.**  Once the parent block's `outCell`
family is physically present, the compiled block reader sees the whole facing
input superside of the neighbouring block.  This is `neighbour_superside` --
Theorem 3 of the grid layout -- read through the compiler's block extraction; it
is the same route the seed instance
`Tile.Construction.Seed.C7BuildStages.inputSupersidePresent_seed` already takes, with the seed's own
occupancy replaced by the hypothesis. -/
theorem inputSupersidePresent_of_outputSupersidePresent
    (b : Position 2) (s : Side4)
    (st : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State)
    (hout : OutputSupersidePresent P code b s st) :
    Tile.Construction.Seed.C7BuildStages.inputSupersidePresent P code
      (b + (Side4.dir s).step) s.opp st := by
  intro j
  change Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale st.1
      (Tile.Construction.Encoding.GridLayout.slice.embed (b + (Side4.dir s).step))
      (Blocks.offset (Tile.Construction.Seed.CompilerC7.compile P code).scale
        (Tile.Construction.Encoding.GridLayout.sCell (Tile.Construction.Seed.CompilerC7.nT code)
            s.opp j)) ≠ none
  rw [Tile.Construction.Seed.CompilerC7.compile_scale P code]
  rw [Tile.Construction.Seed.CompilerC7.extract_absCell P
      (Tile.Construction.Seed.CompilerC7.nT code) st.1
    (b + (Side4.dir s).step)
    (Tile.Construction.Encoding.GridLayout.sCell (Tile.Construction.Seed.CompilerC7.nT code) s.opp
        j)
    (Tile.Construction.Encoding.GridLayout.block_confined
        (Tile.Construction.Seed.CompilerC7.nT code) s.opp (.word j)).1]
  rw [← Tile.Construction.Encoding.GridLayout.neighbour_superside
      (Tile.Construction.Seed.CompilerC7.nT code) b s j]
  exact hout j

/-! ## 4. What the platform still has to supply -/

/-- **The parent-output obligation, isolated.**  A finite production of the one
compiled system that leaves the anchor decoded, leaves the represented image
exactly where it was, and ends with the parent's output family occupied.

Everything else in `Tile.Construction.Seed.C7BuildStages.raceCompleteness`'s conclusion is the three
generic facts above.  This structure is therefore the whole tile-level content
of the parent half of the build stage, and no field of `PlatformSpec` supplies
it: the record says in its own module documentation that the output dynamics
live in the gadget layer. -/
structure ParentOutputWitness
    (source : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State)
    (parent : Position 2) (e : Direction 2) : Type where
  /-- The parent's outward compass side. -/
  side : Side4
  /-- `e` points from the child to the parent, so it is the side's opposite. -/
  faces : FacesDirection e side
  /-- The state the parent's output run reaches. -/
  finish : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State
  /-- It is reached by finitely many legal attachments of the same system. -/
  produces : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).FiniteProduces source
      finish
  /-- The anchor invariant survives the run. -/
  checkpoint : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).AnchorDecoded
    Tile.Construction.Encoding.GridLayout.slice (Tile.Construction.Seed.CompilerC7.c7Anchor P code)
        finish.1
  /-- And the run is semantically silent: it decodes to the same target state. -/
  image_silent : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
      Tile.Construction.Encoding.GridLayout.slice finish.1
    = (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice source.1
  /-- At the end the parent's output family is present. -/
  output_present : OutputSupersidePresent P code parent side finish

/-! ## 5. The assembly -/

/-- **One witness gives the seam the build stage concludes with.**  The compass
side comes from the witness, the parent's decoding from the representation being
the decoder, and the child's input superside from the seam law. -/
theorem launchedFrom_of_parentOutput
    {source : (Tile.Construction.Seed.CompiledCommitSoundness.simulator P code).State}
    {y : Position 2} {e : Direction 2}
    (W : ParentOutputWitness P code source (Position.translate e.step y) e)
    {neighbourTile : TileType 2 (GluePort code.Label)}
    (hparent : (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice source.1 (Position.translate e.step y)
      = some neighbourTile) :
    Tile.Construction.Seed.C7BuildStages.launchedFrom P code e y W.finish := by
  refine ⟨W.side, W.faces, ?_, ?_⟩
  · refine parentDecoded_of_represented P code W.finish _ neighbourTile ?_
    rw [W.image_silent]
    exact hparent
  · have h := inputSupersidePresent_of_outputSupersidePresent P code
      (Position.translate e.step y) W.side W.finish W.output_present
    rwa [parent_step_back y W.faces] at h

end Tile.Construction.Seed.C7RaceFactorization
