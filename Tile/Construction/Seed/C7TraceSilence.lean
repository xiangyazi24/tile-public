/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.C7ImageSilence

/-!
# Which cells the compiled reader can actually hear

`Tile.Construction.Seed.C7ImageSilence` reduces a run's image silence to a check on one placement,
and leaves the check itself open.  This file settles it, by pinning down the reader's
finite support.

The compiled trace decoder is the composite of the centre reader and the
selection reader, and between them they touch only three families of a block:
the centre cell, the marker cells of the selection rows, and the single
completion cell of each row.  Nothing else in a block — not the input superside,
not the resident encoding, not the ordinary marks, not the identifier bits, not
the body of the selection row, and not the written output — is inspected at all.

So a placement is heard only if it lands on one of those three families.  A
placement anywhere else leaves the whole represented image exactly as it was,
whatever tile it puts down: the tile's own alphabet never enters.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.C7TraceSilence

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout
open Tile.Construction.Encoding.TileSetEncoder
open Tile.Construction.Seed.TraceDecoder

variable (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)

/-! ## 1. The reader's finite support -/

/-- **The cells of block `q` that the compiled reader can inspect.**  Three
families and no more: the centre, the markers, and the row completion cells. -/
def TraceSample (q : Position 2) (p : Position 3) : Prop :=
  p = absCell (Tile.Construction.Seed.CompilerC7.nT code) q
      (centerCell (Tile.Construction.Seed.CompilerC7.nT code)) ∨
  (∃ (s : Side4) (j : Fin (Tile.Construction.Seed.CompilerC7.nT code)),
    p = absCell (Tile.Construction.Seed.CompilerC7.nT code) q
      (markerCell (Tile.Construction.Seed.CompilerC7.nT code) s j)) ∨
  ∃ (hn : 0 < Tile.Construction.Seed.CompilerC7.nT code) (s : Side4),
    p = absCell (Tile.Construction.Seed.CompilerC7.nT code) q
        (Tile.Construction.Seed.CompilerC7.doneCell code hn s)

/-- Reading a marker cell of block `q` off the grid. -/
theorem extract_marker (raw : RawAssembly 3 (GluePort P.Label))
    (q : Position 2) (s : Side4) (j : Fin (Tile.Construction.Seed.CompilerC7.nT code)) :
    Tile.Construction.Seed.CompilerC7.readCell P code
        (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale raw
          (Tile.Construction.Encoding.GridLayout.slice.embed q))
        (markerCell (Tile.Construction.Seed.CompilerC7.nT code) s j)
      = raw (absCell (Tile.Construction.Seed.CompilerC7.nT code) q
          (markerCell (Tile.Construction.Seed.CompilerC7.nT code) s j)) :=
  Tile.Construction.Seed.CompilerC7.extract_absCell P (Tile.Construction.Seed.CompilerC7.nT code)
      raw q _
    (Tile.Construction.Encoding.GridLayout.block_confined
        (Tile.Construction.Seed.CompilerC7.nT code) s (.marker j)).1

/-- Reading a row completion cell of block `q` off the grid. -/
theorem extract_done (raw : RawAssembly 3 (GluePort P.Label))
    (q : Position 2) (hn : 0 < Tile.Construction.Seed.CompilerC7.nT code) (s : Side4) :
    Tile.Construction.Seed.CompilerC7.readCell P code
        (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale raw
          (Tile.Construction.Encoding.GridLayout.slice.embed q))
        (Tile.Construction.Seed.CompilerC7.doneCell code hn s)
      = raw (absCell (Tile.Construction.Seed.CompilerC7.nT code) q
          (Tile.Construction.Seed.CompilerC7.doneCell code hn s)) :=
  Tile.Construction.Seed.CompilerC7.extract_absCell P (Tile.Construction.Seed.CompilerC7.nT code)
      raw q _
    (Tile.Construction.Encoding.GridLayout.block_confined
        (Tile.Construction.Seed.CompilerC7.nT code) s
      (.sel ⟨Tile.Construction.Encoding.GridLayout.entriesPerSide
          (Tile.Construction.Seed.CompilerC7.nT code) - 1, by
        have := Tile.Construction.Seed.CompilerC7.entriesPerSide_pos hn
        omega⟩)).1

/-! ## 2. Sample extensionality -/

/-- **The selection reader sees only markers and completion cells.** -/
theorem selectionComplete_eq_of_samples_eq (c₁ c₂ : Tile.Construction.Seed.CompilerC7.Blk P code)
    (hmark : ∀ (s : Side4) (j : Fin (Tile.Construction.Seed.CompilerC7.nT code)),
      Tile.Construction.Seed.CompilerC7.markAtEntry P code c₁ s j
        = Tile.Construction.Seed.CompilerC7.markAtEntry P code c₂ s j)
    (hdone : ∀ (hn : 0 < Tile.Construction.Seed.CompilerC7.nT code) (s : Side4),
      (Tile.Construction.Seed.CompilerC7.readCell P code c₁
          (Tile.Construction.Seed.CompilerC7.doneCell code hn s)).bind
          (Tile.Construction.Seed.CompilerC7.readDone P)
        = (Tile.Construction.Seed.CompilerC7.readCell P code c₂
            (Tile.Construction.Seed.CompilerC7.doneCell code hn s)).bind
          (Tile.Construction.Seed.CompilerC7.readDone P)) :
    Tile.Construction.Seed.CompilerC7.selectionComplete P code c₁
      = Tile.Construction.Seed.CompilerC7.selectionComplete P code c₂ := by
  funext o
  cases o with
  | seed => rfl
  | side s =>
      simp only [Tile.Construction.Seed.CompilerC7.selectionComplete]
      by_cases hn : 0 < Tile.Construction.Seed.CompilerC7.nT code
      · rw [dif_pos hn, dif_pos hn]
        have hrow : Tile.Construction.Seed.CompilerC7.rowComplete P code hn c₁ s
            ↔ Tile.Construction.Seed.CompilerC7.rowComplete P code hn c₂ s := by
          unfold Tile.Construction.Seed.CompilerC7.rowComplete
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun j => by rw [← hmark s j]; exact h1 j,
              by rw [← hdone hn s]; exact h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun j => by rw [hmark s j]; exact h1 j,
              by rw [hdone hn s]; exact h2⟩
        have htook : Tile.Construction.Seed.CompilerC7.tookIdx P code c₁ s
            = Tile.Construction.Seed.CompilerC7.tookIdx P code c₂ s :=
          List.filter_congr fun j _ => by rw [hmark s j]
        by_cases hr : Tile.Construction.Seed.CompilerC7.rowComplete P code hn c₁ s
        · rw [if_pos hr, if_pos (hrow.mp hr), htook]
        · rw [if_neg hr, if_neg fun hc => hr (hrow.mpr hc)]
      · rw [dif_neg hn, dif_neg hn]

/-- **The trace value sees only the centre, the markers and the completion
cells.** -/
theorem traceDecode_eq_of_samples_eq (c₁ c₂ : Tile.Construction.Seed.CompilerC7.Blk P code)
    (hcenter : Tile.Construction.Seed.CompilerC7.centerOwner P code c₁
      = Tile.Construction.Seed.CompilerC7.centerOwner P code c₂)
    (hmark : ∀ (s : Side4) (j : Fin (Tile.Construction.Seed.CompilerC7.nT code)),
      Tile.Construction.Seed.CompilerC7.markAtEntry P code c₁ s j
        = Tile.Construction.Seed.CompilerC7.markAtEntry P code c₂ s j)
    (hdone : ∀ (hn : 0 < Tile.Construction.Seed.CompilerC7.nT code) (s : Side4),
      (Tile.Construction.Seed.CompilerC7.readCell P code c₁
          (Tile.Construction.Seed.CompilerC7.doneCell code hn s)).bind
          (Tile.Construction.Seed.CompilerC7.readDone P)
        = (Tile.Construction.Seed.CompilerC7.readCell P code c₂
            (Tile.Construction.Seed.CompilerC7.doneCell code hn s)).bind
          (Tile.Construction.Seed.CompilerC7.readDone P)) :
    traceDecode (Tile.Construction.Seed.CompilerC7.readers P code) c₁
      = traceDecode (Tile.Construction.Seed.CompilerC7.readers P code) c₂ := by
  show (Tile.Construction.Seed.CompilerC7.centerOwner P code c₁).bind
      (Tile.Construction.Seed.CompilerC7.selectionComplete P code c₁)
    = (Tile.Construction.Seed.CompilerC7.centerOwner P code c₂).bind
      (Tile.Construction.Seed.CompilerC7.selectionComplete P code c₂)
  rw [hcenter, selectionComplete_eq_of_samples_eq P code c₁ c₂ hmark hdone]

/-! ## 3. A placement off the samples is inaudible -/

/-- **One placement that misses block `q`'s samples leaves its trace alone.**
The tile is unconstrained: the reader cannot see the cell at all, so it cannot
care what was put there. -/
theorem traceDecode_extract_place_of_not_sample
    (raw : RawAssembly 3 (GluePort P.Label))
    (p : Position 3) (tile : Tile.Construction.Platform.Spec.Tile' P) (q : Position 2)
    (havoid : ¬ TraceSample code q p) :
    traceDecode (Tile.Construction.Seed.CompilerC7.readers P code)
        (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale (raw.place p tile)
          (Tile.Construction.Encoding.GridLayout.slice.embed q))
      = traceDecode (Tile.Construction.Seed.CompilerC7.readers P code)
        (Blocks.extract (Tile.Construction.Seed.CompilerC7.compile P code).scale raw
          (Tile.Construction.Encoding.GridLayout.slice.embed q)) := by
  refine traceDecode_eq_of_samples_eq P code _ _ ?_ ?_ ?_
  · rw [Tile.Construction.Seed.CompilerC7.centerOwner_extract,
      Tile.Construction.Seed.CompilerC7.centerOwner_extract,
      Configuration.place_of_ne raw tile (fun h => havoid (Or.inl h.symm))]
  · intro s j
    show (Tile.Construction.Seed.CompilerC7.readCell P code _ _).bind
        (Tile.Construction.Seed.CompilerC7.readMark P)
      = (Tile.Construction.Seed.CompilerC7.readCell P code _ _).bind
          (Tile.Construction.Seed.CompilerC7.readMark P)
    rw [extract_marker, extract_marker,
      Configuration.place_of_ne raw tile
        (fun h => havoid (Or.inr (Or.inl ⟨s, j, h.symm⟩)))]
  · intro hn s
    rw [extract_done, extract_done,
      Configuration.place_of_ne raw tile
        (fun h => havoid (Or.inr (Or.inr ⟨hn, s, h.symm⟩)))]

/-- **A placement off every block's samples leaves the whole image alone.**
No producibility, no validity, no admissibility, no target state, and no
condition on the tile: this is a raw statement about two configurations. -/
theorem represented_place_eq_of_not_sample
    (raw : RawAssembly 3 (GluePort P.Label))
    (p : Position 3) (tile : Tile.Construction.Platform.Spec.Tile' P)
    (havoid : ∀ q : Position 2, ¬ TraceSample code q p) :
    (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice
        (raw.place p tile)
      = (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
          Tile.Construction.Encoding.GridLayout.slice raw :=
  Tile.Construction.Seed.C7ImageSilence.represented_eq_of_traceReadings_eq P code
    (fun q => traceDecode_extract_place_of_not_sample P code raw p tile q
      (havoid q))

/-- The same fact in the shape `Tile.Construction.Seed.C7ImageSilence` consumes. -/
theorem ownerTraceNeutral_of_not_sample
    (raw : RawAssembly 3 (GluePort P.Label))
    (p : Position 3) (tile : Tile.Construction.Platform.Spec.Tile' P)
    (havoid : ∀ q : Position 2, ¬ TraceSample code q p) :
    Tile.Construction.Seed.C7ImageSilence.OwnerTraceNeutral P code raw p tile :=
  fun q _ => traceDecode_extract_place_of_not_sample P code raw p tile q
    (havoid q)

/-! ## 4. A parent's output write is inaudible everywhere -/

private theorem traceDoneCell_inBox (hn : 0 < Tile.Construction.Seed.CompilerC7.nT code)
    (s : Side4) :
    InBox (Tile.Construction.Seed.CompilerC7.nT code) (Tile.Construction.Seed.CompilerC7.doneCell
        code hn s) := by
  let i : Fin (entriesPerSide (Tile.Construction.Seed.CompilerC7.nT code)) :=
    ⟨entriesPerSide (Tile.Construction.Seed.CompilerC7.nT code) - 1, by
      have h := Tile.Construction.Seed.CompilerC7.entriesPerSide_pos hn
      omega⟩
  simpa [Tile.Construction.Seed.CompilerC7.doneCell, selRowCell, i] using
    (block_confined (Tile.Construction.Seed.CompilerC7.nT code) s (.sel i)).1

/-- **A parent's output write is not a sample of any block.**  The written cell
is geometrically the facing child's input word, and the reader never looks at an
input word — so the write is inaudible everywhere at once, and image silence for
the output run costs nothing. -/
theorem outCell_not_traceSample (b : Position 2) (s : Side4)
    (j : Fin (Tile.Construction.Seed.CompilerC7.nT code)) :
    ∀ q : Position 2, ¬ TraceSample code q
      (absCell (Tile.Construction.Seed.CompilerC7.nT code) b
        (outCell (Tile.Construction.Seed.CompilerC7.nT code) s j)) := by
  intro q hsample
  rw [neighbour_superside (n := Tile.Construction.Seed.CompilerC7.nT code) b s j] at hsample
  unfold TraceSample at hsample
  have hwordBox : InBox (Tile.Construction.Seed.CompilerC7.nT code)
      (sCell (Tile.Construction.Seed.CompilerC7.nT code) s.opp j) := by
    simpa [sCell] using (block_confined (Tile.Construction.Seed.CompilerC7.nT code) s.opp
        (.word j)).1
  have hcenterBox : InBox (Tile.Construction.Seed.CompilerC7.nT code)
      (centerCell (Tile.Construction.Seed.CompilerC7.nT code)) :=
    (block_confined (Tile.Construction.Seed.CompilerC7.nT code) s.opp (.word j)).2.1
  by_cases hq : q = b + (Side4.dir s).step
  · rw [hq] at hsample
    have habs_inj : ∀ {u v : Position 3},
        absCell (Tile.Construction.Seed.CompilerC7.nT code) (b + (Side4.dir s).step) u
          = absCell (Tile.Construction.Seed.CompilerC7.nT code) (b + (Side4.dir s).step) v → u =
              v := by
      intro u v h
      exact Position.translate_injective
        (blockOrigin (Tile.Construction.Seed.CompilerC7.nT code) (b + (Side4.dir s).step))
        (by simpa only [absCell] using h)
    rcases hsample with hcenter | hrest
    · exact (center_ne_cell (Tile.Construction.Seed.CompilerC7.nT code) s.opp (.word j))
        (by simpa only [sCell] using (habs_inj hcenter).symm)
    · rcases hrest with hmarker | hdone
      · rcases hmarker with ⟨s', j', hmarker⟩
        have hpair : (s.opp, (Slot.word j : Slot (Tile.Construction.Seed.CompilerC7.nT code)))
            = (s', Slot.marker j') := by
          apply families_disjoint (Tile.Construction.Seed.CompilerC7.nT code)
          simpa only [sCell, markerCell] using habs_inj hmarker
        cases congrArg Prod.snd hpair
      · rcases hdone with ⟨hn, s', hdone⟩
        let i : Fin (entriesPerSide (Tile.Construction.Seed.CompilerC7.nT code)) :=
          ⟨entriesPerSide (Tile.Construction.Seed.CompilerC7.nT code) - 1, by
            have h := Tile.Construction.Seed.CompilerC7.entriesPerSide_pos hn
            omega⟩
        have hpair : (s.opp, (Slot.word j : Slot (Tile.Construction.Seed.CompilerC7.nT code)))
            = (s', Slot.sel i) := by
          apply families_disjoint (Tile.Construction.Seed.CompilerC7.nT code)
          simpa [sCell, Tile.Construction.Seed.CompilerC7.doneCell, selRowCell, i] using
            habs_inj hdone
        cases congrArg Prod.snd hpair
  · have hblock : ∀ {p : Position 3}, InBox (Tile.Construction.Seed.CompilerC7.nT code) p →
        absCell (Tile.Construction.Seed.CompilerC7.nT code) (b + (Side4.dir s).step)
            (sCell (Tile.Construction.Seed.CompilerC7.nT code) s.opp j)
          = absCell (Tile.Construction.Seed.CompilerC7.nT code) q p →
        q = b + (Side4.dir s).step := by
      intro p hp heq
      have hidx := congrArg
        (Blocks.blockIndex (scale (Tile.Construction.Seed.CompilerC7.nT code))) heq
      rw [blockIndex_abs (Tile.Construction.Seed.CompilerC7.nT code) (b + (Side4.dir s).step)
          (sCell (Tile.Construction.Seed.CompilerC7.nT code) s.opp j) hwordBox,
        blockIndex_abs (Tile.Construction.Seed.CompilerC7.nT code) q p hp] at hidx
      exact (Blocks.SliceEmbedding.embed_injective Tile.Construction.Encoding.GridLayout.slice
          hidx).symm
    rcases hsample with hcenter | hrest
    · exact hq (hblock hcenterBox hcenter)
    · rcases hrest with hmarker | hdone
      · rcases hmarker with ⟨s', j', hmarker⟩
        have hmarkerBox : InBox (Tile.Construction.Seed.CompilerC7.nT code)
            (markerCell (Tile.Construction.Seed.CompilerC7.nT code) s' j') := by
          simpa [markerCell] using
            (block_confined (Tile.Construction.Seed.CompilerC7.nT code) s' (.marker j')).1
        exact hq (hblock hmarkerBox hmarker)
      · rcases hdone with ⟨hn, s', hdone⟩
        exact hq (hblock (traceDoneCell_inBox code hn s') hdone)

/-- **The image does not move when a parent writes its output.**  No
producibility, no validity, no target state, and no condition on the tile. -/
theorem represented_place_outCell_eq
    (raw : RawAssembly 3 (GluePort P.Label)) (b : Position 2) (s : Side4)
    (j : Fin (Tile.Construction.Seed.CompilerC7.nT code))
        (tile : Tile.Construction.Platform.Spec.Tile' P) :
    (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
        Tile.Construction.Encoding.GridLayout.slice
        (raw.place (absCell (Tile.Construction.Seed.CompilerC7.nT code) b
          (outCell (Tile.Construction.Seed.CompilerC7.nT code) s j)) tile)
      = (Tile.Construction.Seed.CompiledCommitSoundness.representation P code).represented
          Tile.Construction.Encoding.GridLayout.slice raw :=
  represented_place_eq_of_not_sample P code raw _ tile
    (outCell_not_traceSample code b s j)

/-- The same fact in the shape the image-silence induction consumes. -/
theorem ownerTraceNeutral_outCell
    (raw : RawAssembly 3 (GluePort P.Label)) (b : Position 2) (s : Side4)
    (j : Fin (Tile.Construction.Seed.CompilerC7.nT code))
        (tile : Tile.Construction.Platform.Spec.Tile' P) :
    Tile.Construction.Seed.C7ImageSilence.OwnerTraceNeutral P code raw
      (absCell (Tile.Construction.Seed.CompilerC7.nT code) b
          (outCell (Tile.Construction.Seed.CompilerC7.nT code) s j)) tile :=
  ownerTraceNeutral_of_not_sample P code raw _ tile
    (outCell_not_traceSample code b s j)

end Tile.Construction.Seed.C7TraceSilence
