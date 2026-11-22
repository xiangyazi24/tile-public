/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.DropRoute
public import Tile.Construction.FrameZero.Words
public import Tile.Construction.Labels.DRPString

@[expose] public section


/-! The two actual Z10B DROP7 source calls, with occurrence-indexed families.
The generic source-chain theorem supplies total outputs before any family is
formed. Python's minimized B0 start-name correspondence is independent source
regression evidence; the Lean call uses the established oldLaunch constant. -/
set_option autoImplicit false
namespace Tile.Construction.FrameZero.Drop
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.DropSource

/-- The source word-provider origin formula, independently of generated seeds. -/
def sourceOrigin (bits : List Bool) : Int := 2 + 3 * (bits.length : Int)

/-- Total executable output of the actual source writer; the proof removes
its failure case without choosing a list or supplying a default. -/
def writerOutput (bits : List Bool) (ox y : Int) (launch : String) : List TileAt :=
  (writer bits ox y launch).get (by
    obtain ⟨out, h⟩ := writer_some bits ox y launch
    simp [h])

/-- The executable totalization is exactly the successful source call. -/
theorem writer_output_eq (bits : List Bool) (ox y : Int) (launch : String) :
    writer bits ox y launch = some (writerOutput bits ox y launch) := by
  obtain ⟨out, h⟩ := writer_some bits ox y launch
  simp [writerOutput, h]

/-- The old/public source occurrence list. -/
def oldTiles : List TileAt := writerOutput Tile.Construction.FrameZero.Words.oldWord
  (sourceOrigin Tile.Construction.FrameZero.Words.oldWord) 0
      (Tile.Construction.Labels.DRPString.oldLaunch false)

/-- Exact old source call equation; no caller-supplied success assumption. -/
theorem old_writer_eq : writer Tile.Construction.FrameZero.Words.oldWord
    (sourceOrigin Tile.Construction.FrameZero.Words.oldWord) 0
        (Tile.Construction.Labels.DRPString.oldLaunch false) = some oldTiles :=
  writer_output_eq _ _ _ _

/-- The private source call before its outer namespace map. -/
def privateRawTiles : List TileAt := writerOutput Tile.Construction.FrameZero.Words.privateWord
  (sourceOrigin Tile.Construction.FrameZero.Words.privateWord) 0
      Tile.Construction.Labels.DRPString.portLabel

/-- Total private occurrence list, preserving only its designated public launch. -/
def privateTiles : List TileAt :=
  privateRawTiles.map (privateTile Tile.Construction.Labels.DRPString.portLabel)

/-- Occurrences, not deduplicated keys, index the source family. Family.stock
performs the existing physical-face quotient, retaining every source tile. -/
def occurrenceFamily (out : List TileAt) : Tile.Construction.Family.Family String where
  Index := Fin out.length
  gen := fun i => (out[i]).2

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

/-- Old B0 writer family, with its actual old source word and launch. -/
def oldFamily : Tile.Construction.Family.Family String := occurrenceFamily oldTiles

/-- Private Q6SER writer family, with its actual longer source word and launch. -/
def privateFamily : Tile.Construction.Family.Family String := occurrenceFamily privateTiles

/-- Both retained source writers in Z10B. -/
def family : Tile.Construction.Family.Family String := oldFamily.union privateFamily

theorem mem_old_stock (t : PhysicalTile 3 String) :
    t ∈ oldFamily.stock ↔ ∃ q, (q,t) ∈ oldTiles := mem_occurrence_stock _ _

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

#print axioms writer_output_eq
#print axioms old_writer_eq
#print axioms mem_old_stock
#print axioms mem_private_stock
#print axioms family_stock
end Tile.Construction.FrameZero.Drop
