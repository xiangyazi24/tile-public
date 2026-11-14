/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralDropRoute
public import Tile.Section4.U4.Z10BStructuralWords
public import Tile.Section4.U4.DRPString

@[expose] public section


/-! The two actual Z10B DROP7 source calls, with occurrence-indexed families.
The generic source-chain theorem supplies total outputs before any family is
formed. Python's minimized B0 start-name correspondence is independent source
regression evidence; the Lean call uses the established oldLaunch constant. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralDropSource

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
def oldTiles : List TileAt := writerOutput Z10BStructuralWords.oldWord
  (sourceOrigin Z10BStructuralWords.oldWord) 0 (DRPString.oldLaunch false)

/-- Exact old source call equation; no caller-supplied success assumption. -/
theorem old_writer_eq : writer Z10BStructuralWords.oldWord
    (sourceOrigin Z10BStructuralWords.oldWord) 0 (DRPString.oldLaunch false) = some oldTiles :=
  writer_output_eq _ _ _ _

/-- The private source call before its outer namespace map. -/
def privateRawTiles : List TileAt := writerOutput Z10BStructuralWords.privateWord
  (sourceOrigin Z10BStructuralWords.privateWord) 0 DRPString.portLabel

/-- Total private occurrence list, preserving only its designated public launch. -/
def privateTiles : List TileAt :=
  privateRawTiles.map (privateTile DRPString.portLabel)

/-- Symbolic private writer totalization, including the exact outer namespace
map. Keeping bits and launch arbitrary exposes the source equation directly. -/
theorem private_writer_output_eq (bits : List Bool) (ox y : Int) (launch : String) :
    privateWriter bits ox y launch =
      some ((writerOutput bits ox y launch).map (privateTile launch)) := by
  simp [privateWriter, writer_output_eq bits ox y launch]

/-- Exact private source call equation, including the post-shear namespace map. -/
theorem private_writer_eq : privateWriter Z10BStructuralWords.privateWord
    (sourceOrigin Z10BStructuralWords.privateWord) 0 DRPString.portLabel = some privateTiles :=
  private_writer_output_eq _ _ _ _

/-- Occurrences, not deduplicated keys, index the source family. Family.stock
performs the existing physical-face quotient, retaining every source tile. -/
def occurrenceFamily (out : List TileAt) : Family String where
  Index := Fin out.length
  gen := fun i => (out[i]).2

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Family.mem_stock]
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
def oldFamily : Family String := occurrenceFamily oldTiles

/-- Private Q6SER writer family, with its actual longer source word and launch. -/
def privateFamily : Family String := occurrenceFamily privateTiles

/-- Both retained source writers in Z10B. -/
def family : Family String := oldFamily.union privateFamily

theorem mem_old_stock (t : PhysicalTile 3 String) :
    t ∈ oldFamily.stock ↔ ∃ q, (q,t) ∈ oldTiles := mem_occurrence_stock _ _

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Family.stock_union _ _

/-- The one designated public launch survives the private map verbatim. -/
theorem privateTile_preserves_launch (launch : String) (t : TileAt) (e : Direction 3)
    (h : t.2 e = some launch) : (privateTile launch t).2 e = some launch := by
  simp [privateTile, h]

/-- Every other nonblank face receives the private source prefix. -/
theorem privateTile_private_of_ne (launch g : String) (t : TileAt) (e : Direction 3)
    (h : t.2 e = some g) (hne : g ≠ launch) :
    (privateTile launch t).2 e = some ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  simp [privateTile, h, hne]

#print axioms writer_output_eq
#print axioms old_writer_eq
#print axioms private_writer_output_eq
#print axioms private_writer_eq
#print axioms mem_old_stock
#print axioms mem_private_stock
#print axioms family_stock
#print axioms privateTile_preserves_launch
#print axioms privateTile_private_of_ne
end Tile.Section4.U4.Z10BStructuralDrop
