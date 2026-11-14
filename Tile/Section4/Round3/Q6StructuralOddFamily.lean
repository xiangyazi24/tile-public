/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralSpelling
public import Tile.Section4.U4.Inventory

@[expose] public section


/-!
# Source-role family of odd Q6SER station tiles

An index is a semantic reader state, an input bit, and a position in the
source-rendered station. Its image identifies repeated physical types without
using generated stock row numbers. The String image is the boundary consumed
by the common U4 inventory; its full frozen-stock equality and receiver
classification are separate obligations.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralOddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralStation
open Tile.Section4.Round3.Q6StructuralSpelling

abbrev StationParam := State × Bool

abbrev StationIndex :=
  Sigma fun sb : StationParam => Fin (stationPiece true sb.1 sb.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Label :=
  ((stationPiece true i.1.1 i.1.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Family Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3), (q, t) ∈ stationPiece true s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨s, b⟩, i⟩, hi⟩ := Family.mem_stock.mp ht
    change ((stationPiece true s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨s, b, ((stationPiece true s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece true s b)[i.val]'i.isLt ∈ stationPiece true s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece true s b)[i.val]'i.isLt =
        (((stationPiece true s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Family.mem_stock.mpr
    refine ⟨⟨(s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece true s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

/-- Common String labels are applied to the same semantic station indices. -/
def stringFamily : Family String := stationFamily.map physicalSpell

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧ physicalSpell a = t := by
  rw [Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Family.gen_mem_stock stationFamily i) with ⟨s, b, q, hmem⟩
    exact ⟨s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

/-- A String receiver in this leaf has an actual semantic station role on the
queried face. The common inventory must still account for other families
sharing that wire. -/
theorem mem_stringFamily_fibre_iff (e : Direction 3) (l : String)
    (t : PhysicalTile 3 String) :
    t ∈ stringFamily.fibre e (some l) ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧
        physicalSpell a = t ∧ physicalSpell a e = some l := by
  constructor
  · intro ht
    obtain ⟨hs, he⟩ := (Family.mem_fibre).mp ht
    obtain ⟨s, b, q, a, ha, hta⟩ := (mem_stringFamily_stock_iff t).mp hs
    exact ⟨s, b, q, a, ha, hta, by simpa [hta] using he⟩
  · rintro ⟨s, b, q, a, ha, rfl, he⟩
    exact (Family.mem_fibre).mpr
      ⟨(mem_stringFamily_stock_iff _).mpr ⟨s, b, q, a, ha, rfl⟩, he⟩

end Tile.Section4.Round3.Q6StructuralOddFamily

#check @Tile.Section4.Round3.Q6StructuralOddFamily.mem_stationFamily_stock_iff
#check @Tile.Section4.Round3.Q6StructuralOddFamily.mem_stringFamily_stock_iff
#check @Tile.Section4.Round3.Q6StructuralOddFamily.mem_stringFamily_fibre_iff
#print axioms Tile.Section4.Round3.Q6StructuralOddFamily.mem_stationFamily_stock_iff
#print axioms Tile.Section4.Round3.Q6StructuralOddFamily.mem_stringFamily_stock_iff
#print axioms Tile.Section4.Round3.Q6StructuralOddFamily.mem_stringFamily_fibre_iff
