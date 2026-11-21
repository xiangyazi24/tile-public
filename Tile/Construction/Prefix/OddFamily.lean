/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Spelling
public import Tile.Construction.Family.Inventory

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

namespace Tile.Construction.Prefix.OddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Spelling

abbrev StationParam := State × Bool

abbrev StationIndex :=
  Sigma fun sb : StationParam => Fin (stationPiece true sb.1 sb.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Label :=
  ((stationPiece true i.1.1 i.1.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Tile.Construction.Family.Family Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3), (q, t) ∈ stationPiece true s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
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
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece true s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

/-- Common String labels are applied to the same semantic station indices. -/
def stringFamily : Tile.Construction.Family.Family String := stationFamily.map physicalSpell

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨s, b, q, hmem⟩
    exact ⟨s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

end Tile.Construction.Prefix.OddFamily

#check @Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff
#check @Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
#print axioms Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff
#print axioms Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
