/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralProbeStation
public import Tile.Section4.U4.Inventory

@[expose] public section


/-!
# Source-role family of PROBE6 station tiles

An index is a parity, semantic countdown state, input bit, and
position in the source-rendered station. Its image identifies repeated physical types without generated
stock row numbers. The String image is the boundary consumed
by the common U4 inventory; its full frozen-stock equality and receiver
classification are separate obligations.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralProbeFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralProbeState
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.Q6StructuralProbeStation

abbrev StationParam := Parity × State × Bool

abbrev StationIndex :=
  Sigma fun sb : StationParam => Fin (stationPiece sb.1 sb.2.1 sb.2.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Label :=
  ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Family Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

/-- Common String labels are applied to the same semantic station indices. -/
def stringFamily : Family String := stationFamily.map physicalSpell

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3)
        (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece p s b ∧ physicalSpell a = t := by
  rw [Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Family.gen_mem_stock stationFamily i) with ⟨p, s, b, q, hmem⟩
    exact ⟨p, s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨p, s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨p, s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

/-- A String receiver in this leaf has an actual semantic station role on the
queried face. The common inventory must still account for other families
sharing that wire. -/
theorem mem_stringFamily_fibre_iff (e : Direction 3) (l : String)
    (t : PhysicalTile 3 String) :
    t ∈ stringFamily.fibre e (some l) ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3)
        (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece p s b ∧
        physicalSpell a = t ∧ physicalSpell a e = some l := by
  constructor
  · intro ht
    obtain ⟨hs, he⟩ := (Family.mem_fibre).mp ht
    obtain ⟨p, s, b, q, a, ha, hta⟩ := (mem_stringFamily_stock_iff t).mp hs
    exact ⟨p, s, b, q, a, ha, hta, by simpa [hta] using he⟩
  · rintro ⟨p, s, b, q, a, ha, rfl, he⟩
    exact (Family.mem_fibre).mpr
      ⟨(mem_stringFamily_stock_iff _).mpr ⟨p, s, b, q, a, ha, rfl⟩, he⟩

end Tile.Section4.Round3.Q6StructuralProbeFamily

#check @Tile.Section4.Round3.Q6StructuralProbeFamily.mem_stationFamily_stock_iff
#check @Tile.Section4.Round3.Q6StructuralProbeFamily.mem_stringFamily_stock_iff
#check @Tile.Section4.Round3.Q6StructuralProbeFamily.mem_stringFamily_fibre_iff
#print axioms Tile.Section4.Round3.Q6StructuralProbeFamily.mem_stationFamily_stock_iff
#print axioms Tile.Section4.Round3.Q6StructuralProbeFamily.mem_stringFamily_stock_iff
#print axioms Tile.Section4.Round3.Q6StructuralProbeFamily.mem_stringFamily_fibre_iff
