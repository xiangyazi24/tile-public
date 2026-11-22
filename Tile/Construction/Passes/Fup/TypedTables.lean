/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.TypedFamily
import all Tile.Construction.Passes.Fup.TypedFamily
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section

/-!
# The pass-`0` FUP route tables from the generator

A route table entry is a cell and a stock row.  The cells are the moves of the typed pieces in table
order (`Tile.Construction.Passes.Lift.Lift1J.stationL` for the stations,
`Tile.Construction.Passes.Lift.Lift1RouteJ.TR`, `LoR`, `WR`, `HR` for the route), in the table's
frame.  The row of a tile is its first occurrence in the serial pass (`rowOf`: the generator's
`Stock.index`), i.e. its first index in `Tile.Construction.Passes.Fup.TypedFamily.templates0`, which
is itself built from the same pieces.  So every entry is linked to its template by a lemma
(`rowOf_link`), with no table compared against the stock.

Cost rule: `rowOf` is never evaluated at a concrete tile.  A row numeral a consumer needs is an
offset lemma, proved from the piece positions in a duplicate-free `templates0`, never by evaluation.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)
open Tile.Construction.Passes.Fup.TypedFamily (templates0 templatesP stationTiles routeTiles
    tileBitDep faces)

/-! ## Rows -/

/-- **The row of a typed tile**: its first occurrence in the serial pass. -/
def rowOf (t : PhysicalTile 3 FLab) : ℕ := templates0.findIdx fun r => decide (r = faces t)

theorem rowOf_lt (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    rowOf t < templates0.length :=
  List.findIdx_lt_length_of_exists ⟨faces t, h, decide_eq_true rfl⟩

/-- **The link**: a tile of the pass sits at its row. -/
theorem rowOf_link (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    templates0[rowOf t]? = some (faces t) := by
  have hl := rowOf_lt t h
  unfold rowOf at hl ⊢
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some (of_decide_eq_true (List.findIdx_getElem (w := hl)))

/-! ## The pieces -/

/-- An entry of a typed move: its cell shifted by `dx` in `x`, and its row. -/
def entOf {α : Type} (dx : ℤ) (g : α → FLab) (m : Position 3 × PhysicalTile 3 α) : ℤ × ℤ × ℤ × ℕ :=
  (m.1 0 + dx, m.1 1, m.1 2, rowOf (relabel g m.2))

/-- Station `b` of parity `p`. -/
def stationT (p : Parity) (b : Bool) : List (ℤ × ℤ × ℤ × ℕ) :=
    (stationL p b b).map (entOf 0 (stL p b))

/-- The route's tail (`first`), in its station's frame. -/
def firstT (p : Parity) : List (ℤ × ℤ × ℤ × ℕ) := TR.map (entOf (-31) (rtL p))

/-- A segment: the lower path (`east`: the eastmost one) and the west chain. -/
def segT (p : Parity) (east : Bool) : List (ℤ × ℤ × ℤ × ℕ) :=
  (LoR east ++ WR).map (entOf (-31) (rtL p))

/-- The route's head, in the westmost station's frame. -/
def headT (p : Parity) : List (ℤ × ℤ × ℤ × ℕ) := HR.map (entOf 1 (rtL p))

/-! ## Every piece tile is a template -/

theorem mem_templatesP_station0 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p false false) : faces (relabel (stL p false) m.2) ∈ templatesP p := by
  unfold templatesP stationTiles
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun m => relabel (stL p false) m.2) hm)))

theorem mem_templatesP_route (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈
        templatesP p := by
  unfold templatesP routeTiles
  exact List.mem_map_of_mem (List.mem_append_right _
    (List.mem_map_of_mem (f := fun m => relabel (rtL p) m.2) hm))

/-- Station `1` is station `0` except for its bit-dependent tiles: each of its tiles is
bit-dependent or has the faces of a tile of station `0` (one check per parity over the two
parameter-free stations). -/
def station1B (p : Parity) : Bool :=
  (stationTiles p true).all fun t =>
    tileBitDep t || (stationTiles p false).any fun u => decide (faces u = faces t)

theorem station1B_even : station1B .even = true := by decide +kernel

theorem station1B_odd : station1B .odd = true := by decide +kernel

theorem station1B_all (p : Parity) : station1B p = true := by
  cases p
  · exact station1B_even
  · exact station1B_odd

theorem mem_templatesP_station1 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p true true) : faces (relabel (stL p true) m.2) ∈ templatesP p := by
  have ht : relabel (stL p true) m.2 ∈ stationTiles p true :=
    List.mem_map_of_mem (f := fun m => relabel (stL p true) m.2) hm
  have h := List.all_eq_true.mp (station1B_all p) _ ht
  unfold templatesP
  rcases Bool.or_eq_true_iff.mp h with hb | hc
  · exact List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, hb⟩)))
  · obtain ⟨u, hu, he⟩ := List.any_eq_true.mp hc
    rw [← of_decide_eq_true he]
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hu))

theorem mem_templates0_of {p : Parity} {r : List (Option FLab)} (h : r ∈ templatesP p) : r ∈
    templates0 := by
  unfold templates0
  cases p
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

/-! ## Every table entry is linked to its template -/

theorem stationT_mem (p : Parity) (b : Bool) (m : MoveL)
    (hm : m ∈ stationL p b b) : faces (relabel (stL p b) m.2) ∈ templates0 := by
  cases b
  · exact mem_templates0_of (mem_templatesP_station0 p m hm)
  · exact mem_templates0_of (mem_templatesP_station1 p m hm)

theorem route_mem (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈ templates0 :=
  mem_templates0_of (mem_templatesP_route p m hm)

/-- **The station link**: entry `e` of station `b` is the move `m`, and its row holds `m`'s tile. -/
theorem stationT_link (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b) :
    ∃ m ∈ stationL p b b, e = entOf 0 (stL p b) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (stL p b) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact ⟨m, hm, rfl, rowOf_link _ (stationT_mem p b m hm)⟩

theorem firstT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ firstT p) :
    ∃ m ∈ TR, e = entOf (-31) (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hm)))

theorem segT_link (p : Parity) (east : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ segT p east) :
    ∃ m ∈ LoR east ++ WR, e = entOf (-31) (rtL p) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append] at hm ⊢
  cases east <;> rcases hm with hm | hm <;> simp [hm]

theorem headT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ headT p) :
    ∃ m ∈ HR, e = entOf 1 (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inr hm

end Tile.Construction.Passes.Fup.TypedTables
