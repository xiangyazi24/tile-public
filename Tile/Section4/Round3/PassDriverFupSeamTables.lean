/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupPassTables
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Prelude

@[expose] public section


/-!
# FUP pass-to-pass seam tables (BOARD P11)

Pass `FUP.(j+2)` (state `j + 1`) at the flipped parity sits `(0,17,7)` above
pass `FUP.(j+1)` (the source analysis, verified against the instrumented `fup_replay.py`
trace).  This module holds the finite facts of the seam between them:

* `nextLU j p`: the next pass's first launch `(-1,18,8)` in the westmost
  station frame of this pass (`(-1,1,1) + (0,17,7)`), the tile the head's
  last tile hands off to;
* the next pass's carried blockers are cells this pass places
  (`readGuard_placed`, `exitGuard_placed`, `parent_placed`,
  `headGuard_placed`);
* `seamOK j p`: no cell of this pass's pieces meets a cell of the next pass's
  pieces at pitch offset `d ∈ {-1,0,1}`, except for the piece/offset pairs in
  `exList`, which cannot occur in a real row (`PassDriverFupSeam.role_not_excluded`).
  Checked on keys (`nkey`), like `PassDriverFupPassTables.disjB`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupSeamTables

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteTables
open Tile.Section4.Round3.PassDriverFupPassTables

/-! ## The next pass's launch -/

/-- The next pass's first launch, in the westmost station frame of this
pass: the launch tile of state `j + 1` at the flipped parity. -/
def nextLU (j : Fin 9) (p : Bool) : Entry := (-1, 18, 8, launchRow (j + 1) (!p))

theorem nextLU_cell (j : Fin 9) (p : Bool) : (nextLU j p).cell = (nextLU 0 p).cell := (rfl)

private theorem head_nextLU_nodup_one : ∀ (p : Bool),
    ((headTable 0 p ++ [nextLU 0 p]).map Entry.cell).Nodup := by
  decide +kernel

theorem head_nextLU_nodup : ∀ (j : Fin 9) (p : Bool),
    ((headTable j p ++ [nextLU j p]).map Entry.cell).Nodup := by
  intro j p
  have h := head_nextLU_nodup_one p
  rw [List.map_append, List.map_singleton] at h ⊢
  rw [headTable_cells j p, nextLU_cell j p]
  exact h

/-! ## Translated cells -/

/-- A cell translated by `v`. -/
def shiftV (v : Cell) (c : Cell) : Cell := (c.1 + v.1, c.2.1 + v.2.1, c.2.2 + v.2.2)

/-- No cell of `l` is a cell of `l'` translated by `v` (checked on keys). -/
def disjV (l : List Entry) (v : Cell) (l' : List Entry) : Bool :=
  let ks := l'.map fun e => nkey (shiftV v e.cell)
  l.all fun e => !(ks.contains (nkey e.cell))

theorem disjV_sound {l l' : List Entry} {v : Cell} (h : disjV l v l' = true) :
    ∀ e ∈ l, ∀ e' ∈ l', e.cell ≠ shiftV v e'.cell := by
  intro e he e' he' heq
  have h1 := List.all_eq_true.mp h e he
  have hmem : nkey e.cell ∈ l'.map fun e => nkey (shiftV v e.cell) := by
    rw [heq]
    exact List.mem_map_of_mem he'
  have h2 : (l'.map fun e => nkey (shiftV v e.cell)).contains (nkey e.cell) = true :=
    List.contains_iff_mem.mpr hmem
  have h1' : (!(l'.map fun e => nkey (shiftV v e.cell)).contains (nkey e.cell)) = true := h1
  rw [h2] at h1'
  exact absurd h1' (by decide)

/-! ## Pieces -/

/-- The six piece kinds of a pass. -/
inductive PieceId
  | st0 | st1 | pre | segW | segE | head
  deriving DecidableEq, Repr

/-- The zero-origin table of a piece kind. -/
def pieceOf (j : Fin 9) (p : Bool) : PieceId → List Entry
  | .st0 => stationTable j p false
  | .st1 => stationTable j p true
  | .pre => prefixTable j p
  | .segW => segTable j p false
  | .segE => segTable j p true
  | .head => headTable j p

def allIds : List PieceId := [.st0, .st1, .pre, .segW, .segE, .head]

theorem mem_allIds (a : PieceId) : a ∈ allIds := by cases a <;> decide

/-- The station piece reading bit `b`. -/
def stId (b : Bool) : PieceId := if b then .st1 else .st0

/-- The segment piece, east or not. -/
def segId (east : Bool) : PieceId := if east then .segE else .segW

theorem pieceOf_stId (j : Fin 9) (p b : Bool) : pieceOf j p (stId b) = stationTable j p b := by
  cases b <;> rfl

theorem pieceOf_segId (j : Fin 9) (p east : Bool) :
    pieceOf j p (segId east) = segTable j p east := by
  cases east <;> rfl

/-- `(this piece, next piece, d)` triples at which the cells meet; none of
them occurs in a real row (`d` = this piece's slot minus the next piece's). -/
def exList : List (PieceId × PieceId × ℤ) :=
  [(.head, .segW, -1), (.head, .segE, -1), (.head, .st0, -1), (.head, .st1, -1),
   (.segW, .pre, 0), (.segE, .st0, 1), (.segE, .st1, 1),
   (.st0, .pre, -1), (.st1, .pre, -1), (.st0, .st1, 0), (.st1, .st0, 0)]

/-- **The seam check of pass `j` at parity `p`** against pass `j + 1` at
parity `!p`, `(0,17,7)` above: every non-excluded piece pair is disjoint at
every pitch offset `d ∈ {-1,0,1}`. -/
def seamOK (j : Fin 9) (p : Bool) : Bool :=
  allIds.all fun a => allIds.all fun b => ([-1, 0, 1] : List ℤ).all fun d =>
    decide ((a, b, d) ∈ exList) ||
      disjV (pieceOf j p a) (32 * d, 17, 7) (pieceOf (j + 1) (!p) b)

theorem seamOK_sound {j : Fin 9} {p : Bool} (h : seamOK j p = true) (a b : PieceId) (d : ℤ)
    (hd : d = -1 ∨ d = 0 ∨ d = 1) (hx : (a, b, d) ∉ exList) :
    ∀ e ∈ pieceOf j p a, ∀ e' ∈ pieceOf (j + 1) (!p) b, e.cell ≠ shiftV (32 * d, 17, 7) e'.cell := by
  have ha := List.all_eq_true.mp h a (mem_allIds a)
  have hb := List.all_eq_true.mp ha b (mem_allIds b)
  have hdm : d ∈ ([-1, 0, 1] : List ℤ) := by rcases hd with rfl | rfl | rfl <;> decide
  have hc := List.all_eq_true.mp hb d hdm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | hc
  · exact absurd hc hx
  · exact disjV_sound hc

/-! ## The next pass's blockers are cells of this pass -/

private theorem readGuard_placed_one : ∀ (p b : Bool),
    ∃ e ∈ stationTable 0 p b, e.cell = shiftV (0, 17, 7) (readGuardCell b) := by
  decide +kernel

theorem readGuard_placed : ∀ (j : Fin 9) (p b : Bool),
    ∃ e ∈ stationTable j p b, e.cell = shiftV (0, 17, 7) (readGuardCell b) := by
  intro j p b
  rw [stationTable_shift j p b]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) (readGuardCell b))
    (readGuard_placed_one p b)

private theorem exitGuard_placed_one : ∀ (p final : Bool),
    ∃ e ∈ segTable 0 p final, e.cell = shiftV (0, 17, 7) (exitGuardCell final) := by
  decide +kernel

theorem exitGuard_placed : ∀ (j : Fin 9) (p final : Bool),
    ∃ e ∈ segTable j p final, e.cell = shiftV (0, 17, 7) (exitGuardCell final) := by
  intro j p final
  rw [segTable_shift j p final]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) (exitGuardCell final))
    (exitGuard_placed_one p final)

private theorem parent_placed_one : ∀ (p : Bool),
    ∃ e ∈ headTable 0 p, e.cell = ((-1 : ℤ), (18 : ℤ), (7 : ℤ)) := by
  decide +kernel

theorem parent_placed : ∀ (j : Fin 9) (p : Bool),
    ∃ e ∈ headTable j p, e.cell = ((-1 : ℤ), (18 : ℤ), (7 : ℤ)) := by
  intro j p
  rw [headTable_shift j p]
  exact exists_shiftEntries (P := fun c => c = ((-1 : ℤ), (18 : ℤ), (7 : ℤ))) (parent_placed_one p)

private theorem headGuard_placed_one : ∀ (p : Bool),
    ∃ e ∈ headTable 0 p, e.cell = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  decide +kernel

theorem headGuard_placed : ∀ (j : Fin 9) (p : Bool),
    ∃ e ∈ headTable j p, e.cell = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  intro j p
  rw [headTable_shift j p]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)))
    (headGuard_placed_one p)

/-- Every piece of pass `j` is the piece of `FUP.1` with its rows shifted. -/
theorem pieceOf_shift (j : Fin 9) (p : Bool) (a : PieceId) :
    pieceOf j p a = shiftEntries (876 * j.val) (pieceOf 0 p a) := by
  cases a
  · exact stationTable_shift j p false
  · exact stationTable_shift j p true
  · exact prefixTable_shift j p
  · exact segTable_shift j p false
  · exact segTable_shift j p true
  · exact headTable_shift j p

/-! ## Extents -/

theorem pieceOf_x (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro e he
  cases a with
  | st0 => have := stationTable_extent j p false e he; omega
  | st1 => have := stationTable_extent j p true e he; omega
  | pre => have := prefix_x j p e (List.mem_append_left _ he); omega
  | segW => have := segTable_x j p false e he; omega
  | segE => have := segTable_x j p true e he; omega
  | head => have := head_x j p e he; omega

end Tile.Section4.Round3.PassDriverFupSeamTables
