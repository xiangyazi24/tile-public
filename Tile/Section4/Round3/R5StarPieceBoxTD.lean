/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarPieceBoxStations
import Tile.Section4.Round3.R5TdnStructJ

/-! # PieceBox for the TDM and TDN stations

`docs/r5-transport-proof.md` §2.2, **PieceBox-TD [OS]**: the two station constructors left
open by `R5StarPieceBoxRoutes` and `R5StarPieceBoxStations`. For the installed outgoing
source pieces

* `tdmStation` (`shiftMoves (columnOrigin L c) (R5StarOutgoingSource.tdmStation pass mode p b)`),
* `tdnStation` (`shiftMoves (columnOrigin L c) (R5TdnStructJ.srcStation pass p b)`),

every move `m ∈ piece.moves j` has `ptOf m.1` in the R1 pass box `stdBox`
(`x ∈ [-3, 32L]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`).

* TDN: `R5TdnStructJ.srcStation_eq` identifies the source station of every pass with the
  context-free local station `stationN p b` (relabelling keeps cells), so one coordinate check
  on each of its four shapes `(p, b)` bounds every pass (`tdnN_cells`).
* TDM: the source station `R5StarOutgoingSource.tdmStation pass mode p b` is a literal
  position list for each of its `3 · 2 · 2 · 2` parameter values; one coordinate check on each
  (`tdm_cells`; the cells are read, not the tile labels). No stock, state or label enumeration.
* The station of column `c < L` is translated by `columnOrigin L c = (32c, 0, 0)`.

Scope (review the source analysis §3): inclusions *piece cell → `stdBox`* only. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Section4.Round3.R5StarPieceBoxTD
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5StarDelayCube (InBox ptOf_translate)
open Tile.Section4.Round3.R5StarOutgoingFrames (ptOf)
open Tile.Section4.Round3.R5StarPieceBoxRoutes (StdBox)
open R5StarOutgoingSource (SourcePiece)

/-- The local cell box of a TD station: one column pitch `[-3, 32]` in `x`, the R1 `y, z` range. -/
def LocalBox (q : Position 3) : Prop :=
  -3 ≤ q 0 ∧ q 0 ≤ 32 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -8 ≤ q 2 ∧ q 2 ≤ 18

/-- **The cells of the four local TDN stations** (`R5TdnStructJ.stationN p b`). -/
theorem tdnN_cells (p b : Bool) :
    ∀ q ∈ (R5TdnStructJ.stationN p b).map Prod.fst,
      -3 ≤ q 0 ∧ q 0 ≤ 32 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -8 ≤ q 2 ∧ q 2 ≤ 18 := by
  cases p <;> cases b <;> decide +kernel

/-- **The cells of the source TDM stations**, every pass, mode, parity and bit. -/
theorem tdm_cells (pass : Fin 3) (mode p b : Bool) :
    ∀ q ∈ (R5StarOutgoingSource.tdmStation pass mode p b).map Prod.fst,
      -3 ≤ q 0 ∧ q 0 ≤ 32 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -8 ≤ q 2 ∧ q 2 ≤ 18 := by
  revert pass; cases mode <;> cases p <;> cases b <;> decide +kernel

/-- Every cell of the positioned TDN source station of pass `pass` lies in `LocalBox`. -/
theorem tdn_src_cell (pass : Fin 12) (p b : Bool) {m : Tile.Section4.U4.TdmStructuralNorth.Move}
    (hm : m ∈ R5TdnStructJ.srcStation pass p b) : LocalBox m.1 := by
  rw [R5TdnStructJ.srcStation_eq] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact tdnN_cells p b x.1 (List.mem_map_of_mem hx)

theorem tdm_src_cell (pass : Fin 3) (mode p b : Bool) {m : Tile.Section4.U4.TdmStructuralNorth.Move}
    (hm : m ∈ R5StarOutgoingSource.tdmStation pass mode p b) : LocalBox m.1 :=
  tdm_cells pass mode p b m.1 (List.mem_map_of_mem hm)

/-- A local station cell translated to column `c < L` lies in `stdBox`. -/
theorem shift_stdBox (L c : ℕ) (hc : c < L) (q : Position 3) (hq : LocalBox q) :
    StdBox L (ptOf (Position.translate (R5StarOutgoingSource.columnOrigin L c) q)) := by
  rw [ptOf_translate, R5StarDispatchCube.columnOrigin_coords _ _ hc]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hq
  have hc' : (c : ℤ) + 1 ≤ L := by exact_mod_cast hc
  simp only [StdBox, InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, ptOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **PieceBox, TDM stations.** -/
theorem tdmStation_box (word : R5StarOutgoingSource.WordVersion) (pass : Fin 3) (mode p : Bool)
    (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdmStation word pass mode p c).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves, R5StarOutgoingSource.shiftMoves, List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact shift_stdBox _ _ c.isLt _ (tdm_src_cell _ _ _ _ hx)

/-- **PieceBox, TDN stations.** -/
theorem tdnStation_box (word : R5StarOutgoingSource.WordVersion) (pass : Fin 12) (p : Bool)
    (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.tdnStation word pass p c).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves, R5StarOutgoingSource.shiftMoves, List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact shift_stdBox _ _ c.isLt _ (tdn_src_cell _ _ _ hx)

end Tile.Section4.Round3.R5StarPieceBoxTD

#print axioms Tile.Section4.Round3.R5StarPieceBoxTD.tdnN_cells
#print axioms Tile.Section4.Round3.R5StarPieceBoxTD.tdm_cells
#print axioms Tile.Section4.Round3.R5StarPieceBoxTD.tdmStation_box
#print axioms Tile.Section4.Round3.R5StarPieceBoxTD.tdnStation_box
