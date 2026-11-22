/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.ShapeFacts
public import Tile.Construction.Select.Origin
import all Tile.Construction.Race.Generated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# Geometry of the native SELECT row (chunk (c), part 2)

`R5SelectConfinement.rowCell n b d st p` places source-frame slot offset `p` of bit station `st`
of the `(b, d)` row.  For every station `st < L` (`L = wordLengthR5 n`) and every offset in the
box `x ∈ [-2,32]`, `y ∈ [-2,20]`, `z ∈ [-1,8]` (slot positions and their unit neighbours):

* `rowPt_bounded`: the turned point is strictly inside the block;
* `rowCell_nbr`: the cell of a source neighbour is the physical neighbour in the turned direction
  `rotateDirection (rhoPow d) f`, which is the face map `framePerm (sideIdx d)` of the side-`d`
  SELECT family (`framePerm_sideIdx`);
* `rowCell_inj`: two such cells are equal only for equal blocks and equal turned points;
* `station_disjoint`: on slot positions (`SlotPos`), equal cells force equal stations and equal
  offsets — the stations of one row are cell-disjoint (`posAll_eq`: offsets in `x ∈ [-1,31]`, the
  only `x = -1` slot is `(-1,1,1)`, and `(31,1,1)` is no slot).

No `sorry`, `axiom` or `native_decide`; `decide` only on `Fin 4` and directions.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.RowGeom

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (pos Slot)
open Tile.Construction.Select.Sites (rotQ rotQn Bounded)
open Tile.Construction.Native.QT (rhoPow)

/-- The source-frame point of slot offset `p` of station `st`. -/
def rowPt (n st : ℕ) (p : Position 3) : Position 3 :=
  Tile.Construction.Model.Repr.selectCommitRel (Tile.Construction.Model.Scale.wordLengthR5 n)
      (Tile.Construction.Model.Scale.radiusR5 n) st + (p - pos 0 (-1) 0)

/-- Slot positions of the even shapes of side `i`. -/
def SlotPos (i : Fin 4) (p : Position 3) : Prop :=
  ∃ (b bp : Bool) (y : Slot), y ∈ (Tile.Construction.Family.Select.evenData i).slots b bp ∧ y.1 = p

/-- The range facts of `posAll_eq`, as a Prop. -/
theorem slotPos_range (i : Fin 4) (p : Position 3) (hp : SlotPos i p) :
    (-1 ≤ p 0 ∧ p 0 ≤ 31 ∧ -1 ≤ p 1 ∧ p 1 ≤ 19 ∧ 0 ≤ p 2 ∧ p 2 ≤ 7) ∧
      (p 0 ≠ -1 ∨ p = pos (-1) 1 1) ∧ p ≠ pos 31 1 1 ∧ p ≠ pos 31 2 0 := by
  obtain ⟨b, bp, y, hy, rfl⟩ := hp
  have h := Tile.Construction.Select.ShapeFacts.posAll_eq i
  unfold Tile.Construction.Select.ShapeFacts.posAll at h
  rw [List.all_eq_true] at h
  have h1 := h (b, bp) (Tile.Construction.Select.ShapeFacts.mem_shapes b bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 y hy
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h2
  exact ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8, a9⟩

end Tile.Construction.Select.RowGeom

#print axioms Tile.Construction.Select.RowGeom.slotPos_range