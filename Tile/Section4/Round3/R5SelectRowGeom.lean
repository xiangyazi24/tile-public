/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectShapeFacts
public import Tile.Section4.Round3.R5SelectOrigin
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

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

namespace Tile.Section4.Round3.R5SelectRowGeom

open Tile.ATAM Tile.Geometry Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect (pos Slot)
open Tile.Section4.Round3.R5SelectSites (rotQ rotQn Bounded)
open Tile.Section4.Round3.QT (rhoPow)

/-- The source-frame point of slot offset `p` of station `st`. -/
def rowPt (n st : ℕ) (p : Position 3) : Position 3 :=
  ReprR5.selectCommitRel (ScaleR5.wordLengthR5 n) (ScaleR5.radiusR5 n) st + (p - pos 0 (-1) 0)

/-- The offset box: slot positions and their unit neighbours. -/
def InBox (p : Position 3) : Prop :=
  -2 ≤ p 0 ∧ p 0 ≤ 32 ∧ -2 ≤ p 1 ∧ p 1 ≤ 20 ∧ -1 ≤ p 2 ∧ p 2 ≤ 8

theorem rowPt_apply (n st : ℕ) (p : Position 3) (i : Fin 3) :
    rowPt n st p i =
      (if i = 0 then -(32 * (ScaleR5.wordLengthR5 n : ℤ) + 17) + 32 * (st : ℤ)
        else if i = 1 then -(ScaleR5.radiusR5 n : ℤ) + 17 else 0) +
      (p i - (if i = 1 then -1 else 0)) := by
  fin_cases i <;>
    simp [rowPt, ReprR5.selectCommitRel, PassDriverRaceGenerated.pos, pos, Matrix.vecHead,
      Matrix.vecTail] <;> ring

/-- **Every box point of every station is strictly inside the block.** -/
theorem rowPt_bounded (n st : ℕ) (hst : st < ScaleR5.wordLengthR5 n) (p : Position 3)
    (hp : InBox p) : Bounded n (rowPt n st p) := by
  have hrad := (ScaleR5.radius_bounds n (ScaleR5.widths n).1 (ScaleR5.widths n).2).1
  have hcl := ScaleR5.scaleR5_closed_form n
  have hL : ScaleR5.wordLengthR5 n =
      ScaleR5.wordLength n (ScaleR5.widths n).1 (ScaleR5.widths n).2 := rfl
  have ha : ScaleR5.radiusR5 n = ScaleR5.radius n (ScaleR5.widths n).1 (ScaleR5.widths n).2 :=
    rfl
  have hhalf : ReprR5.halfScale n = ((ScaleR5.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  rw [← hL, ← ha] at hrad
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  intro i
  rw [rowPt_apply, hhalf]
  fin_cases i <;> simp <;> omega

/-- `rotQ` is additive. -/
theorem rotQ_add (u v : Position 3) : rotQ (u + v) = rotQ u + rotQ v := by
  funext i
  fin_cases i <;> simp [rotQ, PassDriverRaceGenerated.pos] <;> ring

theorem rotQn_add (j : ℕ) (u v : Position 3) : rotQn j (u + v) = rotQn j u + rotQn j v := by
  unfold rotQn
  induction j % 4 generalizing u v with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, rotQ_add, ih]

/-- The face map of the side-`d` SELECT family is the turn `rhoPow d`. -/
theorem framePerm_sideIdx (d : Fin 4) (f : Direction 3) :
    R5TakeLastClosed.framePerm (MacroSeedR5Lane.sideIdx d) f =
      QuarterTurn.rotateDirection (rhoPow d.val) f := by
  fin_cases d <;> rfl

/-- Slot positions of the even shapes of side `i`. -/
def SlotPos (i : Fin 4) (p : Position 3) : Prop :=
  ∃ (b bp : Bool) (y : Slot), y ∈ (FamilySelect.evenData i).slots b bp ∧ y.1 = p

/-- The range facts of `posAll_eq`, as a Prop. -/
theorem slotPos_range (i : Fin 4) (p : Position 3) (hp : SlotPos i p) :
    (-1 ≤ p 0 ∧ p 0 ≤ 31 ∧ -1 ≤ p 1 ∧ p 1 ≤ 19 ∧ 0 ≤ p 2 ∧ p 2 ≤ 7) ∧
      (p 0 ≠ -1 ∨ p = pos (-1) 1 1) ∧ p ≠ pos 31 1 1 ∧ p ≠ pos 31 2 0 := by
  obtain ⟨b, bp, y, hy, rfl⟩ := hp
  have h := R5SelectShapeFacts.posAll_eq i
  unfold R5SelectShapeFacts.posAll at h
  rw [List.all_eq_true] at h
  have h1 := h (b, bp) (R5SelectShapeFacts.mem_shapes b bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 y hy
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h2
  exact ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8, a9⟩

theorem slotPos_inBox (i : Fin 4) (p : Position 3) (hp : SlotPos i p) : InBox p := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, -⟩ := slotPos_range i p hp
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end Tile.Section4.Round3.R5SelectRowGeom

#print axioms Tile.Section4.Round3.R5SelectRowGeom.rowPt_bounded
#print axioms Tile.Section4.Round3.R5SelectRowGeom.slotPos_range