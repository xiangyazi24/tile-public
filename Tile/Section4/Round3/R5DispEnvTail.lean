/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5AlignApBox
import Tile.Section4.Round3.R5OutWindowGate
import Tile.Section4.Round3.R5ForkSiteNative
import Tile.Section4.U4.DelayStructuralStageGeometry
import Tile.Section4.U4.FanStructuralSegmentSeparation
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

/-!
# The dispatch envelope, tail part: FUP and FAN

Part T of the producer witness (the paper proof is the docstring of `R5DispEnvWitness`).

* **T0** `postWord_length`: `|postWord v| + 1 = L` (the `h4` step of `R5AlignApBox.mW_add_one`
  at pass `n + 1`, the final marks).
* **T1** the bases `u = (-49, -A + 52 + 17n, 0)` and `F = u + 9·(0,17,7)`.
* **T2** FUP: every placement is `ofsAt u l + slot(e, k)` (`l ≤ 8`, `placed_desc`), the piece
  cells `x ∈ [-3, 32]` (`pieceOf_x`), `y ∈ [-1, 25]`, `z ∈ [-1, 18]` (`fup_yz`, literal check),
  `k ≤ ℓ` (`Role`).
* **T3/T4** FAN: stations (template `y ∈ [-1,22]`, `z ∈ [-44,7]`, literal check), release prefix,
  `lowerWestRoute` and the head (literal checks), segments (corner boxes of `lowerCorners` and
  the polyline bound `polyline_yz_bounds`, `segment_x_bounds`).
* **T5** gates: FUP below the gate row; stations by the station fact `x = -1 ∧ z ≤ 0 → y ∈ {-1,3}`
  (literal check); release and lower-west by `x`; segments by `segment_left_boundary`; the head
  by a literal check.

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on fixed literal lists (FUP piece
tables, the FAN station templates, the release / lower-west / head point lists).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Tile.Section4.Round3.R5DispEnvTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.RetentionR5Home (place vec Lz hz)
open Tile.Section4.Round3.ScaleR5 (Pt rot)
open Tile.ATAM.R5Service (Macro)
open Tile.Section4.U4.FanStructuralGuide (axisSegment polyline)

/-! ## 1. Literal checks -/

section Literal

open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupPassTables
open Tile.Section4.Round3.PassDriverFupRouteTables
open Tile.Section4.Round3.PassDriverFupSeamTables

/-- **FUP piece cells: `y ∈ [-1, 25]`, `z ∈ [-1, 18]`** (all passes, parities, kinds). -/
theorem fup_yz (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -1 ≤ e.cell.2.1 ∧ e.cell.2.1 ≤ 25 ∧ -1 ≤ e.cell.2.2 ∧
      e.cell.2.2 ≤ 18 := by
  cases a <;> revert j p <;> decide +kernel

open Tile.Section4.U4.FanStructuralDriver in
/-- The station check of one template (the box and the low-face fact), as a Boolean. -/
def stationOK (p : Bool) (s : Tile.Section4.U4.FanStructuralCore.State) (b : Bool) : Bool :=
  ((fanDriver p).template s b).all fun q =>
    decide ((-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3))

section
-- Default resource options for these declarations (scripts/boundary-check.py policy).

/-! One declaration per control state (by its rank), so that kernel memory is bounded per state:
deciding all 108 templates at once took 14 GB. -/

theorem stationOK_r0 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 0) b = true := by
  decide +kernel

theorem stationOK_r1 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 1) b = true := by
  decide +kernel

theorem stationOK_r2 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 2) b = true := by
  decide +kernel

theorem stationOK_r3 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 3) b = true := by
  decide +kernel

theorem stationOK_r4 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 4) b = true := by
  decide +kernel

theorem stationOK_r5 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 5) b = true := by
  decide +kernel

theorem stationOK_r6 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 6) b = true := by
  decide +kernel

theorem stationOK_r7 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 7) b = true := by
  decide +kernel

theorem stationOK_r8 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 8) b = true := by
  decide +kernel

theorem stationOK_r9 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 9) b = true := by
  decide +kernel

theorem stationOK_r10 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 10) b = true := by
  decide +kernel

theorem stationOK_r11 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 11) b = true := by
  decide +kernel

theorem stationOK_r12 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 12) b = true := by
  decide +kernel

theorem stationOK_r13 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 13) b = true := by
  decide +kernel

theorem stationOK_r14 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 14) b = true := by
  decide +kernel

theorem stationOK_r15 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 15) b = true := by
  decide +kernel

theorem stationOK_r16 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 16) b = true := by
  decide +kernel

theorem stationOK_r17 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 17) b = true := by
  decide +kernel

theorem stationOK_r18 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 18) b = true := by
  decide +kernel

theorem stationOK_r19 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 19) b = true := by
  decide +kernel

theorem stationOK_r20 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 20) b = true := by
  decide +kernel

theorem stationOK_r21 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 21) b = true := by
  decide +kernel

theorem stationOK_r22 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 22) b = true := by
  decide +kernel

theorem stationOK_r23 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 23) b = true := by
  decide +kernel

theorem stationOK_r24 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 24) b = true := by
  decide +kernel

theorem stationOK_r25 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 25) b = true := by
  decide +kernel

theorem stationOK_r26 : ∀ (p b : Bool),
    stationOK p (Tile.Section4.U4.FanStructuralStateCode.stateOfRank 26) b = true := by
  decide +kernel

theorem stationOK_all : ∀ (p : Bool) (s : Tile.Section4.U4.FanStructuralCore.State) (b : Bool),
    stationOK p s b = true := by
  intro p s b
  rw [← Tile.Section4.U4.FanStructuralStateCode.stateOfRank_stateRank s]
  generalize Tile.Section4.U4.FanStructuralCore.stateRank s = k
  fin_cases k
  exacts [stationOK_r0 p b, stationOK_r1 p b, stationOK_r2 p b, stationOK_r3 p b,
    stationOK_r4 p b, stationOK_r5 p b, stationOK_r6 p b, stationOK_r7 p b, stationOK_r8 p b,
    stationOK_r9 p b, stationOK_r10 p b, stationOK_r11 p b, stationOK_r12 p b, stationOK_r13 p b,
    stationOK_r14 p b, stationOK_r15 p b, stationOK_r16 p b, stationOK_r17 p b, stationOK_r18 p b,
    stationOK_r19 p b, stationOK_r20 p b, stationOK_r21 p b, stationOK_r22 p b, stationOK_r23 p b,
    stationOK_r24 p b, stationOK_r25 p b, stationOK_r26 p b]

end

open Tile.Section4.U4.FanStructuralDriver in
/-- **FAN station templates**: `y ∈ [-1, 22]`, `z ∈ [-44, 7]`, and the station fact on the low
`x` face: `x = -1 ∧ z ≤ 0 → y ∈ {-1, 3}`. -/
theorem station_box (p : Bool) (s : Tile.Section4.U4.FanStructuralCore.State) (b : Bool) :
    ∀ q ∈ (fanDriver p).template s b,
      (-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3) := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp (stationOK_all p s b) q hq)

/-- **The release prefix**: `x ∈ [31, 32]`, `y ∈ [2, 8]`, `z ∈ [0, 5]`. -/
theorem release_box : ∀ (p : Bool),
    ∀ m ∈ Tile.Section4.U4.FanStructuralReleaseCut.releasePrefix p,
      31 ≤ m.1 0 ∧ m.1 0 ≤ 32 ∧ 2 ≤ m.1 1 ∧ m.1 1 ≤ 8 ∧ 0 ≤ m.1 2 ∧ m.1 2 ≤ 5 := by
  decide +kernel

/-- **The lower-west route**: `x ∈ [-1, 32]`, `y ∈ [8, 18]`, `z ∈ [-44, 9]`. -/
theorem lowerWest_box : ∀ (p : Bool),
    ∀ m ∈ Tile.Section4.U4.FanStructuralLowerWestRoute.lowerWestRoute p,
      -1 ≤ m.1 0 ∧ m.1 0 ≤ 32 ∧ 8 ≤ m.1 1 ∧ m.1 1 ≤ 18 ∧ -44 ≤ m.1 2 ∧ m.1 2 ≤ 9 := by
  decide +kernel

/-- **The head**: `x ∈ [-3, 1]`, `y ∈ [8, 25]`, `z ∈ [-43, 11]`, and no head cell is a gate. -/
theorem head_box : ∀ j, j < (Tile.Section4.U4.FanStructuralRoute.headPoints (-1)).length →
    (-3 ≤ Tile.Section4.U4.FanStructuralHeadSegments.headPositionNat j 0 ∧
      Tile.Section4.U4.FanStructuralHeadSegments.headPositionNat j 0 ≤ 1 ∧
      8 ≤ Tile.Section4.U4.FanStructuralHeadSegments.headPositionNat j 1 ∧
      Tile.Section4.U4.FanStructuralHeadSegments.headPositionNat j 1 ≤ 25 ∧
      -43 ≤ Tile.Section4.U4.FanStructuralHeadSegments.headPositionNat j 2 ∧
      Tile.Section4.U4.FanStructuralHeadSegments.headPositionNat j 2 ≤ 11) ∧
    ∀ k : Fin 3, Tile.Section4.U4.FanStructuralHeadSegments.headPositionNat j ≠
      Tile.Checker.TreeStock.pos (-1) 18 (-(21 * (k.val : ℤ))) := by
  decide +kernel

end Literal

/-! ## 2. Polylines keep their corners' `y`/`z` box -/

/-- Axis interpolation keeps the third coordinate between its endpoints. -/
theorem axisSegment_z_between (a b q : Tile.Section4.U4.FanStructuralGuide.Pt)
    (hq : q ∈ axisSegment a b) : min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2 := by
  by_cases hx0 : b.1 - a.1 = 0
  · by_cases hy0 : b.2.1 - a.2.1 = 0
    · by_cases hp : 0 < b.2.2 - a.2.2
      · have hlt : a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
            (a.1, a.2.1, a.2.2 + ((i + 1 : Nat) : Int))) := by
          simpa [axisSegment, hx0, hy0, hp, hlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn : i < (b.2.2 - a.2.2).natAbs := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
        simp only
        omega
      · have hz0 : b.2.2 - a.2.2 ≤ 0 := by omega
        have hnlt : ¬ a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun (i : Nat) =>
            (a.1, a.2.1, a.2.2 + (-1 + -(i : Int)))) := by
          simpa [axisSegment, hx0, hy0, hp, hnlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [show b.2.2 - a.2.2 = -(a.2.2 - b.2.2) by ring, Int.natAbs_neg,
          Int.natAbs_of_nonneg (by omega)] at hn'
        simp only
        omega
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
      simpa [axisSegment, hx0] using hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- **A polyline stays in every `y`/`z` box containing its corners.** -/
theorem polyline_yz_bounds (xs : List Tile.Section4.U4.FanStructuralGuide.Pt)
    (ylo yhi zlo zhi : Int) :
    (∀ q ∈ xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi) →
    ∀ q ∈ polyline xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [polyline, List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [polyline, List.mem_cons, List.mem_append, or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hy := Tile.Section4.U4.DelayStructuralStageGeometry.axisSegment_y_between a b q hs
        have hz := axisSegment_z_between a b q hs
        have hyl := le_min ha.1 hb.1
        have hyu := max_le ha.2.1 hb.2.1
        have hzl := le_min ha.2.2.1 hb.2.2.1
        have hzu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

open Tile.Section4.U4.FanStructuralRoute in
/-- **Segment cells: `y ∈ [8, 19]`, `z ∈ [-44, 9]`** (every column). -/
theorem segment_yz (p : Bool) (j : ℕ) (a : PhysicalMove 3 Tile.Section4.U4.FanStructuralCore.Label)
    (ha : a ∈ segmentPiece p false j) :
    8 ≤ a.1 1 ∧ a.1 1 ≤ 19 ∧ -44 ≤ a.1 2 ∧ a.1 2 ≤ 9 := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hlower
      have hc : ∀ r ∈ lowerCorners false (routeColumn j),
          8 ≤ r.2.1 ∧ r.2.1 ≤ 19 ∧ -44 ≤ r.2.2 ∧ r.2.2 ≤ 9 := by
        simp [lowerCorners]
      have hq := polyline_yz_bounds _ 8 19 (-44) 9 hc
        (point (lowerPoints false (routeColumn j)) i) (List.getElem_mem i.isLt)
      simpa [serialPiece, Tile.Checker.TreeStock.pos] using hq
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hwest
      simp [Tile.Checker.TreeStock.pos]
  · simp only [List.mem_singleton] at hfork
    subst a
    simp [Tile.Checker.TreeStock.pos]

/-! ## 3. The FUP stage decomposes into passes -/


/-! ## 4. The bases and the word length -/

section Bases



/-- `ofsAt u l = u + l·(0,17,7)` (coordinates). -/
theorem ofsAt_c (u : Position 3) (l : ℕ) :
    PassDriverFupStage.ofsAt u l 0 = u 0 ∧
      PassDriverFupStage.ofsAt u l 1 = u 1 + 17 * (l : ℤ) ∧
      PassDriverFupStage.ofsAt u l 2 = u 2 + 7 * (l : ℤ) := by
  have h := R5ForkSiteNative.ofsAt_coords u l
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;>
    simp [PassDriverFupSeam.V, PassDriverFUPPieceGenerated.pos] <;> ring

end Bases

end Tile.Section4.Round3.R5DispEnvTail

#print axioms Tile.Section4.Round3.R5DispEnvTail.fup_yz
#print axioms Tile.Section4.Round3.R5DispEnvTail.station_box
#print axioms Tile.Section4.Round3.R5DispEnvTail.release_box
#print axioms Tile.Section4.Round3.R5DispEnvTail.lowerWest_box
#print axioms Tile.Section4.Round3.R5DispEnvTail.head_box
#print axioms Tile.Section4.Round3.R5DispEnvTail.polyline_yz_bounds
#print axioms Tile.Section4.Round3.R5DispEnvTail.segment_yz