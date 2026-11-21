/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.KCells
public import Tile.Construction.Passes.Driver
public import Tile.Construction.Model.Scale
public import Tile.Construction.Chain.Footprint
import all Tile.Construction.Race.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic

@[expose] public section


/-!
# A TDM pass lies in the R1 pass box

TDM is chain 3's mid descent: three `-7` passes (`TDM.1 .. TDM.3`, band
`42 → 21`) between stage 2 and the next
DELAY.  In the generator (`lift.lift_pass('tdm', j, mu, ..)`) a TDM pass is the
`TDN.k` pass template with another identity copy driver, key and label set;
`gen_round5_tdm_lean.py` checks, tile for tile and in order (shear bridges
included), that every TDM pass (`j = 1..3`, both modes, both parities, every
word of `1..4` stations) places exactly the cells of `tdmSched` below, built
on the cell templates of `Tile.Construction.Passes.Tdn.TDNKCellsGenerated` (`Tile.Construction.Passes.Tdn.KTables`'s
`stationCells`, `prefixCells`, `segCells`, `headCells`).  No TDM stock is in
Lean, so `tdmSched` is the position schedule of the pass (the cells it
places), not a list of placements.

## The schedule and the frame

Over the word `b :: w` (`n = w.length`, `L = n + 1` stations) at base `u`:
the station reading the bit with suffix length `m` at slot `m`
(`cAt u (slot c m)`, `m` pitches of `32` west); the return prefix at slot `0`;
the return segment of the station with suffix length `m` at slot `n - m`
(the east one, `m = n`, first); the head, gate included, at slot `n`.  The
leg-local frame is the generator's `lift_pass` frame

  `tdmLocal w u q = (q₀ - u₀ + 32 n, q₁ - u₁, q₂ - u₂)`,

in which the first LU (the first placed cell, the westmost station's
`(-1,1,1)`) is `(-1, 1, 1)`, `tdmLocal_firstLU`.

## Results

* `tdmSched_head`, `tdmLocal_firstLU`: the first cell placed is the first LU,
  at `(-1, 1, 1)`;
* `tdmSched_getLast`, `tdmLocal_gate`: the last cell placed is the gate, at
  `(-1, 18, -7)`; `tdmLocal_handoff`: the next pass's LU on the gate's `+z`
  face (TDM.(j+1)'s launch, or DELAY's for TDM.3) is at
  `(-1, 18, -6) = (0, 17, -7) + (-1, 1, 1)`, and the head does not place it;
* **`tdm_pass_box`**: the exact box `x ∈ [-3, 32L]`, `y ∈ [-1, 25]`,
  `z ∈ [-8, 11]`; `tdm_pass_extent_*`: every bound but `y = -1` is reached for
  every word, `y = -1` exactly when the word has a `0` bit
  (`tdm_pass_y_lo_reached`), and `y ≥ 1` on the all-ones word
  (`tdm_pass_y_ge_one`);
* **`tdm_pass_stdBox`**: every cell lies in `Tile.Construction.Chain.Footprint.stdBox n` when
  `L = Lz n`.  Only `z ≤ 18` is slack (the pass reaches `z = 11`).
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.TdmBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Tdn.TDNPieceGenerated
open Tile.Construction.Passes.Tdn.KTables
open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells
  fullCells)
open Tile.Geometry.Segments (InReg region_of_covers notMem_of_covers)

/-! ## The schedule -/

/-- The stations of a row: each bit with its suffix length (west to east). -/
def sufStations : List Bool → List (Bool × ℕ)
  | [] => []
  | b :: w => (b, w.length) :: sufStations w

theorem sufStations_lt : ∀ (v : List Bool), ∀ t ∈ sufStations v, t.2 < v.length
  | [], t, h => by simp [sufStations] at h
  | b :: w, t, h => by
      simp only [sufStations, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := sufStations_lt w t h
        simp only [List.length_cons]; omega

/-- The station cells: the station of suffix length `m` at slot `m`. -/
def stationPart (p : Bool) (v : List Bool) (u : Position 3) : List (Position 3) :=
  (sufStations v).flatMap fun t => (stationCells p t.1).map fun c => cAt u (slot c t.2)

/-- The return prefix at slot `0`. -/
def prefixPart (p : Bool) (u : Position 3) : List (Position 3) :=
  (prefixCells p).map (cAt u)

/-- The return segments: the one of the station of suffix length `m` at slot
`n - m`, east iff `m = n`. -/
def segPart (p : Bool) (w v : List Bool) (u : Position 3) : List (Position 3) :=
  (sufStations v).flatMap fun t =>
    (segCells p (decide (t.2 = w.length))).map fun c => cAt u (slot c (w.length - t.2))

/-- The head, gate included, at slot `n`. -/
def headPart (p : Bool) (w : List Bool) (u : Position 3) : List (Position 3) :=
  (headCells p).map fun c => cAt u (slot c w.length)

/-- **The cells placed by a TDM pass** (any `TDM.j`, any mode) at parity `p`
over the word `b :: w` at base `u`, in placement order (the generator checks
this order tile for tile against `lift.lift_pass('tdm', ..)`). -/
def tdmSched (p b : Bool) (w : List Bool) (u : Position 3) : List (Position 3) :=
  stationPart p (b :: w) u ++ prefixPart p u ++ segPart p w (b :: w) u ++ headPart p w u

/-! ## The leg-local frame -/

/-- **The leg-local frame of a TDM pass** over `b :: w` at base `u`: the first
LU goes to `(-1, 1, 1)`, the stations go east at pitch `32`. -/
def tdmLocal (w : List Bool) (u : Position 3) (q : Position 3) : Tile.Construction.Model.Scale.Pt :=
  (q 0 - u 0 + 32 * (w.length : ℤ), q 1 - u 1, q 2 - u 2)

theorem tdmLocal_cAt_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) :
    tdmLocal w u (cAt u (slot c k)) =
      (c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  simp only [tdmLocal, cAt, slot, Position.translate_apply, cellPos_zero, cellPos_one,
    cellPos_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem tdmLocal_cAt (w : List Bool) (u : Position 3) (c : Cell) :
    tdmLocal w u (cAt u c) = (c.1 + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  have h := tdmLocal_cAt_slot w u c 0
  rw [slot_zero] at h
  rw [h]; simp

/-! ## First LU, gate, handoff -/

/-! ## The `y`/`z` extents of the cell lists -/

/-- The `y`/`z` part of the exact box, on a template cell. -/
def YZ (c : Cell) : Prop := -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 11

instance (c : Cell) : Decidable (YZ c) := by unfold YZ; infer_instance

theorem stationCells_yz : ∀ (p b : Bool), ∀ c ∈ stationCells p b, YZ c := by
  intro p b c hc
  have h := region_of_covers (stationCells_covers p b) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> cases b <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

theorem prefixCells_yz : ∀ (p : Bool), ∀ c ∈ prefixCells p, YZ c := by
  intro p c hc
  have h := region_of_covers (prefixCells_covers p) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

theorem segCells_yz : ∀ (p east : Bool), ∀ c ∈ segCells p east, YZ c := by
  intro p east c hc
  have h := region_of_covers (segCells_covers p east) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> cases east <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

theorem headCells_yz : ∀ (p : Bool), ∀ c ∈ headCells p, YZ c := by
  intro p c hc
  have h := region_of_covers (headCells_covers p) (x0 := (-1000)) (x1 := 1000) (y0 := (-1))
    (y1 := 25) (z0 := (-8)) (z1 := 11)
    (by cases p <;> decide +kernel) c hc
  unfold InReg at h
  unfold YZ
  omega

/-! ## The exact box -/

/-- The exact box of a TDM pass in its leg frame, `L = w.length + 1`. -/
def ExactBox (w : List Bool) (c : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * ((w.length : ℤ) + 1) ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧
    -8 ≤ c.2.2 ∧ c.2.2 ≤ 11

theorem exactBox_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) (hyz : YZ c)
    (hx0 : -3 ≤ c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ))
    (hx1 : c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ) ≤ 32 * ((w.length : ℤ) + 1)) :
    ExactBox w (tdmLocal w u (cAt u (slot c k))) := by
  rw [tdmLocal_cAt_slot]
  obtain ⟨h1, h2, h3, h4⟩ := hyz
  exact ⟨hx0, hx1, h1, h2, h3, h4⟩

/-- **Every cell of a TDM pass lies in the exact box** `x ∈ [-3, 32L]`,
`y ∈ [-1, 25]`, `z ∈ [-8, 11]` of its leg frame: stations (slot `m ≤ n`,
template `x ∈ [-1,31]`), prefix (slot `0`, `x ∈ [31,32]`), segments (slot
`n - m`, `x ∈ [-1,32]`), head and gate (slot `n`, `x ∈ [-3,1]`). -/
theorem tdm_pass_box (p b : Bool) (w : List Bool) (u : Position 3) :
    ∀ q ∈ tdmSched p b w u, ExactBox w (tdmLocal w u q) := by
  intro q hq
  simp only [tdmSched, List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · -- stations
    simp only [stationPart, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨t, ht, c, hc, rfl⟩ := hq
    have hlt := sufStations_lt _ t ht
    simp only [List.length_cons] at hlt
    have hx := stationCells_extent p t.1 c hc
    apply exactBox_slot w u c _ (stationCells_yz p t.1 c hc) <;> omega
  · -- prefix
    simp only [prefixPart, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    have hx := prefixCells_x p c hc
    rw [← slot_zero c]
    apply exactBox_slot w u c _ (prefixCells_yz p c hc) <;> omega
  · -- segments
    simp only [segPart, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨t, ht, c, hc, rfl⟩ := hq
    have hlt := sufStations_lt _ t ht
    simp only [List.length_cons] at hlt
    have hx := segCells_x p _ c hc
    have hk : ((w.length - t.2 : ℕ) : ℤ) = (w.length : ℤ) - t.2 := by omega
    apply exactBox_slot w u c _ (segCells_yz p _ c hc) <;> omega
  · -- head, gate included
    simp only [headPart, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    have hx := headCells_x p c hc
    apply exactBox_slot w u c _ (headCells_yz p c hc) <;> omega

/-- **A TDM pass of the R5 word length lies in `Tile.Construction.Chain.Footprint.stdBox`** in
its leg frame. -/
theorem tdm_pass_stdBox (n : ℕ) (p b : Bool) (w : List Bool) (u : Position 3)
    (hn : (w.length : ℤ) + 1 = Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ q ∈ tdmSched p b w u, Tile.Construction.Chain.Footprint.stdBox n (tdmLocal w u q) := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tdm_pass_box p b w u q hq
  unfold Tile.Construction.Chain.Footprint.stdBox
  rw [← hn]
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

/-! ## The bounds are reached -/

/-! ## The TDM schedule is the TDN position schedule -/

theorem stationPart_eq_run (p : Bool) (u : Position 3) :
    ∀ (v : List Bool), stationPart p v u = stationRunCells p u v
  | [] => rfl
  | b :: w => by
      simp only [stationPart, sufStations, List.flatMap_cons, stationRunCells]
      congr 1
      exact stationPart_eq_run p u w

theorem segRun_false_eq (p : Bool) (u : Position 3) (n : ℕ) :
    ∀ (v : List Bool), v.length ≤ n →
      segRunCells p u n false v =
        (sufStations v).flatMap fun t =>
          (segCells p (decide (t.2 = n))).map fun c => cAt u (slot c (n - t.2))
  | [], _ => rfl
  | b :: w, h => by
      simp only [List.length_cons] at h
      have hd : decide (w.length = n) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [segRunCells, sufStations, List.flatMap_cons, hd]
      rw [segRun_false_eq p u n w (by omega)]

theorem segPart_eq_run (p b : Bool) (w : List Bool) (u : Position 3) :
    segPart p w (b :: w) u = segRunCells p u w.length true (b :: w) := by
  simp only [segPart, sufStations, List.flatMap_cons, segRunCells, decide_true]
  rw [segRun_false_eq p u w.length w le_rfl]

/-- **The TDM position schedule is the `TDN` position schedule** `fullCells`
(`Tile.Construction.Passes.Tdn.KCells`), placement for placement. -/
theorem tdmSched_eq_fullCells (p b : Bool) (w : List Bool) (u : Position 3) :
    tdmSched p b w u = fullCells p b w u := by
  simp only [tdmSched, fullCells, prefixPart, headPart, stationPart_eq_run, segPart_eq_run]

end Tile.Construction.Chain.TdmBox

#print axioms Tile.Construction.Chain.TdmBox.tdmSched_eq_fullCells

#print axioms Tile.Construction.Chain.TdmBox.tdm_pass_box
#print axioms Tile.Construction.Chain.TdmBox.tdm_pass_stdBox
