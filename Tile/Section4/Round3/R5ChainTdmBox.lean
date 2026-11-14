/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTdnKPass
public import Tile.Section4.Round3.ScaleR5
public import Tile.Section4.Round3.R5ChainFootprint
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic

@[expose] public section


/-!
# A TDM pass lies in the R1 pass box

TDM is chain 3's mid descent: three `-7` passes (`TDM.1 .. TDM.3`, band
`42 → 21`, `PassDriverTDMGenerated.band_arith`) between stage 2 and the next
DELAY.  In the generator (`lift.lift_pass('tdm', j, mu, ..)`) a TDM pass is the
`TDN.k` pass template with another identity copy driver, key and label set;
`gen_round5_tdm_lean.py` checks, tile for tile and in order (shear bridges
included), that every TDM pass (`j = 1..3`, both modes, both parities, every
word of `1..4` stations) places exactly the cells of `tdmSched` below, built
on the cell templates of `PassDriverTDNKGenerated` (`PassDriverTdnKTables`'s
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
* **`tdm_pass_stdBox`**: every cell lies in `R5ChainFootprint.stdBox n` when
  `L = Lz n`.  Only `z ≤ 18` is slack (the pass reaches `z = 11`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTdmBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.PassDriverTdnKPass (cAt slot slot_zero)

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

theorem sufStations_fst_mem : ∀ (v : List Bool), ∀ t ∈ sufStations v, t.1 ∈ v
  | [], t, h => by simp [sufStations] at h
  | b :: w, t, h => by
      simp only [sufStations, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sufStations_fst_mem w t h)

theorem sufStations_exists : ∀ (v : List Bool), ∀ x ∈ v, ∃ t ∈ sufStations v, t.1 = x
  | [], x, h => by simp at h
  | b :: w, x, h => by
      rcases List.mem_cons.mp h with h | h
      · exact ⟨(b, w.length), by simp [sufStations], h.symm⟩
      · obtain ⟨t, ht, he⟩ := sufStations_exists w x h
        exact ⟨t, by simp only [sufStations]; exact List.mem_cons_of_mem _ ht, he⟩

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
def tdmLocal (w : List Bool) (u : Position 3) (q : Position 3) : ScaleR5.Pt :=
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

theorem stationCells_head : ∀ (p b : Bool),
    (stationCells p b).head? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
  decide +kernel

/-- **The first cell a TDM pass places** is the westmost station's LU. -/
theorem tdmSched_head (p b : Bool) (w : List Bool) (u : Position 3) :
    (tdmSched p b w u).head? = some (cAt u (slot ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) w.length)) := by
  obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp (stationCells_head p b)
  simp [tdmSched, stationPart, sufStations, htl]

/-- **The first LU** goes to `(-1, 1, 1)` in the leg frame. -/
theorem tdmLocal_firstLU (w : List Bool) (u : Position 3) :
    tdmLocal w u (cAt u (slot ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) w.length)) = (-1, 1, 1) := by
  rw [tdmLocal_cAt_slot]; simp

/-- **The last cell a TDM pass places** is the gate `(-1,18,-7)` of the head. -/
theorem tdmSched_getLast (p b : Bool) (w : List Bool) (u : Position 3) :
    (tdmSched p b w u).getLast? =
      some (cAt u (slot ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) w.length)) := by
  have h := headCells_last p
  simp [tdmSched, headPart, List.getLast?_append, List.getLast?_map, h]

/-- The gate goes to `(-1, 18, -7)`. -/
theorem tdmLocal_gate (w : List Bool) (u : Position 3) :
    tdmLocal w u (cAt u (slot ((-1 : ℤ), (18 : ℤ), (-7 : ℤ)) w.length)) = (-1, 18, -7) := by
  rw [tdmLocal_cAt_slot]; simp

/-- **The handoff**: the next pass's LU on the gate's `+z` face (`TDM.(j+1)`'s
launch, DELAY's for `TDM.3`; `PassDriverTDMGenerated.nextPass`) goes to
`(-1, 18, -6) = (0, 17, -7) + (-1, 1, 1)`. -/
theorem tdmLocal_handoff (w : List Bool) (u : Position 3) :
    tdmLocal w u (cAt u (slot ((-1 : ℤ), (18 : ℤ), (-6 : ℤ)) w.length)) = (-1, 18, -6) := by
  rw [tdmLocal_cAt_slot]; simp

/-- The handoff cell is not a head cell (the pass does not place it at slot `n`). -/
theorem handoff_not_head : ∀ (p : Bool), ((-1 : ℤ), (18 : ℤ), (-6 : ℤ)) ∉ headCells p := by
  decide +kernel

/-! ## The `y`/`z` extents of the cell lists -/

/-- The `y`/`z` part of the exact box, on a template cell. -/
def YZ (c : Cell) : Prop := -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 11

instance (c : Cell) : Decidable (YZ c) := by unfold YZ; infer_instance

theorem stationCells_yz : ∀ (p b : Bool), ∀ c ∈ stationCells p b, YZ c := by
  unfold YZ; decide +kernel

theorem prefixCells_yz : ∀ (p : Bool), ∀ c ∈ prefixCells p, YZ c := by
  unfold YZ; decide +kernel

theorem segCells_yz : ∀ (p east : Bool), ∀ c ∈ segCells p east, YZ c := by
  unfold YZ; decide +kernel

theorem headCells_yz : ∀ (p : Bool), ∀ c ∈ headCells p, YZ c := by
  unfold YZ; decide +kernel

/-! ## The exact box -/

/-- The exact box of a TDM pass in its leg frame, `L = w.length + 1`. -/
def ExactBox (w : List Bool) (c : ScaleR5.Pt) : Prop :=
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

/-- **A TDM pass of the R5 word length lies in `R5ChainFootprint.stdBox`** in
its leg frame. -/
theorem tdm_pass_stdBox (n : ℕ) (p b : Bool) (w : List Bool) (u : Position 3)
    (hn : (w.length : ℤ) + 1 = RetentionR5Home.Lz n) :
    ∀ q ∈ tdmSched p b w u, R5ChainFootprint.stdBox n (tdmLocal w u q) := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tdm_pass_box p b w u q hq
  unfold R5ChainFootprint.stdBox
  rw [← hn]
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

/-! ## The bounds are reached -/

theorem head_witnesses : ∀ (p : Bool),
    (∃ c ∈ headCells p, c.1 = -3) ∧ (∃ c ∈ headCells p, c.2.1 = 25) ∧
      (∃ c ∈ headCells p, c.2.2 = -8) ∧ (∃ c ∈ headCells p, c.2.2 = 11) := by
  decide +kernel

theorem prefix_witness : ∀ (p : Bool), ∃ c ∈ prefixCells p, c.1 = 32 := by
  decide +kernel

theorem stationB0_witness : ∀ (p : Bool), ∃ c ∈ stationCells p false, c.2.1 = -1 := by
  decide +kernel

theorem stationB1_y : ∀ (p : Bool), ∀ c ∈ stationCells p true, 1 ≤ c.2.1 := by
  decide +kernel

theorem route_y : ∀ (p : Bool),
    (∀ c ∈ prefixCells p, 1 ≤ c.2.1) ∧ (∀ c ∈ headCells p, 1 ≤ c.2.1) ∧
      (∀ east : Bool, ∀ c ∈ segCells p east, 1 ≤ c.2.1) := by
  decide +kernel

theorem mem_headPart (p b : Bool) (w : List Bool) (u : Position 3) (c : Cell)
    (hc : c ∈ headCells p) : cAt u (slot c w.length) ∈ tdmSched p b w u := by
  simp only [tdmSched, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- `x = -3`, `y = 25`, `z = -8`, `z = 11` are reached (by head cells) for
every word, and `x = 32L` (by a prefix cell). -/
theorem tdm_pass_extent_reached (p b : Bool) (w : List Bool) (u : Position 3) :
    (∃ q ∈ tdmSched p b w u, (tdmLocal w u q).1 = -3) ∧
      (∃ q ∈ tdmSched p b w u, (tdmLocal w u q).1 = 32 * ((w.length : ℤ) + 1)) ∧
      (∃ q ∈ tdmSched p b w u, (tdmLocal w u q).2.1 = 25) ∧
      (∃ q ∈ tdmSched p b w u, (tdmLocal w u q).2.2 = -8) ∧
      (∃ q ∈ tdmSched p b w u, (tdmLocal w u q).2.2 = 11) := by
  obtain ⟨⟨c1, h1, e1⟩, ⟨c2, h2, e2⟩, ⟨c3, h3, e3⟩, ⟨c4, h4, e4⟩⟩ := head_witnesses p
  obtain ⟨c5, h5, e5⟩ := prefix_witness p
  refine ⟨⟨_, mem_headPart p b w u c1 h1, ?_⟩, ⟨cAt u c5, ?_, ?_⟩,
    ⟨_, mem_headPart p b w u c2 h2, ?_⟩, ⟨_, mem_headPart p b w u c3 h3, ?_⟩,
    ⟨_, mem_headPart p b w u c4 h4, ?_⟩⟩
  · rw [tdmLocal_cAt_slot]; simp only; omega
  · simp only [tdmSched, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨c5, h5, rfl⟩)))
  · rw [tdmLocal_cAt]; simp only; omega
  · rw [tdmLocal_cAt_slot]; exact e2
  · rw [tdmLocal_cAt_slot]; exact e3
  · rw [tdmLocal_cAt_slot]; exact e4

/-- `y = -1` is reached when the word has a `0` bit (a `stationB0` cell). -/
theorem tdm_pass_y_lo_reached (p b : Bool) (w : List Bool) (u : Position 3)
    (h0 : false ∈ b :: w) : ∃ q ∈ tdmSched p b w u, (tdmLocal w u q).2.1 = -1 := by
  obtain ⟨t, ht, ht1⟩ := sufStations_exists _ _ h0
  obtain ⟨c, hc, e⟩ := stationB0_witness p
  refine ⟨cAt u (slot c t.2), ?_, ?_⟩
  · simp only [tdmSched, stationPart, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨t, ht, c, by rw [ht1]; exact hc, rfl⟩))
  · rw [tdmLocal_cAt_slot]; exact e

/-- On the all-ones word the pass stays at `y ≥ 1`: `y = -1` is reached only
through a `0` bit. -/
theorem tdm_pass_y_ge_one (p b : Bool) (w : List Bool) (u : Position 3)
    (h1 : ∀ x ∈ b :: w, x = true) : ∀ q ∈ tdmSched p b w u, 1 ≤ (tdmLocal w u q).2.1 := by
  obtain ⟨hpre, hhd, hseg⟩ := route_y p
  intro q hq
  simp only [tdmSched, List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · simp only [stationPart, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨t, ht, c, hc, rfl⟩ := hq
    have htrue := h1 _ (sufStations_fst_mem _ t ht)
    rw [htrue] at hc
    rw [tdmLocal_cAt_slot]; exact stationB1_y p c hc
  · simp only [prefixPart, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    rw [tdmLocal_cAt]; exact hpre c hc
  · simp only [segPart, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨t, _, c, hc, rfl⟩ := hq
    rw [tdmLocal_cAt_slot]; exact hseg _ c hc
  · simp only [headPart, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    rw [tdmLocal_cAt_slot]; exact hhd c hc

end Tile.Section4.Round3.R5ChainTdmBox

#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdm_pass_box
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdm_pass_stdBox
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdmSched_head
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdmLocal_firstLU
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdmSched_getLast
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdmLocal_gate
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdmLocal_handoff
#print axioms Tile.Section4.Round3.R5ChainTdmBox.handoff_not_head
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdm_pass_extent_reached
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdm_pass_y_lo_reached
#print axioms Tile.Section4.Round3.R5ChainTdmBox.tdm_pass_y_ge_one