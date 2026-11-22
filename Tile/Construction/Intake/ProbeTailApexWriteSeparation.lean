/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.ApexGeometryReduction
import Tile.Construction.Probe.RowHistorySeparation
import Tile.Construction.Probe.LedgerChainSeparation

/-!
# Actual P5 writes avoid every native apex cell

The proof lifts small fixed template-coordinate facts through the original
completeSchedule recursion. It does not enumerate n, words, schedules, stock
or families, and does not assume an additional geometry condition.

On the plane z=-14 at and east of the terminal fork column, a probe row writes
only at its local y=1. A continuing reset reaches at most local y=18 there.
The potentially colliding middle-column reset cell (31,19,0) is strictly west.
Only rows strictly before the terminal row reset. Thus all these P5 writes
are below terminal-row y+2, where the apex begins. The terminal fork itself
is retained at y+1, exactly as required by the repaired p5N_last theorem.
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailApexWriteSeparation

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset
open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger
open Tile.Construction.Probe.RowsAllCuts
open Tile.Construction.Probe.RowsRegionalComplete
open Tile.Construction.Probe.RowReset (pgCells)
open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)
open Tile.Construction.Probe.RowHistorySeparation (resetColumn)

/-! ### East of the fork column, from the source waypoints -/

/-- A coordinate box with bounds `(x0, x1, y0, y1, z0, z1)`. -/
def InEastBox (r : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (q : ProbePoint) : Prop :=
  r.1 ≤ q.1 ∧ q.1 ≤ r.2.1 ∧ r.2.2.1 ≤ q.2.1 ∧ q.2.1 ≤ r.2.2.2.1 ∧
    r.2.2.2.2.1 ≤ q.2.2 ∧ q.2.2 ≤ r.2.2.2.2.2

instance (r : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (q : ProbePoint) : Decidable (InEastBox r q) := by
  unfold InEastBox
  infer_instance

/-- West of the fork column; at most the fork column and above the floor; at most the fork
column on the row `y = 1`. -/
def eastBoxes : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-100, 30, -100, 100, -100, 100), (-100, 31, -100, 100, 1, 100),
    (-100, 31, 1, 1, -100, 100)]

/-- A box holding two waypoints holds the source segment between them. -/
theorem InEastBox.of_axisSegment {r : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ} {a b q : ProbePoint}
    (ha : InEastBox r a) (hb : InEastBox r b)
    (hq : q ∈ Tile.Construction.Prefix.Guide.axisSegment a b) : InEastBox r q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := Tile.Construction.Prefix.PathGeometry.axisSegment_inBox a
      b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

/-- Each two consecutive source waypoints of a station geometry lie together in one of
`eastBoxes` (at most 31 waypoints per flag triple). -/
theorem probeSegments_east (p b w : Bool) :
    ∀ ab ∈ probeSegments p b w, ∃ r ∈ eastBoxes, InEastBox r ab.1 ∧ InEastBox r ab.2 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- **East of the fork column a station writes only on the row `y = 1` of the floor**: every
cell of a station geometry has `x ≤ 31`, and at `x = 31`, `z = 0` it has `y = 1`. -/
theorem pgeom_east {g : ℕ} {q : Position 3} (hq : q ∈ pgeom g) :
    q 0 ≤ 31 ∧ (31 ≤ q 0 → q 2 = 0 → q 1 = 1) := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨box, hbox, ha, hc⟩ := probeSegments_east p b w (a, c) hac
  have hrb : InEastBox box r := InEastBox.of_axisSegment ha hc hr
  change r.1 ≤ 31 ∧ (31 ≤ r.1 → r.2.2 = 0 → r.2.1 = 1)
  simp only [eastBoxes, List.mem_cons, List.not_mem_nil, or_false] at hbox
  rcases hbox with rfl | rfl | rfl <;> simp only [InEastBox] at hrb <;> omega

/-- Fixed local coordinates only: the rightmost z=0 probe write is the fork,
at y=1. It is deliberately not excluded from the chronology. -/
theorem probe_east_checked (g : Fin 8) :
    (pgCells g).all (fun c => decide
      (c.1 ≤ 31 ∧ (31 ≤ c.1 → c.2.2 = 0 → c.2.1 = 1))) = true :=
  List.all_eq_true.mpr fun c hc => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    exact decide_eq_true (pgeom_east hq)

/-- The lower path of the first column stays at `y ≤ 18` (its waypoints do). -/
theorem lowerFirst_points_y18 :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 18 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

/-- The coordinates of an entry's cell. -/
theorem cell_coords (e : Entry) :
    (Entry.cell e).1 = e.1 ∧ (Entry.cell e).2.1 = e.2.1 ∧ (Entry.cell e).2.2 = e.2.2.1 :=
  ⟨rfl, rfl, rfl⟩

/-- The reset classes, by their source paths: every cell has `x ≤ 32`; the head has `x ≤ 1`;
the tail and the first column have `y ≤ 18` wherever `x ≥ 31`. -/
theorem reset_east_cells (p : Parity) : ∀ k : ℕ, k < 4 → ∀ c ∈ resetClassCells p k,
    c.1 ≤ 32 ∧ (k = 3 → c.1 ≤ 1) ∧ (k = 0 ∨ k = 1 → 31 ≤ c.1 → c.2.2 = 0 → c.2.1 ≤ 18)
  | 0, _, c, hc => by
    change c ∈ (resetTail p).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, c2, -⟩ := cell_coords e
    obtain ⟨-, h2, -, h4, -, -⟩ := resetTail_cells he
    exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
  | 1, _, c, hc => by
    change c ∈ (colT p true).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, c2, -⟩ := cell_coords e
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · have he' : e ∈ resetLowerFirst p := he
        obtain ⟨-, h2, -, h4, -, -⟩ :=
          entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_y18 he'
        dsimp only [resetEntryPt] at h2 h4
        exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
      · obtain ⟨-, h2, -, -, -, -⟩ := resetWest_cells he
        exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
    · obtain ⟨h1, -, -⟩ := resetMfork_cells he
      exact ⟨by omega, fun h => by omega, fun _ _ _ => by omega⟩
  | 2, _, c, hc => by
    change c ∈ (colT p false).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, -, -⟩ := cell_coords e
    obtain ⟨-, h2, -, -, -, -⟩ := Tile.Construction.Probe.ScheduleIdx.colT_cells he
    exact ⟨by omega, fun h => by omega, fun h => by omega⟩
  | 3, _, c, hc => by
    change c ∈ (resetHead p).map Entry.cell at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, -, -⟩ := cell_coords e
    obtain ⟨-, h2, -, -, -, -⟩ := resetHead_cells he
    exact ⟨by omega, fun _ => by omega, fun h => by omega⟩
  | _ + 4, hk, _, _ => absurd hk (by omega)

/-- Fixed reset geometry, keeping the first/middle column distinction.
The middle class is allowed its y=19 write; its strictly west column is used
later. The head has x<=1. Only the tail/first classes need the y<=18 bound. -/
theorem reset_east_checked (p : Parity) (k : Fin 4) :
    (resetClassCells p k).all (fun c => decide
      (c.1 ≤ 32 ∧ (k = 3 → c.1 ≤ 1) ∧
        (k = 0 ∨ k = 1 → 31 ≤ c.1 → c.2.2 = 0 → c.2.1 ≤ 18))) = true :=
  List.all_eq_true.mpr fun c hc => by
    obtain ⟨h1, h2, h3⟩ := reset_east_cells p k k.isLt c hc
    exact decide_eq_true ⟨h1, fun h => h2 (congrArg Fin.val h),
      fun h => h3 (h.imp (congrArg Fin.val) (congrArg Fin.val))⟩

theorem probe_east_y (j : ℕ) (g : Fin 8) (c : Cell) (hc : c ∈ pgCells g)
    (hx : 31 ≤ -32 * (j : ℤ) + c.1) (hz : c.2.2 = 0) :
    c.2.1 = 1 := by
  have hb := List.all_eq_true.mp (probe_east_checked g) c hc
  simp only [decide_eq_true_eq] at hb
  have hj : (0 : ℤ) ≤ j := by positivity
  exact hb.2 (by omega) hz

theorem reset_east_y (p : Parity) (r : ℕ) (k : Fin 4) (a : ℤ)
    (c : Cell) (hc : c ∈ resetClassCells p k) (ha : resetColumn r k a)
    (hx : 31 ≤ 32 * a + c.1) (hz : c.2.2 = 0) :
    c.2.1 ≤ 18 := by
  have hb := List.all_eq_true.mp (reset_east_checked p k) c hc
  simp only [decide_eq_true_eq] at hb
  have ha0 := ha.2.1
  by_cases h2 : k = 2
  · have hneg : a < 0 := ha.2.2.2.1 (congrArg Fin.val h2)
    omega
  · by_cases h3 : k = 3
    · have hx1 := hb.2.1 h3
      omega
    · have hk : k = 0 ∨ k = 1 := by
        have hlt := k.isLt
        have hn2 : k.val ≠ 2 := fun h => h2 (Fin.ext h)
        have hn3 : k.val ≠ 3 := fun h => h3 (Fin.ext h)
        have hn : k.val = 0 ∨ k.val = 1 := by omega
        exact hn.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      exact hb.2.2 hk (by omega) hz

/-- The actual row coordinates at every generation on the existing coupled
word domain. No bound on the number of columns or target size is used. -/
theorem row_coords (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (a : ℤ) (c : Cell) :
    (Position.translate (rowOffset C M ds i) (cp a c)) 0 =
        32 * ((C : ℤ) + 1) + 32 * a + c.1 ∧
      (Position.translate (rowOffset C M ds i) (cp a c)) 1 =
        17 * ((i : ℤ) + 1) + c.2.1 ∧
      (Position.translate (rowOffset C M ds i) (cp a c)) 2 = -14 + c.2.2 := by
  rw [rowOffset_of_coupling C M ds hlen i]
  simp [Position.translate_apply, cp, cellPos, addCell, col, pos, add_assoc]

theorem probe_row_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i)))
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 = 17 * ((i : ℤ) + 1) + 1 := by
  rw [probeWord_eq_cons_tail] at hpl
  obtain ⟨j, _, g, c, hc, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.probe_schedule_cell S C M ds i pl hpl
  have hcoords := row_coords C M ds hlen i (-(j : ℤ)) c
  rw [he, hcoords.1] at hx
  rw [he, hcoords.2.2] at hz
  have hcy := probe_east_y j g c hc (by omega) (by omega)
  rw [he, hcoords.2.1, hcy]

theorem reset_row_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length)
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 ≤ 17 * ((i : ℤ) + 1) + 18 := by
  obtain ⟨pl0, hp0, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨k, a, c, hc, ha, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.reset_schedule_cell S (rowParity i)
      (probeTail ds i).length pl0 hp0
  change 32 * ((C : ℤ) + 1) + 31 ≤
    (Position.translate (rowOffset C M ds i) pl0.position) 0 at hx
  change (Position.translate (rowOffset C M ds i) pl0.position) 2 = -14 at hz
  change (Position.translate (rowOffset C M ds i) pl0.position) 1 ≤ _
  have hcoords := row_coords C M ds hlen i a c
  rw [he, hcoords.1] at hx
  rw [he, hcoords.2.2] at hz
  have hcy := reset_east_y (rowParity i) (probeTail ds i).length k a c hc ha
    (by omega) (by omega)
  rw [he, hcoords.2.1]
  omega

/-- Reuse the existing actual-chain geometry certificate. -/
theorem chain_y (S : System 3 Label) (C M : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (walkMoves C M).map (Move.toPlacement S)) :
    pl.position 1 ≤ 25 := by
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hpl
  have hm : mv.1 ∈ (walkMoves C M).map Prod.fst := List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨part, _, hp⟩ := mem_route hm
  rw [pm_fst] at hp
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hp
  have hb := List.all_eq_true.mp (Tile.Construction.Probe.LedgerChainSeparation.chain_y_checked
      part.1) c hc
  simp only [decide_eq_true_eq] at hb
  change mv.1 1 ≤ 25
  rw [← he]
  simpa only [cp, cellPos_one, addCell, col, zero_add] using hb

/-- Every earlier actual round obeys the terminal east-plane ceiling.
The strict i<h is what excludes the otherwise colliding terminal reset. -/
theorem round_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (i h : ℕ) (hih : i < h)
    (pl : S.Placement) (hpl : pl ∈ roundSchedule S C M ds i)
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 ≤ 17 * ((h : ℤ) + 1) + 1 := by
  rcases List.mem_append.mp hpl with hp | hr
  · have hh := probe_row_east_y S C M ds hlen i pl hp hx hz
    have hi : (i : ℤ) < h := by exact_mod_cast hih
    omega
  · have hh := reset_row_east_y S C M ds hlen i pl hr hx hz
    have hi : (i : ℤ) < h := by exact_mod_cast hih
    omega

theorem entry_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (h : ℕ) (hh : 1 ≤ h) :
    ∀ (i : ℕ), i ≤ h → ∀ pl ∈ entrySchedule S C M ds i,
      32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0 →
      pl.position 2 = -14 →
      pl.position 1 ≤ 17 * ((h : ℤ) + 1) + 1
  | 0, _, pl, hpl, _, _ => by
      have hb := chain_y S C M pl hpl
      have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
      omega
  | i + 1, hi, pl, hpl, hx, hz => by
      rcases List.mem_append.mp hpl with hp | hr
      · exact entry_east_y S C M ds hlen h hh i (by omega) pl hp hx hz
      · exact round_east_y S C M ds hlen i h (by omega) pl hr hx hz

/-- Uniform symbolic bound for the complete, original chronology, including
the terminal fork and excluding only the reset the schedule never executes. -/
theorem complete_east_y (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (hh : 1 ≤ val ds)
    (pl : S.Placement) (hpl : pl ∈ completeSchedule S C M ds)
    (hx : 32 * ((C : ℤ) + 1) + 31 ≤ pl.position 0)
    (hz : pl.position 2 = -14) :
    pl.position 1 ≤ 17 * ((val ds : ℕ) : ℤ) + 18 := by
  rcases List.mem_append.mp hpl with hp | hr
  · have hb := entry_east_y S C M ds hlen (val ds) hh (val ds) le_rfl pl hp hx hz
    omega
  · have hb := probe_row_east_y S C M ds hlen (val ds) pl hr hx hz
    omega

open Tile.Construction.Intake.TailConcrete (apexOff)
open Tile.Construction.Native.IntakeSeparation (apexLocal)

/-- Every apex cell is at or east of the fork column. -/
theorem apexLocal_x_lower (C M h : ℕ) (k : Fin 55) :
    32 * ((C : ℤ) + 1) + 31 ≤ apexLocal C M h k 0 := by
  have hk : (-18 : ℤ) ≤ apexOff k 0 := by
    unfold apexOff
    split_ifs <;> simp <;> omega
  change 32 * ((C : ℤ) + 1) + 31 ≤
    32 * ((C : ℤ) - M) + (apexOff k 0 + (32 * ((M + 1 : ℕ) : ℤ) + 49))
  push_cast
  omega

/-- No apex cell is written by the complete source P5 chronology. -/
theorem complete_off_apex (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (hh : 1 ≤ val ds)
    (k : Fin 55) (pl : Tile.Construction.Native.ProbeTailLawU.refP5.Placement)
    (hpl : pl ∈ completeSchedule Tile.Construction.Native.ProbeTailLawU.refP5 C M ds) :
    apexLocal C M (val ds) k ≠ pl.position := by
  intro he
  have hx := apexLocal_x_lower C M (val ds) k
  have hz := Tile.Construction.Native.IntakeSeparation.apexLocal_z C M (val ds) k
  rw [he] at hx hz
  have hp := complete_east_y Tile.Construction.Native.ProbeTailLawU.refP5 C M ds hlen hh pl hpl hx
      hz
  have ha := Tile.Construction.Native.ApexGeometryReduction.apexLocal_y_lower C M (val ds) k
  rw [he] at ha
  omega


#print axioms probe_east_checked
#print axioms reset_east_checked
#print axioms complete_east_y
#print axioms complete_off_apex
end Tile.Construction.Intake.ProbeTailApexWriteSeparation

