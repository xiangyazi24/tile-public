/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5NativeApexGeometryReduction
import Tile.Section4.Round3.ProbeRowHistorySeparation
import Tile.Section4.Round3.ProbeLedgerChainSeparation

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

namespace Tile.Section4.Round3.P5ApexWriteSeparation

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Q6serGen PassDriver PassDriverChain PassDriverProbeReset
open ProbeWord ProbeRowFrame ProbeRowLedger ProbeRowsAllCuts
open ProbeRowsRegionalComplete
open ProbeRowReset (pgCells)
open Q6serGen.ProbeLedgerSeparation (resetClassCells)
open ProbeRowHistorySeparation (resetColumn)

/-- Fixed local coordinates only: the rightmost z=0 probe write is the fork,
at y=1. It is deliberately not excluded from the chronology. -/
theorem probe_east_checked (g : Fin 8) :
    (pgCells g).all (fun c => decide
      (c.1 ≤ 31 ∧ (31 ≤ c.1 → c.2.2 = 0 → c.2.1 = 1))) = true := by
  fin_cases g <;> decide +kernel

/-- Fixed reset geometry, keeping the first/middle column distinction.
The middle class is allowed its y=19 write; its strictly west column is used
later. The head has x<=1. Only the tail/first classes need the y<=18 bound. -/
theorem reset_east_checked (p : Parity) (k : Fin 4) :
    (resetClassCells p k).all (fun c => decide
      (c.1 ≤ 32 ∧ (k = 3 → c.1 ≤ 1) ∧
        (k = 0 ∨ k = 1 → 31 ≤ c.1 → c.2.2 = 0 → c.2.1 ≤ 18))) = true := by
  cases p <;> fin_cases k <;> decide +kernel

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
    ProbeRowHistorySeparation.probe_schedule_cell S C M ds i pl hpl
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
    ProbeRowHistorySeparation.reset_schedule_cell S (rowParity i)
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
  have hb := List.all_eq_true.mp (ProbeLedgerChainSeparation.chain_y_checked part.1) c hc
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

open Tile.Section4.U4
open R5IntakeTailConcrete (apexOff)
open R5NativeIntakeSeparation (apexLocal)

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
    (k : Fin 55) (pl : P5LawU.refP5.Placement)
    (hpl : pl ∈ completeSchedule P5LawU.refP5 C M ds) :
    apexLocal C M (val ds) k ≠ pl.position := by
  intro he
  have hx := apexLocal_x_lower C M (val ds) k
  have hz := R5NativeIntakeSeparation.apexLocal_z C M (val ds) k
  rw [he] at hx hz
  have hp := complete_east_y P5LawU.refP5 C M ds hlen hh pl hpl hx hz
  have ha := R5NativeApexGeometryReduction.apexLocal_y_lower C M (val ds) k
  rw [he] at ha
  omega


#print axioms probe_east_checked
#print axioms reset_east_checked
#print axioms complete_east_y
#print axioms complete_off_apex
end Tile.Section4.Round3.P5ApexWriteSeparation

