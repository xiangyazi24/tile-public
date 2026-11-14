/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5ApexWriteSeparation
import Tile.Section4.Round3.Intake
import Tile.Section4.Round3.FaceLabels
import Tile.Section4.Round3.MigratedCore
import Tile.Section4.Round3.P5NonblankFaces
import Tile.Section4.U4.R5FanOutGateString
import Tile.Section4.Round3.P5ScheduleEntryPieces
import Tile.Section4.Round3.R5P5InTailNative
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false

namespace Tile.Section4.Round3.IntakeOutHeight

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Cell Tile3)
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.ProbeWord (val rowWord probeWord)
open Tile.Section4.Round3.ProbeRowFrame (rowParity probeTail)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.MacroSeedR5Word (seedProbe)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice incoming opp)
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.RetentionR5Home (Leg Lz hz)
open Tile.Section4.Round3.RetentionR5Commit (at_ InCube)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.R5ZoneTable (cellAt)

theorem chainTmpl_z_le (kind : CKind) :
    (chainTmpl kind).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true := by
  cases kind <;> decide +kernel

theorem resetTail_z_le (p : Parity) :
    (resetTail p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true := by
  cases p <;> decide +kernel

theorem resetColumn_z_le (p : Parity) (first : Bool) :
    (colT p first).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true := by
  cases p <;> cases first <;> decide +kernel

theorem resetHead_z_le (p : Parity) :
    (resetHead p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true := by
  cases p <;> decide +kernel

theorem chainRoute_z_le :
    ∀ (parts : List (CKind × ℤ)) (e : IdxEntry),
      e ∈ chainRouteIdx parts → e.1.2.2 ≤ 11
  | [], e, he => by simp [chainRouteIdx] at he
  | part :: parts, e, he => by
      simp only [chainRouteIdx, List.mem_append] at he
      rcases he with he | he
      · simp only [chainPieceIdx, List.mem_map] at he
        obtain ⟨t, ht, rfl⟩ := he
        have hb := List.all_eq_true.mp (chainTmpl_z_le part.1) t ht
        simp only [decide_eq_true_eq] at hb
        simpa only [addKey, col, Entry.cell, zero_add] using hb
      · exact chainRoute_z_le parts e he

theorem resetColumns_z_le (p : Parity) (n : ℕ) (s : Bool)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) : e.1.2.2 ≤ 11 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (resetColumn_z_le p s') u hu
  simp only [decide_eq_true_eq] at hb
  simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem reset_z_le (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) : e.1.2.2 ≤ 11 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_z_le p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [entryIdx, Entry.cell] using hb
  · exact resetColumns_z_le p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_z_le p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem complete_z_le (C M : ℕ) (ds : List Bool) (e : IdxEntry)
    (he : e ∈ completeScheduleIdx C M ds) : e.1.2.2 ≤ 11 := by
  rcases (P5ScheduleEntryPieces.mem_complete C M ds e).mp he with
      hChain | ⟨row, hrow, hProbe⟩ | ⟨row, hrow, hReset⟩
  · exact chainRoute_z_le _ e hChain
  · have hb := probePassIdx_bound (rowParity row) (rowOffsetKey C M ds row)
      pInitial (probeWord (rowWord ds row)) e hProbe
    simp only [rowOffsetKey] at hb
    omega
  · simp only [P5ScheduleEntryPieces.resetAbs, shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := reset_z_le (rowParity row) (probeTail ds row).length u hu
    simp only [addKey, rowOffsetKey]
    omega

theorem schedCell_z_le (C M : ℕ) (ds : List Bool) (q : Key)
    (hq : SchedCell C M ds q) : q.2.2 ≤ 11 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact complete_z_le C M ds e he

theorem rot_height (v : Pt) (side : Fin 4) :
    (rot v side).2.2 = v.2.2 := by
  fin_cases side <;> simp [rot, rot1]

def LegHomeHigh (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt),
    l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) →
      13 ≤ (rot (l.leg.place i u) side).2.2

macro "home_high " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu hin
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH] at hin
  fin_cases side <;>
    simp [InCube, Leg.place, rot, rot1, T1, T31, T32, T33,
      yF, ScaleR5.px] at hlo hhi hin ⊢ <;> omega))

theorem chain0_home_high (n : ℕ) : ∀ l ∈ chain0 n, LegHomeHigh n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> home_high n

theorem chain1_home_high (n : ℕ) : ∀ l ∈ chain1 n, LegHomeHigh n l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> home_high n

theorem chain3_home_high (n : ℕ) : ∀ l ∈ chain3 n, LegHomeHigh n l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> home_high n

theorem chain_home_high (n : ℕ) {l : ChainLeg}
    (hl : l ∈ chainLegs n) : LegHomeHigh n l := by
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_home_high n l hl
  · exact chain1_home_high n l hl
  · exact chain3_home_high n l hl

end Tile.Section4.Round3.IntakeOutHeight

#print axioms Tile.Section4.Round3.IntakeOutHeight.chainTmpl_z_le
#print axioms Tile.Section4.Round3.IntakeOutHeight.resetTail_z_le
#print axioms Tile.Section4.Round3.IntakeOutHeight.resetColumn_z_le
#print axioms Tile.Section4.Round3.IntakeOutHeight.resetHead_z_le
#print axioms Tile.Section4.Round3.IntakeOutHeight.complete_z_le
#print axioms Tile.Section4.Round3.IntakeOutHeight.schedCell_z_le
#print axioms Tile.Section4.Round3.IntakeOutHeight.chain0_home_high
#print axioms Tile.Section4.Round3.IntakeOutHeight.chain1_home_high
#print axioms Tile.Section4.Round3.IntakeOutHeight.chain3_home_high
#print axioms Tile.Section4.Round3.IntakeOutHeight.chain_home_high