/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Orientation.CertSelNativeProved
import Tile.Construction.Intake.MigratedCore
import Tile.Construction.Chain.ProbeTailNonblankFaces
import Tile.Construction.Passes.Fan.OutGateString
import Tile.Construction.Chain.ProbeTailScheduleEntryPieces
import Tile.Construction.Intake.ProbeTailInTailNative
import Tile.Construction.Select.TraceProved

set_option autoImplicit false

namespace Tile.Construction.Intake.OutHeight

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Cell Tile3)
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Probe.Word (val rowWord probeWord)
open Tile.Construction.Probe.RowFrame (rowParity probeTail)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Seed.MacroSeedWord (seedProbe)
open Tile.Construction.Model.ServiceInstallLayout (slice incoming opp)
open Tile.Construction.Chain.Footprint
open Tile.Construction.Chain.RetentionHome (Leg Lz hz)
open Tile.Construction.Chain.RetentionCommit (at_ InCube)
open Tile.Construction.Model.Scale (Pt rot rot1)

/-- Every chain template cell has height at most `11`: the template lies in the box of its
turning points (`Tile.Construction.Chain.TemplateBoxes.chainTmpl_box`), whose top height is at most
`11`. -/
theorem chainTmpl_z_le (kind : CKind) :
    (chainTmpl kind).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box kind e he
    cases kind <;>
      simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
          Tile.Construction.Chain.TemplateBoxes.chainLo,
        Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h <;>
      exact decide_eq_true (by omega)

/-- The reset tail has height at most `5` (`resetTail_cells`). -/
theorem resetTail_z_le (p : Parity) :
    (resetTail p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := resetTail_cells he
    exact decide_eq_true (by omega)

/-- The reset column has height at most `9` (`colT_cells`). -/
theorem resetColumn_z_le (p : Parity) (first : Bool) :
    (colT p first).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := colT_cells he
    exact decide_eq_true (by omega)

/-- The reset head has height at most `11` (`resetHead_cells`). -/
theorem resetHead_z_le (p : Parity) :
    (resetHead p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := resetHead_cells he
    exact decide_eq_true h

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

def LegHomeHigh (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt),
    l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    InCube (Tile.Construction.Model.Repr.halfScale n) (rot (l.leg.place i u) side) →
      13 ≤ (rot (l.leg.place i u) side).2.2

macro "home_high " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu hin
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH] at hin
  fin_cases side <;>
    simp [InCube, Leg.place, rot, rot1, T1, T31, T32, T33,
      yF, Tile.Construction.Model.Scale.px] at hlo hhi hin ⊢ <;> omega))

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

end Tile.Construction.Intake.OutHeight

#print axioms Tile.Construction.Intake.OutHeight.chainTmpl_z_le
#print axioms Tile.Construction.Intake.OutHeight.resetTail_z_le
#print axioms Tile.Construction.Intake.OutHeight.resetColumn_z_le
#print axioms Tile.Construction.Intake.OutHeight.resetHead_z_le
#print axioms Tile.Construction.Intake.OutHeight.chain0_home_high
#print axioms Tile.Construction.Intake.OutHeight.chain1_home_high
#print axioms Tile.Construction.Intake.OutHeight.chain3_home_high
#print axioms Tile.Construction.Intake.OutHeight.chain_home_high