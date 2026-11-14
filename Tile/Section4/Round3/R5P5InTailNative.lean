/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ZoneTable
public import Tile.Section4.Round3.P5ScheduleBounds
public import Tile.Section4.Round3.MacroSeedR5Word
public import Tile.Section4.Round3.R5PayloadScale

@[expose] public section


/-!
# Native PROBE6 tail containment

Source pin: 5e3d13deb9009051ba7d4fec2633b0ad1eeab9b2.

The statement is restricted to the native seedProbe and payload dimensions.
Template evaluation is confined to one fixed template per constructor case.
No complete native schedule or installed stock is evaluated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5P5InTailNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Tile3)
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord (val rowWord probeWord)
open Tile.Section4.Round3.ProbeRowFrame (rowParity probeTail)
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.MacroSeedR5Word (seedProbe)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.ScaleR5 (Pt rot)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming opp)
open Tile.Section4.Round3.R5ZoneTable (cellAt tailZone QuadBox0)

/-! ## Fixed-template companions to P5ScheduleBounds -/

/-- One fixed chain template per constructor case, including the exit X. -/
theorem chainTmpl_yz (k : CKind) :
    (chainTmpl k).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 64)) = true := by
  cases k <;> decide +kernel

theorem resetTail_yz (p : Parity) :
    (resetTail p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true := by
  cases p <;> decide +kernel

theorem colT_yz (p : Parity) (s : Bool) :
    (colT p s).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true := by
  cases p <;> cases s <;> decide +kernel

theorem resetHead_yz (p : Parity) :
    (resetHead p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true := by
  cases p <;> decide +kernel

/-- The eight probe geometries; all other geometry indices are empty. -/
theorem pgeomK_yz : ∀ g : ℕ,
    (pgeomK g).all (fun q => decide
      ((-1 : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 32)) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | g + 8 => by simp [pgeomK]

/-! ## Lift through chains, probe stations and resets -/

/-- Column translations do not change either y or z. -/
theorem chainRouteIdx_yz :
    ∀ (parts : List (CKind × ℤ)) (e : IdxEntry),
      e ∈ chainRouteIdx parts →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | [], e, he => by simp [chainRouteIdx] at he
  | part :: parts, e, he => by
      simp only [chainRouteIdx, List.mem_append] at he
      rcases he with he | he
      · simp only [chainPieceIdx, List.mem_map] at he
        obtain ⟨t, ht, rfl⟩ := he
        have hb := List.all_eq_true.mp (chainTmpl_yz part.1) t ht
        simp only [decide_eq_true_eq] at hb
        simpa only [addKey, col, Entry.cell, zero_add] using hb
      · exact chainRouteIdx_yz parts e he

theorem chainIdx_yz (C M : ℕ) (e : IdxEntry)
    (he : e ∈ chainIdx C M) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  unfold chainIdx at he
  exact chainRouteIdx_yz _ e he

/-- The arbitrary station-origin x shift is irrelevant to these bounds. -/
theorem probePassIdx_yz (p : Parity) (v : Key) (s : PState)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ probePassIdx p v s word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 38 ∧
      v.2.2 - 32 ≤ e.1.2.2 ∧ e.1.2.2 ≤ v.2.2 + 32 := by
  change e ∈ passKeys (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries v
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0)) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (pgeomK_yz (pgeoOf p s' b'))
    u.1 (fst_mem_zip _ _ u hu)
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- This works for any state and word, not just the reset's replicated word. -/
theorem resetColumnsIdx_yz (p : Parity) (n : ℕ) (s : Bool)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ)))
      ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_yz p s') u hu
  simp only [decide_eq_true_eq] at hb
  simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem resetIdx_yz (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [entryIdx, Entry.cell] using hb
  · exact resetColumnsIdx_yz p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

/-! ## Lift through rows and the complete symbolic schedule -/

/-- A row begins at y = 17*(k+1), z = -14. No length coupling is needed. -/
theorem probeRow_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ probePassIdx (rowParity k) (rowOffsetKey C M ds k)
      pInitial (probeWord (rowWord ds k))) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  have hb := probePassIdx_yz (rowParity k) (rowOffsetKey C M ds k)
    pInitial (probeWord (rowWord ds k)) e he
  simp only [rowOffsetKey] at hb
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem roundIdx_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · exact probeRow_yz C M ds k e hProbe
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := resetIdx_yz (rowParity k) (probeTail ds k).length u hu
    simp only [addKey, rowOffsetKey]
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem entryScheduleIdx_yz (C M : ℕ) (ds : List Bool) :
    ∀ (k : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds k →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | 0, e, he => by
      simpa only [Nat.cast_zero, mul_zero, zero_add] using chainIdx_yz C M e he
  | k + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := entryScheduleIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := roundIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩

/-- The missing y upper bound, together with both y/z lower bounds. -/
theorem schedCell_yz (C M : ℕ) (ds : List Bool) (q : Key)
    (hq : SchedCell C M ds q) :
    0 ≤ q.2.1 ∧ q.2.1 ≤ 17 * (val ds : ℤ) + 55 ∧
      (-64 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 64 := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_yz C M ds (val ds) e h
  · exact probeRow_yz C M ds (val ds) e h

/-- Transport physical-schedule membership without evaluating that schedule. -/
theorem schedCell_of_complete_mem (S : System 3 Q6serGen.Label)
    (C M : ℕ) (ds : List Bool) {pl : S.Placement}
    (hpl : pl ∈ ProbeRowsRegionalComplete.completeSchedule S C M ds) :
    SchedCell C M ds (keyPos pl.position) := by
  have hm : (keyPos pl.position, pl.tile) ∈
      (ProbeRowsRegionalComplete.completeSchedule S C M ds).map
        (fun p => (keyPos p.position, p.tile)) :=
    List.mem_map.mpr ⟨pl, hpl, rfl⟩
  rw [completeSchedule_eq_idx S C M ds] at hm
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  change keyPos pl.position ∈ (completeScheduleIdx C M ds).map Prod.fst
  exact List.mem_map.mpr ⟨e, he, congrArg Prod.fst heq⟩

/-! ## The seed's padded value and the native length coupling -/

/-- Low-bit truncation never increases a natural number. -/
theorem val_paddedBitsLE_le (width value : ℕ) :
    val (R5Params.paddedBitsLE width value) ≤ value := by
  induction width generalizing value with
  | zero => simp [R5Params.paddedBitsLE, val]
  | succ width ih =>
      have hi := ih (value / 2)
      have hv := Nat.mod_add_div value 2
      simp only [R5Params.paddedBitsLE, val]
      split_ifs with hb
      · have hm : value % 2 = 1 := by simpa using hb
        omega
      · omega

/-- The inequality suffices for containment, even without proving width-fit. -/
theorem seedProbe_val_le (n : ℕ) :
    val (seedProbe n) ≤ ScaleR5.heightR5 n := by
  change val (R5Params.paddedBitsLE (ScaleR5.widths n).2
    (ScaleR5.height n (ScaleR5.widths n).1 (ScaleR5.widths n).2)) ≤
    ScaleR5.height n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  exact val_paddedBitsLE_le _ _

theorem seedProbe_coupling (n : ℕ) :
    (probeWord (rowWord (seedProbe n) 0)).length = r5M n + 2 := by
  simp only [ProbeWord.probeRow_length, MacroSeedR5Word.seedProbe,
    R5Params.paddedBitsLE_length, R5PayloadScale.r5M]
  omega

/-! ## Exact lane coordinate map and all six quadrant inequalities -/

/-- Unturned receiver-centred coordinates of a chain-frame schedule key. -/
def tailOffset (n : ℕ) (q : Key) : Pt :=
  (q.1 - 32 * Lz n - 17, q.2.1 - 17 * hz n - 56, q.2.2)

theorem laneCell_local (n : ℕ) (b : Macro) (s : Side) (q : Position 3) :
    R5LaneR5.laneCell n (incoming b s) q =
      cellAt n b (rot (tailOffset n (keyPos q)) (opp s)) := by
  unfold R5LaneR5.laneCell R5LaneR5.lanePt
  rw [(R5ServiceInstallLayout.destination_incoming b s).1,
    ← R5ServiceInstallLayout.rot_eq_rotSide]
  change cellAt n b
    (rot (R5ServiceInstallLayout.gX n + q 0 + 1,
      R5ServiceInstallLayout.gY n + q 1 - 1, q 2) (opp s)) = _
  apply congrArg (cellAt n b)
  apply congrArg (fun v : Pt => rot v (opp s))
  simp only [tailOffset, keyPos, R5ServiceInstallLayout.gX, R5ServiceInstallLayout.gY]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

/-- Includes the strict x/y lower bounds and both z bounds, not just signs. -/
theorem native_key_quad (n : ℕ) (q : Key)
    (hq : SchedCell (r5C n) (r5M n) (seedProbe n) q) :
    QuadBox0 n (tailOffset n q) := by
  obtain ⟨hdisj, hx0, hx1⟩ :=
    ProbeScheduleIdx.schedCell_bounds (r5C n) (r5M n) (seedProbe n)
      (R5PayloadScale.r5M_le_r5C n) (seedProbe_coupling n) q hq
  obtain ⟨hy0, hy1, hz0, hz1⟩ :=
    schedCell_yz (r5C n) (r5M n) (seedProbe n) q hq
  have hC : (r5C n : ℤ) + 2 = Lz n := by
    unfold Lz
    exact_mod_cast R5PayloadScale.r5C_add_two n
  have hv : (val (seedProbe n) : ℤ) ≤ hz n := by
    unfold hz
    exact_mod_cast seedProbe_val_le n
  obtain ⟨hH, hR14, hRh, hsize, hsize', hL1⟩ := R5ChainFootprint.params n
  simp only [QuadBox0, tailOffset, hH]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## Native intake theorem -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData Tile.Section4.U4.R5Platform.platform
    Tile.Section4.U4.R5Platform.tileIndex code hcode)

/-- The seed-restricted P5InTail required by the native intake. -/
theorem p5InTail_native (fP : P5LawU.PTile → Tile3 String) :
    ∀ (b : Macro) (s : Side),
      ∀ pl ∈ R5IntakeTailConcrete.tailP5 D fP (r5C D.n) (r5M D.n)
        (seedProbe D.n) b s,
        pl.position ∈ tailZone D.n b (opp s) := by
  intro b s pl hpl
  simp only [R5IntakeTailConcrete.tailP5, List.mem_map] at hpl
  obtain ⟨p, hp, rfl⟩ := hpl
  change R5LaneR5.laneCell D.n (incoming b s) p.position ∈
    tailZone D.n b (opp s)
  rw [laneCell_local]
  refine ⟨rot (tailOffset D.n (keyPos p.position)) (opp s),
    ⟨tailOffset D.n (keyPos p.position), ?_, rfl⟩, rfl⟩
  exact native_key_quad D.n (keyPos p.position)
    (schedCell_of_complete_mem P5LawU.refP5 (r5C D.n) (r5M D.n)
      (seedProbe D.n) hp)

/-- In particular, instantiate the spelling separately as fPN s. -/
theorem p5InTail_native_sideMaps (fP : Side → P5LawU.PTile → Tile3 String) :
    ∀ (b : Macro) (s : Side),
      ∀ pl ∈ R5IntakeTailConcrete.tailP5 D (fP s) (r5C D.n) (r5M D.n)
        (seedProbe D.n) b s,
        pl.position ∈ tailZone D.n b (opp s) := by
  intro b s
  exact p5InTail_native D (fP s) b s

end Tile.Section4.Round3.R5P5InTailNative

#print axioms Tile.Section4.Round3.R5P5InTailNative.p5InTail_native
#print axioms Tile.Section4.Round3.R5P5InTailNative.p5InTail_native_sideMaps
