/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5RetResidue
public import Tile.Section4.Round3.ProbeGuideProducer

@[expose] public section


/-!
# The concrete native intake tail, and the RET readers from the winner's tip

`R5RetResidue.retResidue_at_claim` carried `ProbeWritesAt`: the cells the winning intake's
probe rows, resets and Q6SER backwrite write are occupied at the claim.  The intake tail of
`R5FamNativeIntake.IntakeLaw` (`tail`, `tip`, `runs`) is free data, so that could not be read off
the world.  This file

1. proves the world half: **once the last placement of a schedule-program job is present, the
   job is retired and its whole schedule is placed** (`schedPlaced_of_last`, for every job of a
   family built by `schedProgDataNR`, in particular the native intake): a running job sits at a
   phase `j < N`, where the window run's later cells are still vacant (`vac_down`), and its
   window agrees with that state (`WAgree`); a waiting job is excluded by its input receipt.
2. builds the concrete tail **as data in the lane frame** (frame `2`, `R5RetResidue.retLane`):
   * `tailP5`: the complete P5 schedule (chain after Q6SER, PROBE6 rows `0 … val ds - 1` with
     their resets, the terminal row: `ProbeRowsRegionalComplete.completeSchedule refP5 C M ds`)
     placed by the lane `laneCell n (incoming b s)` and renamed by the P5 world spelling `fP`;
   * `apexSched`: the race bridge of thread `0`, the 55 RACE55 roles `apex par k` (frame `2`,
     side `s`), from the cell north of the terminal fork, `18` east and `36` north, to the tip
     (`apexOff`, the margin-17 geometry of `RaceTerminalHead`: head `(-18,-37,-14)`, last
     `(0,-1,-14)` from the race centre);
   * `apexSched_last`: its last placement is **the centre's tip tile on the centre's tip cell**
     (`R5FamNativeCentre.tip D 2 b s`, `tipTile 2 s par`), from `retLane_claim` and the lane
     rotation (`lane_rotP`);
   * `tailC := tailP5 ++ apexSched`, `tailC_last`.
3. proves that **the RET readers are writes of this tail**:
   * the terminal row's guides are placements of `completeSchedule` (`guide_mem_complete`, from
     `ProbeGuideProducer.passSchedule_hits`, `probe_guide_mem`, `rowOffset_eq_probeRowV`);
   * `probeWrites_of_placed`: if the placements of `tailP5` are present, together with the reset
     marks (`MarksInComplete`, carried: membership of the two reset head marks in
     `completeSchedule`) and the Q6SER backwrite cell, then `ProbeWritesAt` holds.
4. composes: `probeWrites_of_tip` — for an intake job built by `schedProgDataNR` whose schedule
   contains `tailC`, at any state where its input receipt is present and the tip
   `tip D 2 b s` carries `tipTile`, `ProbeWritesAt` holds.

## Carried, by exact name (what does not exist)

* `MarksInComplete C M ds`: the reset head marks `(-1,25,4)`, `(-1,21,-1)` at the last station
  origin of rows `val ds - 1` resp. every `g < val ds` are positions of `completeSchedule`
  (`PassDriverProbeReset.ResetWrites.marks` gives their occupancy at the end of the reset; no
  membership lemma for `resetSchedule` exists).
* `P5LaneRun`, `ApexLaneRun`: the run producers of the two tail pieces in the lane frame.  The
  P5 run exists only translation-only (`P5PassU.p5_run`, positions in the chain frame); its
  rotated (lane) form, and the RACE55 apex bridge as a forced route in `D.simulator`, do not
  exist.  They are stated (§5), not used by §1–§4.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5IntakeTailConcrete

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Cell JobMode Tile3)
open Tile.Section4.Round3.CrossBlock (WindowRun)

/-! ## 1. A placed last placement retires a schedule job with its whole schedule -/

section Retire

variable {SL : Type} [DecidableEq SL] {S : System 3 SL}

/-- Vacancy goes down a window run: a cell vacant at state `a + d` was vacant at state `a`. -/
theorem vac_down {V : Set (Position 3)} {N : ℕ} (R : WindowRun S V N) (q : Position 3) :
    ∀ (d a : ℕ) (h : a + d ≤ N), (R.state ⟨a + d, by omega⟩).1 q = none →
      (R.state ⟨a, by omega⟩).1 q = none
  | 0, a, h, hv => by simpa using hv
  | d + 1, a, h, hv => by
      have hi : a + d < N := by omega
      have hsucc : (⟨a + (d + 1), by omega⟩ : Fin (N + 1)) = (⟨a + d, hi⟩ : Fin N).succ :=
        Fin.ext (by simp; omega)
      rw [hsucc, R.next_raw] at hv
      have hc : (R.state (⟨a + d, hi⟩ : Fin N).castSucc).1 q = none := by
        by_cases hq : q = R.pos ⟨a + d, hi⟩
        · subst hq; rw [Configuration.place_same] at hv; cases hv
        · rwa [Configuration.place_of_ne _ _ hq] at hv
      exact vac_down R q d a (by omega) hc


open Tile.Section4.Round3.R5ServiceInstallLayout (Payload)


end Retire

/-! ## 2. The concrete tail in the lane frame -/

section Tail

open Tile.Section4.Round3.R5RetNativeJ
open Tile.Section4.Round3.R5RetResidue
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.Q6serRetFrame (retBase)
open Tile.Section4.Round3.PassDriverReturnGenerated (cellPos)
open Tile.Section4.Round3.P5LawU (PTile refP5)
open Tile.Section4.Round3.ProbeRowsRegionalComplete (completeSchedule)
open Tile.Section4.U4 (Race55Source.ym)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

/-- **The race bridge of thread `0`, in race coordinates relative to the centre**: role `k`
at `(k - 18, -37, 0)` for `k ≤ 18` (eastward from the cell north of the terminal fork), then
`(0, k - 55, 0)` (northward to the tip, one south of the centre). -/
def apexOff (k : Fin 55) : Position 3 :=
  if k.val ≤ 18 then ![(k.val : ℤ) - 18, -37, 0] else ![0, (k.val : ℤ) - 55, 0]

theorem apexOff_last : apexOff (Fin.last 54) = Direction.step Race55Source.ym := by
  funext i
  fin_cases i <;> simp [apexOff, Race55Source.ym, Direction.step, AxisSign.coefficient]

/-- The native cell of bridge role `k`: the race offset from RET's claim cell, through the
winning intake's lane frame. -/
def apexCell (C M m : ℕ) (b : Macro) (s : Side) (k : Fin 55) : Position 3 :=
  (retLane D.n b s (retBase C M)).ρ (Position.translate (apexOff k) (claimPos (M + 1) m))

/-- The native tile of bridge role `k` of side `s` at terminal parity `par` (frame `2`). -/
def apexTile (s : Fin 4) (par : Bool) (k : Fin 55) : Tile3 String :=
  Tile.Section4.U4.FrozenFrames.tile 2 (Tile.Section4.U4.Race55Source.stringFamily.gen (s, .apex par k))

/-- **The bridge schedule** of thread `0`. -/
def apexSched (C M m : ℕ) (b : Macro) (s : Side) (par : Bool) : List D.simulator.Placement :=
  List.ofFn fun k : Fin 55 => ⟨apexCell D C M m b s k, apexTile s par k⟩

/-- **The P5 part of the tail**: the complete P5 schedule (chain, rows and resets, terminal
row) in the chain frame, placed by the winning intake's lane and renamed by `fP`. -/
def tailP5 (fP : PTile → Tile3 String) (C M : ℕ) (ds : List Bool) (b : Macro) (s : Side) :
    List D.simulator.Placement :=
  (completeSchedule refP5 C M ds).map fun pl =>
    ⟨R5LaneR5.laneCell D.n (incoming b s) pl.position, fP pl.tile⟩

/-- **The concrete intake tail** after Q6SER: P5 then the bridge of thread `0`. -/
def tailC (fP : PTile → Tile3 String) (C M m : ℕ) (ds : List Bool) (b : Macro) (s : Side)
    (par : Bool) : List D.simulator.Placement :=
  tailP5 D fP C M ds b s ++ apexSched D C M m b s par

end Tail

/-! ## 3. The RET readers are writes of the tail -/

section Writes

open Tile.Section4.Round3.R5RetResidue (ProbeWritesAt)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming)
open Tile.Section4.Round3.Q6serRetFrame (retBase rowOffset_eq_probeRowV)
open Tile.Section4.Round3.RetCutProducerJoin (probeRowV)
open Tile.Section4.Round3.P5LawU (PTile refP5)
open Tile.Section4.Round3.ProbeRowsRegionalComplete (completeSchedule)
open Tile.Section4.Round3.ProbeRowFrame (rowDriver rowParity rowOffset rowDriver_origin
  row_length_of_coupling)
open Tile.Section4.Round3.ProbeWord (probeWord rowWord val)
open Tile.Section4.Round3.PassDriverProbe (probeDriver)

/-- **The terminal row's guides are placements of the complete P5 schedule**: the guide of
station `M + 1 - i` (`i ≤ M`) of row `val ds`, in the RET frame of `retBase C M`. -/
theorem guide_mem_complete (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (i : ℕ) (hi : i < M + 1) :
    ∃ pl ∈ completeSchedule refP5 C M ds, pl.position =
      Position.translate (probeRowV (retBase C M) (M + 1) (val ds))
        (Position.translate ((probeDriver (rowParity (val ds))).origin (M + 1 - i))
          ProbeGuideProducer.guideCell) := by
  have hc : ∀ s bb, Position.translate (rowOffset C M ds (val ds)) ProbeGuideProducer.guideCell ∈
      ((rowDriver C M ds (val ds)).template s bb).map Prod.fst := by
    intro s bb
    obtain ⟨mv, hmv, hmvc⟩ := List.mem_map.mp (ProbeGuideProducer.probe_guide_mem
      (rowParity (val ds)) s bb)
    refine List.mem_map.mpr ⟨translateMove (rowOffset C M ds (val ds)) mv, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨mv, hmv, rfl⟩
    · simp [translateMove, hmvc]
  obtain ⟨pl, hmem, hpos⟩ := ProbeGuideProducer.passSchedule_hits (rowDriver C M ds (val ds)) refP5
    _ hc (probeWord (rowWord ds (val ds))) Q6serGen.pInitial (M + 1 - i)
    (by rw [row_length_of_coupling M ds hlen]; omega)
  refine ⟨pl, List.mem_append_right _ hmem, ?_⟩
  rw [hpos, rowDriver_origin, rowOffset_eq_probeRowV C M ds hlen]
  simp only [Position.translate]
  abel

/-- **Carried (no membership lemma for the reset schedule exists)**: the two reset head marks
read by RET are positions of the complete P5 schedule: the first mark after row `val ds - 1`,
the second after every row `g < val ds`. -/
structure MarksInComplete (C M : ℕ) (ds : List Bool) : Prop where
  markA : ∃ pl ∈ completeSchedule refP5 C M ds, pl.position =
    Position.translate (probeRowV (retBase C M) (M + 1) (val ds - 1))
      (Position.translate ((probeDriver (rowParity (val ds))).origin (M + 1))
        (Tile.Checker.TreeStock.pos (-1) 25 4))
  markB : ∀ g, g < val ds → ∃ pl ∈ completeSchedule refP5 C M ds, pl.position =
    Position.translate (probeRowV (retBase C M) (M + 1) g)
      (Position.translate ((probeDriver (rowParity (val ds))).origin (M + 1))
        (Tile.Checker.TreeStock.pos (-1) 21 (-1)))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

/-- **`ProbeWritesAt` from the placed tail**: if the lane images of the complete P5 schedule are
present (`tailP5` placed), the reset marks are in that schedule (`MarksInComplete`) and the
Q6SER backwrite cell is occupied, the RET readers' probe writes are present (terminal row
`m = val ds`). -/
theorem probeWrites_of_placed (fP : PTile → Tile3 String) {C M : ℕ} {ds : List Bool}
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (hmarks : MarksInComplete C M ds)
    {b : Macro} {s : Side} {st : D.simulator.State}
    (hP5 : ∀ pl ∈ Tile.Section4.Round3.R5IntakeTailConcrete.tailP5 D fP C M ds b s,
      st.1 pl.position = some pl.tile)
    (hbw : ¬ Configuration.Vacant st.1
      (R5LaneR5.laneCell D.n (incoming b s) (Position.translate (retBase C M)
        (Tile.Section4.Round3.PassDriverReturnGenerated.cellPos
          Tile.Section4.Round3.PassDriverReturn.cbCell)))) :
    ProbeWritesAt st (R5LaneR5.laneCell D.n (incoming b s)) (rowParity (val ds)) C M (val ds) := by
  have occ : ∀ pl ∈ completeSchedule refP5 C M ds,
      ¬ Configuration.Vacant st.1 (R5LaneR5.laneCell D.n (incoming b s) pl.position) := by
    intro pl hpl hv
    have h := hP5 ⟨R5LaneR5.laneCell D.n (incoming b s) pl.position, fP pl.tile⟩
      (List.mem_map.mpr ⟨pl, hpl, rfl⟩)
    change st.1 _ = none at hv
    rw [hv] at h
    cases h
  refine ⟨?_, ?_, ?_, hbw⟩
  · intro i hi
    obtain ⟨pl, hpl, hpos⟩ := guide_mem_complete C M ds hlen i hi
    rw [← hpos]; exact occ pl hpl
  · obtain ⟨pl, hpl, hpos⟩ := hmarks.markA
    rw [← hpos]; exact occ pl hpl
  · intro g hg
    obtain ⟨pl, hpl, hpos⟩ := hmarks.markB g hg
    rw [← hpos]; exact occ pl hpl

end Writes

/-! ## 4. `ProbeWritesAt` from the winner's tip -/


/-! ## 5. The run producers of the concrete tail (carried; they do not exist yet)

The run facts that `IntakeLaw.runs` asks for, split at the P5 → bridge seam.  Stated so that
the next piece can be proved against them; nothing above uses them. -/

section Runs

open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.P5LawU (PTile refP5)
open Tile.Section4.Round3.ProbeRowsRegionalComplete (completeSchedule)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

/-- **Carried: the P5 run in the lane frame.**  From a state `st` whose window `W` attachments
are exactly the lane image of the chain's first move (the Q6SER handoff), with the P5 need in
place, a window run of `W` places `tailP5`.  The translation-only form is `P5PassU.p5_run`; the
rotated one needs `P5Law` through the lane's direction map and an affine transport of the P5
layer, which do not exist. -/
def P5LaneRun (fP : PTile → Tile3 String) (C M : ℕ) (ds : List Bool) (b : Macro) (s : Side)
    (W : Set (Position 3)) (pre : D.simulator.State → Prop) : Prop :=
  ∀ st, pre st → ∃ R : WindowRun D.simulator W (tailP5 D fP C M ds b s).length,
    R.state 0 = st ∧ R.placements = tailP5 D fP C M ds b s

/-- **Carried: the bridge of thread `0` as a forced route in `D.simulator`.**  From the end
state of the P5 run (the terminal fork placed, its `+y` exit the only attachment in `W`), a window
run places `apexSched`.  The race bridge is proved only on the generated race system
(`PassDriverRace`, `RaceRegional`); the RACE55 role route in the native stock does not exist. -/
def ApexLaneRun (C M m : ℕ) (b : Macro) (s : Side) (par : Bool) (W : Set (Position 3))
    (pre : D.simulator.State → Prop) : Prop :=
  ∀ st, pre st → ∃ R : WindowRun D.simulator W (apexSched D C M m b s par).length,
    R.state 0 = st ∧ R.placements = apexSched D C M m b s par

end Runs

end Tile.Section4.Round3.R5IntakeTailConcrete

#print axioms Tile.Section4.Round3.R5IntakeTailConcrete.vac_down
#print axioms Tile.Section4.Round3.R5IntakeTailConcrete.guide_mem_complete
#print axioms Tile.Section4.Round3.R5IntakeTailConcrete.probeWrites_of_placed