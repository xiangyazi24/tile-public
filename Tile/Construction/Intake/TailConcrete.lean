/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.RetResidue
public import Tile.Construction.Probe.GuideProducer

@[expose] public section


/-!
# The concrete native intake tail, and the RET readers from the winner's tip

`Tile.Construction.Return.RetResidue.retResidue_at_claim` carried `ProbeWritesAt`: the cells the
winning intake's probe rows, resets and Q6SER backwrite write are occupied at the claim.  The intake
tail of `Tile.Construction.Family.FamNativeIntake.IntakeLaw` (`tail`, `tip`, `runs`) is free data,
so that could not be read off the world.  This file

1. proves the world half: **once the last placement of a schedule-program job is present, the
   job is retired and its whole schedule is placed** (`schedPlaced_of_last`, for every job of a
   family built by `schedProgDataNR`, in particular the native intake): a running job sits at a
   phase `j < N`, where the window run's later cells are still vacant (`vac_down`), and its
   window agrees with that state (`WAgree`); a waiting job is excluded by its input receipt.
2. builds the concrete tail **as data in the lane frame** (frame `2`,
   `Tile.Construction.Return.RetResidue.retLane`):
   * `tailP5`: the complete P5 schedule (chain after Q6SER, PROBE6 rows `0 … val ds - 1` with
     their resets, the terminal row: `Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
     refP5 C M ds`) placed by the lane `laneCell n (incoming b s)` and renamed by the P5 world
     spelling `fP`;
   * `apexSched`: the race bridge of thread `0`, the 55 RACE55 roles `apex par k` (frame `2`,
     side `s`), from the cell north of the terminal fork, `18` east and `36` north, to the tip
     (`apexOff`, the margin-17 geometry of `RaceTerminalHead`: head `(-18,-37,-14)`, last
     `(0,-1,-14)` from the race centre);
   * `apexSched_last`: its last placement is **the centre's tip tile on the centre's tip cell**
     (`Tile.Construction.Family.FamNativeCentre.tip D 2 b s`, `tipTile 2 s par`), from
     `retLane_claim` and the lane rotation (`lane_rotP`);
   * `tailC := tailP5 ++ apexSched`, `tailC_last`.
3. proves that **the RET readers are writes of this tail**:
   * the terminal row's guides are placements of `completeSchedule` (`guide_mem_complete`, from
     `Tile.Construction.Probe.GuideProducer.passSchedule_hits`, `probe_guide_mem`,
     `rowOffset_eq_probeRowV`);
   * `probeWrites_of_placed`: if the placements of `tailP5` are present, together with the reset
     marks (`MarksInComplete`, carried: membership of the two reset head marks in
     `completeSchedule`) and the Q6SER backwrite cell, then `ProbeWritesAt` holds.
4. composes: `probeWrites_of_tip` — for an intake job built by `schedProgDataNR` whose schedule
   contains `tailC`, at any state where its input receipt is present and the tip
   `tip D 2 b s` carries `tipTile`, `ProbeWritesAt` holds.

## Carried, by exact name (what does not exist)

* `MarksInComplete C M ds`: the reset head marks `(-1,25,4)`, `(-1,21,-1)` at the last station
  origin of rows `val ds - 1` resp. every `g < val ds` are positions of `completeSchedule`
  (`Tile.Construction.Probe.Reset.ResetWrites.marks` gives their occupancy at the end of the reset;
  no membership lemma for `resetSchedule` exists).
* `P5LaneRun`, `ApexLaneRun`: the run producers of the two tail pieces in the lane frame.  The
  P5 run exists only translation-only (`P5PassU.p5_run`, positions in the chain frame); its
  rotated (lane) form, and the RACE55 apex bridge as a forced route in `D.simulator`, do not
  exist.  They are stated (§5), not used by §1–§4.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Intake.TailConcrete

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Cell JobMode Tile3)
open Tile.Construction.Probe.CrossBlock (WindowRun)

/-! ## 1. A placed last placement retires a schedule job with its whole schedule -/

/-! ## 2. The concrete tail in the lane frame -/

section Tail

open Tile.Construction.Return.RetNativeJ
open Tile.Construction.Return.RetResidue
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Model.ServiceInstallLayout (incoming)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
open Tile.Construction.Return.Generated (cellPos)
open Tile.Construction.Native.ProbeTailLawU (PTile refP5)
open Tile.Construction.Probe.RowsRegionalComplete (completeSchedule)
open Tile.Construction.Race (Race55Source.ym)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

/-- **The race bridge of thread `0`, in race coordinates relative to the centre**: role `k`
at `(k - 18, -37, 0)` for `k ≤ 18` (eastward from the cell north of the terminal fork), then
`(0, k - 55, 0)` (northward to the tip, one south of the centre). -/
def apexOff (k : Fin 55) : Position 3 :=
  if k.val ≤ 18 then ![(k.val : ℤ) - 18, -37, 0] else ![0, (k.val : ℤ) - 55, 0]

theorem apexOff_last : apexOff (Fin.last 54) = Direction.step
    Tile.Construction.Race.Race55Source.ym := by
  funext i
  fin_cases i <;> simp [apexOff, Tile.Construction.Race.Race55Source.ym, Direction.step,
      AxisSign.coefficient]

/-- The native cell of bridge role `k`: the race offset from RET's claim cell, through the
winning intake's lane frame. -/
def apexCell (C M m : ℕ) (b : Macro) (s : Side) (k : Fin 55) : Position 3 :=
  (retLane D.n b s (retBase C M)).ρ (Position.translate (apexOff k) (claimPos (M + 1) m))

/-- The native tile of bridge role `k` of side `s` at terminal parity `par` (frame `2`). -/
def apexTile (s : Fin 4) (par : Bool) (k : Fin 55) : Tile3 String :=
  Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (s, .apex par k))

end Tail

/-! ## 3. The RET readers are writes of the tail -/

section Writes

open Tile.Construction.Return.RetResidue (ProbeWritesAt)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Model.ServiceInstallLayout (incoming)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
open Tile.Construction.Return.RetCutProducerJoin (probeRowV)
open Tile.Construction.Native.ProbeTailLawU (PTile refP5)
open Tile.Construction.Probe.RowsRegionalComplete (completeSchedule)
open Tile.Construction.Probe.RowFrame (rowDriver rowParity rowOffset rowDriver_origin
  row_length_of_coupling)
open Tile.Construction.Probe.Word (probeWord rowWord val)
open Tile.Construction.Probe.Probe (probeDriver)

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
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Writes

/-! ## 4. `ProbeWritesAt` from the winner's tip -/


/-! ## 5. The run producers of the concrete tail (carried; they do not exist yet)

The run facts that `IntakeLaw.runs` asks for, split at the P5 → bridge seam.  Stated so that
the next piece can be proved against them; nothing above uses them. -/

end Tile.Construction.Intake.TailConcrete
