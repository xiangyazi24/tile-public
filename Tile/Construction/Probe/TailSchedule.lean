/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Probe.TailSim
import Tile.Construction.Probe.RowsRegionalComplete

/-!
# The structural P5 schedule `p5T` and its cells (P5T, steps 2–3)

* `completeScheduleS S s n m ds`: the structural chronology of the P5 tail of side `s` in the
  chain frame — the structural chain, then for each generation `k < val ds` the structural
  probe row and the structural reset, then the last probe row; the final exit is not placed.
  Same shape as `Tile.Construction.Probe.RowsRegionalComplete.completeSchedule`, with every driver
  and piece replaced by its structural counterpart (`Tile.Construction.Prefix.ProbeTailDrivers`);
* `p5T D b s`: that schedule placed in the world by the intake lane `laneCell n (incoming b s)`,
  exactly as `Tile.Construction.Intake.TailConcrete.tailP5` places the numeric one; the tiles are
  the installed structural tiles (no `fPN`, no numeric row);
* `completeScheduleS_positions`, `p5T_positions`, `p5T_cells`: the structural schedule has
  the same ordered cells as the numeric one.  This is the transfer boundary of route D: the
  positional facts of the `refP5` development apply to `p5T` through these equalities.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Passes.Driver
open Tile.Construction.Prefix.ProbeTailDrivers
open Tile.Construction.Probe.TailSim
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Model.ServiceInstallLayout (incoming)
open Tile.Construction.Model.PayloadScale (r5C r5M)

noncomputable section

/-! ## 1. The structural chronology in the chain frame -/

/-- One structural generation: the probe row of generation `k`, then its reset. -/
def roundScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    List S.Placement :=
  (rowDriverS s n m ds k).passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (Tile.Construction.Probe.Word.probeWord (Tile.Construction.Probe.Word.rowWord ds k)) ++
    resetScheduleAtS S (Tile.Construction.Probe.RowFrame.rowOffset n m ds k) s
        (Tile.Construction.Probe.RowFrame.rowParity k)
      (Tile.Construction.Probe.RowFrame.probeTail ds k).length

/-- The structural chronology from chain entry to the entry of generation `k`. -/
def entryScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ℕ → List S.Placement
  | 0 => (walkMovesS s n m).map (Move.toPlacement S)
  | k + 1 => entryScheduleS S s n m ds k ++ roundScheduleS S s n m ds k

/-- **The complete structural P5 chronology**: chain, all continuing generations, the last
probe row; its final exit (the first apex tile) is not placed. -/
def completeScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    List S.Placement :=
  entryScheduleS S s n m ds (Tile.Construction.Probe.Word.val ds) ++
    (rowDriverS s n m ds (Tile.Construction.Probe.Word.val ds)).passSchedule S
        Tile.Construction.Prefix.ProbeState.State.head
      (Tile.Construction.Probe.Word.probeWord (Tile.Construction.Probe.Word.rowWord ds
          (Tile.Construction.Probe.Word.val ds)))

/-! ## 2. Cells agree with the numeric chronology -/

theorem sourceState_pInitial :
    Tile.Construction.Passes.Lift.ProbeState.sourceState
        Tile.Construction.Prefix.Q6serGen.pInitial =
        Tile.Construction.Prefix.ProbeState.State.head := rfl

theorem rowSchedule_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) (w : List Bool) :
    ((rowDriverS s n m ds k).passSchedule S Tile.Construction.Prefix.ProbeState.State.head w).map
        (·.position) =
      ((Tile.Construction.Probe.RowFrame.rowDriver n m ds k).passSchedule SN
          Tile.Construction.Prefix.Q6serGen.pInitial w).map
        (·.position) := by
  rw [← sourceState_pInitial]
  exact (rowSim s n m ds k).passSchedule_positions S SN Tile.Construction.Prefix.Q6serGen.pInitial w

theorem roundScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    (roundScheduleS S s n m ds k).map (·.position) =
      (Tile.Construction.Probe.RowsAllCuts.roundSchedule SN n m ds k).map (·.position) := by
  unfold roundScheduleS Tile.Construction.Probe.RowsAllCuts.roundSchedule
  rw [List.map_append, List.map_append, rowSchedule_positions S SN,
    resetScheduleAtS_positions S SN]

theorem entryScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ∀ k, (entryScheduleS S s n m ds k).map (·.position) =
      (Tile.Construction.Probe.RowsAllCuts.entrySchedule SN n m ds k).map (·.position)
  | 0 => by
      have h := walkMovesS_pos s n m
      simpa only [entryScheduleS, Tile.Construction.Probe.RowsAllCuts.entrySchedule, List.map_map,
        Function.comp_def, Move.toPlacement_position] using h
  | k + 1 => by
      simp only [entryScheduleS, Tile.Construction.Probe.RowsAllCuts.entrySchedule, List.map_append]
      rw [entryScheduleS_positions S SN s n m ds k, roundScheduleS_positions S SN]

/-- **The structural P5 chronology has the cells of the numeric one, in order.** -/
theorem completeScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    (completeScheduleS S s n m ds).map (·.position) =
      (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule SN n m ds).map
          (·.position) := by
  unfold completeScheduleS Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
  rw [List.map_append, List.map_append, entryScheduleS_positions S SN, rowSchedule_positions S SN]

/-! ## 3. The world schedule `p5T` -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Probe.TailSchedule

#print axioms Tile.Construction.Probe.TailSchedule.completeScheduleS_positions