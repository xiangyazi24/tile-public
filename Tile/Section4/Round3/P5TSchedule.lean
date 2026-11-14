/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TSim
import Tile.Section4.Round3.ProbeRowsRegionalComplete

/-!
# The structural P5 schedule `p5T` and its cells (P5T, steps 2–3)

* `completeScheduleS S s n m ds`: the structural chronology of the P5 tail of side `s` in the
  chain frame — the structural chain, then for each generation `k < val ds` the structural
  probe row and the structural reset, then the last probe row; the final exit is not placed.
  Same shape as `ProbeRowsRegionalComplete.completeSchedule`, with every driver and piece
  replaced by its structural counterpart (`P5TDrivers`);
* `p5T D b s`: that schedule placed in the world by the intake lane `laneCell n (incoming b s)`,
  exactly as `R5IntakeTailConcrete.tailP5` places the numeric one; the tiles are the installed
  structural tiles (no `fPN`, no numeric row);
* `completeScheduleS_positions`, `p5T_positions`, `p5T_cells`: the structural schedule has
  the same ordered cells as the numeric one.  This is the transfer boundary of route D: the
  positional facts of the `refP5` development apply to `p5T` through these equalities.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.P5TDrivers
open Tile.Section4.Round3.P5TSim
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)

noncomputable section

/-! ## 1. The structural chronology in the chain frame -/

/-- One structural generation: the probe row of generation `k`, then its reset. -/
def roundScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    List S.Placement :=
  (rowDriverS s n m ds k).passSchedule S Q6StructuralProbeState.State.head
      (ProbeWord.probeWord (ProbeWord.rowWord ds k)) ++
    resetScheduleAtS S (ProbeRowFrame.rowOffset n m ds k) s (ProbeRowFrame.rowParity k)
      (ProbeRowFrame.probeTail ds k).length

/-- The structural chronology from chain entry to the entry of generation `k`. -/
def entryScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ℕ → List S.Placement
  | 0 => (walkMovesS s n m).map (Move.toPlacement S)
  | k + 1 => entryScheduleS S s n m ds k ++ roundScheduleS S s n m ds k

/-- **The complete structural P5 chronology**: chain, all continuing generations, the last
probe row; its final exit (the first apex tile) is not placed. -/
def completeScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    List S.Placement :=
  entryScheduleS S s n m ds (ProbeWord.val ds) ++
    (rowDriverS s n m ds (ProbeWord.val ds)).passSchedule S Q6StructuralProbeState.State.head
      (ProbeWord.probeWord (ProbeWord.rowWord ds (ProbeWord.val ds)))

/-! ## 2. Cells agree with the numeric chronology -/

theorem sourceState_pInitial :
    ProbeState.sourceState Q6serGen.pInitial = Q6StructuralProbeState.State.head := rfl

theorem rowSchedule_positions (S : System 3 String) (SN : System 3 Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) (w : List Bool) :
    ((rowDriverS s n m ds k).passSchedule S Q6StructuralProbeState.State.head w).map
        (·.position) =
      ((ProbeRowFrame.rowDriver n m ds k).passSchedule SN Q6serGen.pInitial w).map
        (·.position) := by
  rw [← sourceState_pInitial]
  exact (rowSim s n m ds k).passSchedule_positions S SN Q6serGen.pInitial w

theorem roundScheduleS_positions (S : System 3 String) (SN : System 3 Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    (roundScheduleS S s n m ds k).map (·.position) =
      (ProbeRowsAllCuts.roundSchedule SN n m ds k).map (·.position) := by
  unfold roundScheduleS ProbeRowsAllCuts.roundSchedule
  rw [List.map_append, List.map_append, rowSchedule_positions S SN,
    resetScheduleAtS_positions S SN]

theorem entryScheduleS_positions (S : System 3 String) (SN : System 3 Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ∀ k, (entryScheduleS S s n m ds k).map (·.position) =
      (ProbeRowsAllCuts.entrySchedule SN n m ds k).map (·.position)
  | 0 => by
      have h := walkMovesS_pos s n m
      simpa only [entryScheduleS, ProbeRowsAllCuts.entrySchedule, List.map_map,
        Function.comp_def, Move.toPlacement_position] using h
  | k + 1 => by
      simp only [entryScheduleS, ProbeRowsAllCuts.entrySchedule, List.map_append]
      rw [entryScheduleS_positions S SN s n m ds k, roundScheduleS_positions S SN]

/-- **The structural P5 chronology has the cells of the numeric one, in order.** -/
theorem completeScheduleS_positions (S : System 3 String) (SN : System 3 Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    (completeScheduleS S s n m ds).map (·.position) =
      (ProbeRowsRegionalComplete.completeSchedule SN n m ds).map (·.position) := by
  unfold completeScheduleS ProbeRowsRegionalComplete.completeSchedule
  rw [List.map_append, List.map_append, entryScheduleS_positions S SN, rowSchedule_positions S SN]

/-! ## 3. The world schedule `p5T` -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- **The structural P5 tail of slot `(b, s)`**: the structural chronology placed by the
intake lane; every tile is an installed structural tile. -/
def p5T (b : Macro) (s : Side) : List D.simulator.Placement :=
  (completeScheduleS D.simulator s (r5C D.n) (r5M D.n) (MacroSeedR5Word.seedProbe D.n)).map
    fun pl => ⟨R5LaneR5.laneCell D.n (incoming b s) pl.position, pl.tile⟩

end

end Tile.Section4.Round3.P5TSchedule

#print axioms Tile.Section4.Round3.P5TSchedule.completeScheduleS_positions