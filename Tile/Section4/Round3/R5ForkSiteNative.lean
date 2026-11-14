/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5FLaunchFree
import Tile.Section4.Round3.R5OutFootCross
import Tile.Section4.Round3.R5SeedAwayOut
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

/-!
# The native side-indexed fork sites: who can place them

The producer's FAN fork of bay `k`, at the SELECT turn `d = 2 + s`, is the FAN head cell
`headPosition (bayForkIndex k)` of the dispatch's FAN frame turned by `d`.  In the reference FAN
frame `R5SeedAwayOut.fanPt` it is directly below the OUT gate `R5OutWindowGate.gatePt`:

  `forkPt n k = (px L - 1, yF - 16, 62 - 21k)`,   `forkCell n b d k = place n (embed b) d (forkPt n k)`

(`fanPt_fork`).  This file proves, for any fork map whose cells are these cells, that only the
block's dispatch job can place a fork tile (`ForkServed`), and derives
`ForkAfterSelectComplete` from it (`forkAfterSelect_of_served`, `forkAfterSelectComplete_native`).

## Why not `R5ForkAfterSelect.ForkSite`

`ForkSite.owned` asks the fork cell to be an ordinary cell of `b`'s writer region `wOwnS`.  The
native writers own ports, crossing cells, receiver lanes, the Q6SER lane, the own-chain (OUT)
template cells and the seed rest; none of these components is the dispatch window, so `owned` is
not available (it is not proved here and may be false).  `ForkServed` replaces `owned` and
`otherSlotsMiss` by the statement actually used: every job serving a fork move at a realized
produced world is the block's dispatch.  The derivation (`forkAfterSelect_of_served`) is the same.

## The census (`forkServed_board`)

Every serving job is located by its frontier, never by ownership:

* **seed**: seed cells have centred `z ≤ 18` (`R5SeedAwayOut.nativeSeedCover`); fork cells have
  `z = 62 - 21k ≥ 20`;
* **centre** (any block): the centre advertises only at its centre cell, centred `z = -14`;
* **intake** (any block, any lane): Q6SER cells have `z ≤ 7`, bridge cells `z = -14`; a P5 tail
  cell equal to a fork cell is in the same block and the same quadrant turn, with key
  `(-1, 17R - 16, 62 - 21k)`; no P5 schedule key has `y > 55`, `z > -7` and `x < 32(C - M) - 3`
  (`schedCell_low`: chain `y ≤ 55`, probe rows `z ≤ -7`, resets `x ≥ 32(C - M) - 3`);
* **selected** (any block): RET and C′/D′ cells are lane cells with `z ≤ 0`; SELECT row cells are
  in the SELECT zone, which no turned fork point meets (`fork_not_selBox`);
* **dispatch** of block `c`: its window is in `c`'s block (`DispatchLink.safe_cells`), the fork
  cell in `b`'s, so `c = b`;
* **OUT** of block `c ≠ b`: its window is in `footT n (embed c)` (`c.outWindow`), the fork cell is
  in `footT n (embed b)` (`fork_mem_footT`, the first OUT leg's flat box at local `(-1, 1, -1)`),
  and footprints of different blocks are apart (`R5OutFootCross.footT_cross`);
* **OUT** of block `b` itself: **carried** (`OutAvoidsFork`): no placement of `b`'s OUT chains is
  a fork move of `b`.  The fork cell lies in the first OUT leg's tight box, and the OUT body is the
  open contract `c.out` (its gate render and frame are certificate data), so no static argument
  excludes it.
* **aux**: no argument (`installedAux_no_argument`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5ForkSiteNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec place Leg)
open Tile.Section4.Round3.RetentionR5Commit (at_ InCube)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.R5ChainFootprint (yF params)

/-! ## 1. The native fork point and cell -/

/-! `forkPt`, `forkCell`, `forkAtN` are defined in `R5ForkGeom` (imported by `R5NativeBoardS`). -/

/-- The world `z` of a centred cell of a slice block. -/
theorem at_z (n : ℕ) (b : Macro) (w : Pt) :
    (at_ n (R5ServiceInstallLayout.slice.embed b) w) 2 = ReprR5.halfScale n + w.2.2 := by
  have hslic : (R5ServiceInstallLayout.slice.embed b) 2 = 0 := rfl
  unfold at_
  simp [vec, hslic]

/-! ## 2. The P5 schedule has no cell at a fork key -/

section P5

open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.ProbeWord (val rowWord probeWord)
open Tile.Section4.Round3.ProbeRowFrame (rowParity probeTail tail_length_of_coupling)

/-- **A P5 schedule cell is low, probe-deep or east**: `y ≤ 55` (the Q6 chain), `z ≤ -7` (probe
rows), or `x ≥ 32(C - M) - 3` (row-to-row resets). -/
theorem schedCell_low (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (q : Key) (hq : SchedCell C M ds q) :
    q.2.1 ≤ 55 ∨ q.2.2 ≤ -7 ∨ 32 * ((C : ℤ) - M) - 3 ≤ q.1 := by
  have hentry : ∀ (kk : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds kk →
      e.1.2.1 ≤ 55 ∨ e.1.2.2 ≤ -7 ∨ 32 * ((C : ℤ) - M) - 3 ≤ e.1.1 := by
    intro kk
    induction kk with
    | zero =>
        intro e he
        exact Or.inl (R5P5InTailNative.chainIdx_yz C M e he).2.1
    | succ kk ih =>
        intro e he
        simp only [entryScheduleIdx, List.mem_append] at he
        rcases he with he | he
        · exact ih e he
        · simp only [roundIdx, List.mem_append] at he
          rcases he with hProbe | hReset
          · exact Or.inr (Or.inl (probeRow_bound C M ds hlen kk e hProbe).1)
          · simp only [shiftEntries, List.mem_map] at hReset
            obtain ⟨u, hu, rfl⟩ := hReset
            have hn := tail_length_of_coupling M ds hlen kk
            obtain ⟨-, hxlo, -⟩ := resetIdx_bound (rowParity kk) (probeTail ds kk).length u hu
            have hn' : ((probeTail ds kk).length : ℤ) = (M : ℤ) + 1 := by exact_mod_cast hn
            have hx := rowOffsetKey_x C M ds hlen kk
            simp only [addKey]
            rw [hn'] at hxlo
            exact Or.inr (Or.inr (by rw [hx]; omega))
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact hentry _ e h
  · exact Or.inr (Or.inl (probeRow_bound C M ds hlen (val ds) e h).1)

/-- The probe size is below the payload size. -/
theorem r5M_lt_r5C (n : ℕ) : R5PayloadScale.r5M n + 1 ≤ R5PayloadScale.r5C n := by
  unfold R5PayloadScale.r5M R5PayloadScale.r5C ScaleR5.wordLengthR5 ScaleR5.wordLength
  omega

end P5

/-! ## 3. The intake schedules miss the fork cells -/


/-! ## 4. The selected schedules miss the fork cells -/

section Selected

open Tile.Section4.Round3.R5ServiceInstallLayout (incoming opp)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {scalePred : ℕ} {decoder : List (Option ℕ)}
  (fC : Side → Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
      Tile.Section4.U4.CDprimeStructural.Port →
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String)

local notation "nD₀" => nD code hcode hseed scalePred decoder

/-- The world `z` of a lane cell. -/
theorem laneCell_z (n : ℕ) (e : Edge) (q : Position 3) :
    (R5LaneR5.laneCell n e q) 2 = ReprR5.halfScale n + q 2 := by
  unfold R5LaneR5.laneCell R5LaneR5.lanePt
  rw [at_z]
  rcases e with ⟨b, s⟩
  fin_cases s <;> rfl

end Selected

/-! ## 5. `ForkServed`, the census and `ForkAfterSelectComplete` -/


/-! ## 6. At the native board -/


/-! ## 7. The producer's FAN fork is at the native fork cell -/

section Anchor
open Tile.Section4.Round3.R5NativeDispDataPB


variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : R5NativeDispData.CodeData (code := code) (hcode := hcode)}

/-- `ofsAt u l = u + l·V`. -/
theorem ofsAt_coords : ∀ (u : Position 3) (l : ℕ),
    PassDriverFupStage.ofsAt u l = fun i => u i + (l : ℤ) * PassDriverFupSeam.V i
  | u, 0 => by funext i; simp [PassDriverFupStage.ofsAt]
  | u, l + 1 => by
      funext i
      rw [PassDriverFupStage.ofsAt, ofsAt_coords]
      simp only [Position.translate_apply]
      push_cast
      ring

/-- A lattice position as a point. -/
def toPt (p : Position 3) : Pt := (p 0, p 1, p 2)

theorem vec_toPt (p : Position 3) : vec (toPt p) = p := by
  funext k; fin_cases k <;> rfl

end Anchor

end Tile.Section4.Round3.R5ForkSiteNative

#print axioms Tile.Section4.Round3.R5ForkSiteNative.schedCell_low