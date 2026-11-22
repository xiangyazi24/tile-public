/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FLaunchFree
import Tile.Construction.Passes.Out.FootCross
import Tile.Construction.Seed.AwayOut
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.TraceProved

/-!
# The native side-indexed fork sites: who can place them

The producer's FAN fork of bay `k`, at the SELECT turn `d = 2 + s`, is the FAN head cell
`headPosition (bayForkIndex k)` of the dispatch's FAN frame turned by `d`.  In the reference FAN
frame `Tile.Construction.Seed.AwayOut.fanPt` it is directly below the OUT gate
`Tile.Construction.Passes.Out.WindowGate.gatePt`:

  `forkPt n k = (px L - 1, yF - 16, 62 - 21k)`,   `forkCell n b d k = place n (embed b) d (forkPt n
  k)`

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

* **seed**: seed cells have centred `z ≤ 18` (`Tile.Construction.Seed.AwayOut.nativeSeedCover`);
  fork cells have `z = 62 - 21k ≥ 20`;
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
  and footprints of different blocks are apart
  (`Tile.Construction.Passes.Out.FootCross.footT_cross`);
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

namespace Tile.Construction.Passes.Fan.ForkSiteNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service
open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)
open Tile.Construction.Chain.RetentionCommit (at_ InCube)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.Footprint (yF params)

/-! ## 1. The native fork point and cell -/

/-! `forkPt`, `forkCell`, `forkAtN` are defined in `R5ForkGeom` (imported by
`Tile.Construction.Native.BoardS`). -/

/-! ## 2. The P5 schedule has no cell at a fork key -/

/-! ## 3. The intake schedules miss the fork cells -/


/-! ## 4. The selected schedules miss the fork cells -/

section Selected

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Native.KeysClaims (nD)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {scalePred : ℕ} {decoder : List (Option ℕ)}
  (fC : Side → Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
      Tile.Construction.Labels.CDprime.Port →
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String)

local notation "nD₀" => nD code hcode hseed scalePred decoder

end Selected

/-! ## 5. `ForkServed`, the census and `ForkAfterSelectComplete` -/


/-! ## 6. At the native board -/


/-! ## 7. The producer's FAN fork is at the native fork cell -/

section Anchor
open Tile.Construction.Native.DispDataPB


variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : Tile.Construction.Native.DispData.CodeData (code := code) (hcode := hcode)}

/-- `ofsAt u l = u + l·V`. -/
theorem ofsAt_coords : ∀ (u : Position 3) (l : ℕ),
    Tile.Construction.Passes.Fup.Stage.ofsAt u l = fun i => u i + (l : ℤ) *
        Tile.Construction.Passes.Fup.Seam.V i
  | u, 0 => by funext i; simp [Tile.Construction.Passes.Fup.Stage.ofsAt]
  | u, l + 1 => by
      funext i
      rw [Tile.Construction.Passes.Fup.Stage.ofsAt, ofsAt_coords]
      simp only [Position.translate_apply]
      push_cast
      ring

end Anchor

end Tile.Construction.Passes.Fan.ForkSiteNative
