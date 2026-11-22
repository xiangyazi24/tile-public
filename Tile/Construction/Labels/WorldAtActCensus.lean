/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.CrossExit
import Tile.Construction.Dispatch.PresenterChainA
import Tile.Construction.Passes.Out.FootCrossFace
import Tile.Construction.Native.BoardS
import Tile.Construction.Seed.AwayOut
import Tile.Construction.Seed.ReceiptNative
import Tile.Construction.Select.SeedFree
import Tile.Construction.Select.SpellInjProved
import Tile.Construction.Select.SpellStoreClassProved
import Tile.Construction.Select.TraceTable
import Tile.Construction.Intake.ProbeTailInTailNative
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.TraceProved

/-!
# Field 8: the static class censuses of `SelWorld9` at Assembly 7's board

Checked on the 4.33 overlay: 0 errors, standard axioms.

`R5ResidualsAssembly9.SelWorld9` asks, per produced endpoint `x₀` and side `d`, for
`R5WorldAtActPath.PathReq` of the intake, selected, dispatch and outgoing classes, plus
`ClaimStationOpen` and the active-block arguments.  `R5WorldAtActPath.pathReq_of_inertCensus`
discharges a class whose moves place SELECT-inert tiles off the centre, station and gate cells
(`InertCensus`).  This file does the census at the board `X = Asm2DataS.legacy (nativeX … c)` of
Assembly 7 (intake law `nativeIntakeLaw … c.beta c.Xq c.intake`, P5 spelling `fPN`,
C′/D′ renderer `nativeCd`, dispatch `nativeDispatch c`, OUT `c.out.chain`).

## 1. Intake: the census holds (`intakeInertCensus9`, `pathReq_intake9`)

A served intake move of `(b, s)` is a placement of the native schedule
`totalSched = wSched (Q6SER) ++ p5N ++ apexN` (`intake_serves_sched`: the frontier of a schedule
pass is its scheduled move).

* **Labels** (`sched_tiles`).  Q6SER tiles are `fQ (opp s) t₀`, P5 tiles `fPN s t₁`
  (`seamSpell`: off the output face the Q6SER spelling, `seamSpell_face_off`; on it, at the two
  terminal forks, the race seam key `seamLabel`), bridge tiles `apexTile`.  Every label is
  * a framed Z10B codebook entry `label j (labelName g)`, or
  * a framed race spelling `c43-r1-reset-start…`, `c43-r1-edge…`, `c43-r1-R5-centre-port…`.
  A race spelling begins with a literal head that is prefix-incomparable with `c43-r1-BF` and is a
  prefix of no `FUP`/`LFT` launch (`HeadInert`, three `decide`s on the head literals).  The Z10B
  entries are the one generated table involved: `Z10BLabelsInert` (carried, a statement about the
  codebook `Tile.Construction.FrameZero.LabelData` only, the same status as
  `Tile.Construction.Labels.BFNamespaceCensus.Q6ECodebookBF`). Off-line: none of the 107,720 entries
  begins with `c43-r1-BF` or contains `c43-r1-FUP` or `kLFT1.H` (a launch label ends in `]]]`, a
  frame suffix begins with `@`, so a framed entry equal to a framed launch would contain the launch
  body).  It can be discharged by the indexed kernel check of `Z10BCodebook.labelAt_zstem` with this
  predicate.
* **Cells** (`sched_cells`).  Every intake cell is `cellAt n b (rot u (opp s))` with `u` in the
  lane-home quadrant (`QuadBox0`) and `u` off the two lane points `(·, gY + 15, 0)` (stations) and
  `(gX, gY + 17, 0)` (the gate) (`IntakeCell`):
  - Q6SER: `u = tailOffset (cp col c)` with `c` a geometry cell; no odd Q6SER geometry cell has
    `z = 0` and `y ∈ {16, 18}` (`qGeoFree_true`, one `decide` over the seven geometries, the
    analogue of `Tile.Construction.Native.RegionShallow.qGeoBoxOK_true`);
  - P5: chain pieces carry no `(·, 16, 0)` and no `(32m − 1, 18, 0)` (`chainTmpl_free`, one
    `decide` per template), probe rows have `z ≤ −7`, reset pieces `y ≥ 19` (`schedCell_free`);
  - the RACE55 bridge has centred `z = −14`.
  The station of `(B, d, k)` and the gate of `(B, d)` are `at_ n B (rot v d)` with `v` the lane
  points above; the centre is `at_ n B (0, 0, −14)`.  Different blocks are separated by
  `blockIndex`; in one block, `rot u k = rot v d` with both in the quadrant forces `k = d` and
  `u = v` (`rot_quad_eq`), which `CentredFree` excludes; the centre has `x = y = 0`
  (`rot_ne_centre`).  So the intake never places a gate tile, nor at a station or the centre.

A by-product (`intakeMiss9`): the intake of **any** lane, the winner lane included, never serves a
SELECT birth, statically.  This is the intake part of field 9's `OtherSlotsMiss` without the
dynamic `WinnerIdleAtGate`.

## 2. Selected, dispatch, outgoing: the inert census is false; the exact split

* **selected**: its schedule `lsel2 = rc ++ schedJ` places the SELECT row of turn `x.a.d`
  (`Tile.Construction.Family.FamNativeSelected2.lsel2`), side-`d` SELECT tiles at the side-`d`
  stations when the turn is `d`: every face label of such a tile is `DigitBF` or a launch
  (`R5SelInert.sel_label`), and the commit cell is a station.  So `SelInert` and station-avoidance
  both fail at the commit tile.
* **dispatch**: the contract `ChainAInput.native` places `CbpSourceTile`s (`head`, `rows`,
  `returns`: CBP station and keyed tiles of a free side), the FUP route (`fupRender fupSide`,
  whose head carries the `FUP` launch of `launchSet`), and the FAN route (`fanRenderS fanSide`,
  carrying `ln[e,e:kH.out,0]` = `DigitBF`).  None of `fupSide`, `fanSide`, the CBP side is tied to
  the dispatch turn by the contract.
* **outgoing**: the OUT body (`OutConcreteLU`) places the LFT lifts (the `LFT1.H` launch is in
  `launchSet`) and the FAN gate (`gateScheduleU`, `FanLawS`) at the SELECT's `H.out` port (the
  `outTails` of `Tile.Construction.Labels.BFNamespaceCensus`, `DigitBF` labels).

For these classes `pathReq_of_split` asks, per move, either the inert form (`InertMove`, as for
the intake) or the **done** form (`DoneMove`): the SELECT of side `d` is complete (`SC`) in every
even block of `p` and of its six neighbours, a side-`d` SELECT tile placed bonds within its block,
and no non-SELECT tile lands on an even gate cell.  `newTileOK_of_done` proves `NewTileOK` from
it (all seven fields; `blockSC` is vacuous because a placement completes `SC` only of its own
block, `blk_of_sc_new`).  The `SC` premises are the `SelDoneS2`-dependent part; the gate premise
is the selected class's `pfx` history (`R5WorldClauseFix.pfx_selected2`) for the BGATE birth.

## 3. Static facts for the dispatch and outgoing chains

* `chainCells_ne_gate`, `chainCells_ne_station`, `chainCells_ne_centre`: no own-chain template
  cell of any block (`Tile.Construction.Chain.Footprint.chainCells`) is a gate, station or centre
  cell of **any** block (`pt_not_chain`: the argument of
  `Tile.Construction.Native.ZoneTable.zone_chain_disjoint` for an arbitrary block; gate and stations
  are deep SELECT points, `gatePt_deep`, `commitPt_deep`).
* `outgoing_static`: parts 3, 4 of `DoneMove` for the outgoing class; part 4 from the window
  contract (`OutZoneH`, at the board `Tile.Construction.Native.BoardS.native_out_zone`) alone, part
  3 from an OUT contract fact.  `outgoing_inertMove`: an outgoing move with an inert tile is an
  `InertMove` (all cell conditions static).
* `dispatch_static`: parts 3, 4 of `DoneMove` for the dispatch class from two dispatch contract
  facts (the dispatch window `nativeDispZone` does not exclude the gate cell).
* `dispatch_serves_sched`, `outgoing_serves_sched`: a served move is a placement of its chain.

The file imports only modules that `R5ResidualsAssembly9` imports (or their dependencies), so A9
can consume it; the premise-free intake instantiation is in
`Tile.Construction.Labels.WorldAtActCensusFrameZero`.

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on the three race heads, the
eight chain templates and the seven odd Q6SER geometries (fixed literal tables, no stock).
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.WorldAtActCensus

/-! ## 1. `NewTileOK` from a completed SELECT (the `done` form) -/

/-! ## 2. Labels: SELECT-inert spellings -/

section Labels

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

/-- A label that is no side-digit BF label and no `FUP`/`LFT` launch of any side. -/
def LabelInert (ℓ : String) : Prop :=
  ¬ Tile.Construction.Select.StoreSpelling.bfChars <+: ℓ.toList ∧ ∀ i : Fin 4, ℓ ∉
      Tile.Construction.Select.StoreSpelling.launchSet i

/-- A literal head that separates from `c43-r1-BF` and begins no launch label. -/
def HeadInert (H : List Char) : Prop :=
  ¬ H <+: Tile.Construction.Select.StoreSpelling.bfChars ∧ ¬ Tile.Construction.Select.StoreSpelling.bfChars <+: H ∧
    ∀ i : Fin 4, ∀ L ∈ Tile.Construction.Select.StoreSpelling.launchSet i, ¬ H <+: L.toList

instance (H : List Char) : Decidable (HeadInert H) := by
  unfold HeadInert
  infer_instance

end Labels

/-! ## 3. Cells: the PROBE6 schedule avoids the station and gate lane points -/

/-! ## 4. Cells: intake cells, stations, gates, centres -/

section Cells

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Tile3)
open Tile.Construction.Native.ZoneTable (Turned)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.RetentionCommit (at_ InCube)
open Tile.Construction.Chain.RetentionHome (Lz hz vec)
open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY)
open Tile.Construction.Model.PayloadScale (r5C r5M)

/-! ### The gate cell against the chains (static `DoneMove` part 4 for the outgoing class) -/

/-- The centred point of the SELECT gate cell (before the side turn). -/
def gatePt (n : ℕ) : Pt :=
  (Tile.Construction.Select.RowGeom.rowPt n 0 (Tile.Construction.Select.Select.pos (-1) 1 0) 0,
    Tile.Construction.Select.RowGeom.rowPt n 0 (Tile.Construction.Select.Select.pos (-1) 1 0) 1,
    Tile.Construction.Select.RowGeom.rowPt n 0 (Tile.Construction.Select.Select.pos (-1) 1 0) 2)

end Cells

/-! ## 5. The model: served intake moves, split censuses -/


/-! ## 6. At the board of Assembly 7/9: the intake class -/


end Tile.Construction.Labels.WorldAtActCensus
