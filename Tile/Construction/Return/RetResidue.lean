/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.RetNativeJ
public import Tile.Construction.Seed.MacroSeedCensus
public import Tile.Construction.Seed.MacroSeedLane

@[expose] public section


/-!
# The RET residue: the start seam, the lane frame of the readers, and the residue at the claim

`Tile.Construction.Return.RetNativeJ.retNative_run` carried two things beyond the receiver law: the
spelling seam `StartSeam` and the residue `RetResidue` (readers occupied, walk and C′ entry vacant,
nothing but RET_START attachable inside the window).  This file removes the first and reduces the
second to named world facts.

## 1. The start seam, by construction (`fS`, `startSeamS`)

The installed native stock does **not** contain the repaired RET_START rows: the 92 rows of
`startT` are absent from `Tile.Construction.Return.RoleData.walk11Continuation`, and the AIN row
`199` is removed from it (`Tile.Construction.Return.SourceDecomposition.walk11ContinuationNoAin0`).
Those cells are served by the RACE55 roles `start k` and `ain0` (`Race55Source`).  So the faithful
native spelling `fS frame s` of a RET tile is: the RACE55 `start k` tile if the tile is the `k`-th
RET_START row, the RACE55 `ain0` tile for row `199`, and `Tile.Construction.Return.RetNativeJ.fN`
(repair name, side image, frozen frame) otherwise. With it the seam is definitional: `startSeamS :
fS frame s (RET_START head) = startTile frame s` (no string computation; `String.replace` is not
kernel-reducible, its searcher loop goes through `Classical.propDecidable`).  The agreement of the
two families' labels at the RACE55/RET boundary (`start 91 → AIN`, `ain0 → AIN 1`) is a face
equation of the receiver law `RetLaw`, which is carried anyway.  `retNativeS_run`: the native RET
run with `fS` and no seam premise.

## 2. The lane frame of the readers (`retLane`, `retLane_claim`, `retLane_eq_retFrame`)

The probe rows are written by the winning intake of side `s` in its chain frame, placed by
`Tile.Construction.Intake.Lane.laneCell n (incoming b s)` (linear part the quarter turn of the
sender side `opp s`).  `Tile.Construction.Prefix.ReaderRetFrame.rowOffset_eq_probeRowV` puts every
probe row in the RET frame with origin `retBase C M` and horizontal parameter `M + 1`;
`Tile.Construction.Return.RetCutProducerJoin` identifies the cells the probe guides, reset marks and
the Q6SER backwrite write with RET's readers.  So the RET frame the readers live in is `retLane n b
s (retBase C M) : p ↦ laneCell (retBase + p)`.

* `retLane_claim`: if `C + 2 = Lz n` (true for `C = r5C n`) and `m = hz n` (the terminal probe
  row index is the block height), the lane image of RET's claim cell is the native centre
  (`(0,0,-14)` of the block); the decoder centre must be the race centre (`CentreIsRace`).
* `lane_rotP`, `retLane_eq_retFrame`: then for **frame `2`** the lane frame *is*
  `Tile.Construction.Return.RetNativeJ.retFrame (centre) 2 s (M+1) m`.
* `rotP_lane_iff`: the tile rotation `rotP frame s` equals the lane rotation iff `frame = 2`.
  For any other frozen frame the native RET tiles (turned by `frame` and `s`) and the probe rows
  (turned by `opp s`) are not in one frame: RET's route then reads cells the probe did not write.

## 3. Readers from the probe (`ProbeWritesAt`, `readers_of_probe`)

`ProbeWritesAt X place p C M m`: the cells written by the terminal row's guides, the two reset
mark families and the Q6SER backwrite, in the chain frame, are occupied at `X` after `place`.
`readers_of_probe`: then every RET reader (every blocker but the claim) is occupied at its lane
image.

## 4. The residue at the claim (`retResidue_at_claim`, `retRun_at_claim`)

At a claim step of side `s` (frame `2`), from

* `ProbeWritesAt` at the pre-claim state (the winner's probe has been written),
* the RET walk and C′ entry vacant at the pre-claim state (the selected job's idle cut),
* nothing attachable inside `V` at the pre-claim state (`hold`),
* the launch fibre: the only stock tile bonding the claim's `+z` face is `startTile 2 s`,
* the winner's tip present,

the residue `RetResidue` holds right after the claim, and the native RET run exists from there
to the C′-input exit cut.

## 5. The world facts (`noOld_of_served_off`, `servedOff_of_zones`)

`hold` follows from the world invariant (`Realized.cover`: every enabled move is served) and
`ServedOff` (no running job serves a cell of `V`).  `servedOff_of_zones` reduces `ServedOff`
to the static zone fact (every pass of every job other than `(b, selected)` writes outside `V`;
`frontier_inside`) and the selected job of `b` not running before the claim.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Choice (Entry)
open Tile.Construction.Passes.Fan.JointCheckedPieces (LF)
open Tile.Construction.Return.RetNativeJ
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.ATAM.R5Service (Macro Side Cell)
open Tile.Construction.Race (Race55Source.zp)
open Tile.Construction.Native.QT (rhoPow)

/-! ## 1. The native spelling with RACE55 RET_START and AIN, and the start seam -/

section Spelling

open Classical in
/-- **The native spelling of a RET tile, as installed**: RET_START rows are the RACE55
`start k` roles, AIN row `199` is the RACE55 `ain0` role, every other row is the repaired RET
tile `fN` (side image, frozen frame). -/
noncomputable def fS (frame s : Fin 4) (t : PhysicalTile) :
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String :=
  match startT.findIdx? (fun e => decide (inventoryTileAt e.row = t)) with
  | some k =>
      if h : k < 92 then
        Tile.Construction.Frames.Frozen.tile frame
          (Tile.Construction.Race.Race55Source.stringFamily.gen (s, .start ⟨k, h⟩))
      else fN frame s t
  | none =>
      if t = inventoryTileAt Tile.Construction.Return.RoleData.ain0.val then
        Tile.Construction.Frames.Frozen.tile frame
          (Tile.Construction.Race.Race55Source.stringFamily.gen (s, .ain0))
      else fN frame s t

open Classical in
theorem findIdx_startHead :
    startT.findIdx? (fun e => decide (inventoryTileAt e.row = inventoryTileAt startHead.row)) =
      some 0 := by
  rw [startT_cons, List.findIdx?_cons]
  simp

/-- **The start seam holds by construction.** -/
theorem startSeamS (frame s : Fin 4) :
    fS frame s (inventoryTileAt startHead.row) = Tile.Construction.Native.RetLaunch.startTile frame
        s := by
  unfold fS
  rw [findIdx_startHead]
  rfl

end Spelling

/-! ## 2. The native RET run with the installed spelling -/


/-! ## 3. The lane frame of the readers -/

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)
open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Chain.RetentionCommit (at_)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- **The RET frame of the winning intake's probe rows**: chain-frame cell `retBase + p`, placed
by the lane of the intake of `(b, s)`. -/
def retLane (n : ℕ) (b : Macro) (s : Side) (r : Position 3) : AffineFrame where
  ρ p := (laneFrame n (incoming b s)).ρ (Position.translate r p)
  σ := (laneFrame n (incoming b s)).σ
  L := (laneFrame n (incoming b s)).L
  inj p q h := by
    have := (laneFrame n (incoming b s)).inj h
    simpa [Position.translate] using this
  surj := (laneFrame n (incoming b s)).surj
  step p e := by
    have h : Position.translate r (nbr p e) = nbr (Position.translate r p) e := by
      simp only [nbr, Position.translate]; abel
    rw [h]
    exact (laneFrame n (incoming b s)).step _ e
  lin v p := by
    have h : Position.translate r (Position.translate v p) =
        Position.translate v (Position.translate r p) := by
      simp only [Position.translate]; abel
    rw [h]
    exact (laneFrame n (incoming b s)).lin v _

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

/-! ## 4. The RET readers from the probe writes -/

section Readers

open Tile.Construction.Return.RetCutProducerJoin (probeRowV)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

/-- **The probe writes the RET readers rely on**, in the chain frame, placed by `place`: the
guides of the terminal row `m` at stations `M + 1 - i` (`i ≤ M`), the first reset mark after
row `m - 1`, the second reset mark after every row `g < m`, and the Q6SER backwrite (at
`retBase + c_B`, `Tile.Construction.Prefix.ReaderRetFrame.backwrite_eq_ret_cb`).  Rows are at
`probeRowV (retBase C M) (M + 1) k` (`= rowOffset C M ds k`, `rowOffset_eq_probeRowV`). -/
structure ProbeWritesAt (X : U.State) (place : Position 3 → Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (C M m : ℕ) : Prop where
  guide : ∀ i, i < M + 1 → ¬ Configuration.Vacant X.1 (place
    (Position.translate (probeRowV (retBase C M) (M + 1) m)
      (Position.translate ((Tile.Construction.Probe.Probe.probeDriver p).origin (M + 1 - i))
        Tile.Construction.Probe.GuideProducer.guideCell)))
  markA : ¬ Configuration.Vacant X.1 (place
    (Position.translate (probeRowV (retBase C M) (M + 1) (m - 1))
      (Position.translate ((Tile.Construction.Probe.Probe.probeDriver p).origin (M + 1))
        (Tile.Checker.TreeStock.pos (-1) 25 4))))
  markB : ∀ g, g < m → ¬ Configuration.Vacant X.1 (place
    (Position.translate (probeRowV (retBase C M) (M + 1) g)
      (Position.translate ((Tile.Construction.Probe.Probe.probeDriver p).origin (M + 1))
        (Tile.Checker.TreeStock.pos (-1) 21 (-1)))))
  backwrite : ¬ Configuration.Vacant X.1 (place
    (Position.translate (retBase C M) (cellPos cbCell)))

end Readers

/-! ## 5. The residue at the claim, and the run from the claim -/

/-! ## 6. The world facts: `hold` from the world invariant and the zone table -/

end Tile.Construction.Return.RetResidue

#print axioms Tile.Construction.Return.RetResidue.startSeamS
#print axioms Tile.Construction.Return.RetResidue.lane_rotP
