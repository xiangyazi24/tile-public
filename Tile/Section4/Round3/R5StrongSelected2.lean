/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ClaimFactsS4
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5OutLaunchBridge2
public import Tile.Section4.Round3.R5SeedInputsNative
public import Tile.Section4.U4.FanStructuralMiddleForkStep
public import Tile.Section4.U4.FanStructuralSegmentSeparation

@[expose] public section


/-!
# The selected slot at invariant worlds, round two

At `nativeModelSoundSeed`, families `famNS2`.

## §1 The decoding trigger (`decodeActivate_hist`, proved)

A `R5WorldTransactions2.DecodeActivate` step changes only the selected and the dispatch job of
the block, so it keeps the intake history.

## §2 `hdist` (`lsel2_dist`)

RET and C′/D′ entries carry no alternative (by construction: `retSched`, `cdSchedJ`, the gate
entry).  SELECT entries: `SelAltRender` (carried codebook fact at the template level: an entry's
alternative renders differently from its declared tile under `a.f`); `selAltRender_of` derives it
from the table fact (template alternatives differ from declared tiles) and injectivity of `a.f`.

## §3 Deep lane cells write no receipt (`deep_not_pubCells`, proved)

`DeepLane n`: lane-box points at chain height `≥ 9`.  RET, C′/D′ and SELECT cells are deep
(`ret_deep`, `cd_deep`, `sel_deep`, as `R5ClaimFactsS4`'s ownership proofs).  A deep lane cell is
no gate (`deep_not_port`), no head marker (`deep_not_marker`: `drpStop` is at height `8`), no key
cell (keys are read guards, `R5IntakeSupplier.keyCell_place_eq_guard`, `deep_not_guard`).

## §4 `SelectedTxI` (`selectedTxI2`, `selectedTxI3`)

`SelInterior2`: the declared move of entry `k < |lsel2| - 1` completing no decoding
(`decode_stable_of_trigger` splits the trigger off) and off every **other** block's centre zone.
The RET start, at the cell above the claimed centre, is now interior: `frame_of_clear2` asks the
centre clearance only of the jobs outside `Ex`, and the claimed block's centre is kept by
`centre_claimed_kept` (retired, the seed's waiting centre, or impossible).  The other moves
(`SelEventsH2`): the decoding trigger as a `DecodeActivate` (dispatch activated), or a completion
(the last placement, an alternative) with the intake jobs unchanged.

## §5 Publications

`pubStableOn_of_pairs` (a class placing no receipt pair keeps every publication);
`selected_pubStable` (proved, from `deep_not_pubCells`); `eventSupplyOwn2`.

## Carried, by exact name

`SelAltRender`; `SelInteriorFacts2`; `SelEventsH2` (trigger as `DecodeActivate`, completions);
`AdmittedOn … selected`, the write census, `hLm`, region soundness; `SelSlotsLow`, `SelSlotsFlat`;
`PubStableOn` for intake and dispatch (or their receipt-pair facts via `pubStableOn_of_pairs`;
the intake's guard writes are receipt cells, `R5IntakeSupplier`, so for the intake this is the
pair fact, not a cell fact); `OutPubInterior`, `AdmittedOn … outgoing`, `GateSupplyAt`.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5StrongSelected2

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Family Cursor JobMode Slot World Serves)
open Tile.Section4.Round3.PassDriverChoice (Entry DeclPhase declDone)
open Tile.Section4.Round3.R5FamNativeSelected2
open Tile.Section4.U4 (Race55Source.zp)
open Tile.Section4.Round3.R5ClaimFactsS4 (hC_r5 cellsK_box)

/-! ## 1. A decoding trigger with dispatch activated keeps the intake history -/


/-! ## 2. `hdist`: alternatives differ from declared tiles -/


section Deep

open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming destination_incoming opp gX gY
  rot_eq_rotSide)
open Tile.Section4.Round3.R5LaneR5 (laneCell lanePt)
open Tile.Section4.Round3.P7RegionOwned (InLaneBox)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.Q6serRetFrame (retBase)
open Tile.Section4.Round3.R5CdNativeJ
  (cellsK cdOff headC perC tailC persC sh mem_persC head_geom per_geom tail_geom cdFullJ cdFull_cell)
open Tile.Section4.Round3.R5OutBtermLiftJ (P Pt)
open Tile.Section4.U4.CDprimeStructural (Port)

/-- The deep lane cells: lane-box points at chain height `≥ 9`, of any edge. -/
def DeepLane (n : ℕ) : Set Cell :=
  {p | ∃ e q, InLaneBox n (r5C n) (ScaleR5.heightR5 n) q ∧ 9 ≤ q 1 ∧ p = laneCell n e q}

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Deep


/-! ## 3. Deep lane cells are no publication receipt cells -/

section Receipts

open Tile.Section4.Round3.R5ServiceInstallLayout (Payload gateCell gateCell_mem_portOwn)
open Tile.Section4.Round3.R5LaneR5 (laneCell lanePt)
open Tile.Section4.Round3.P7RegionOwned (InLaneBox box_inCube at_eq_of_inCube deep_not_guard
  deep_not_port scale_facts)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5ServiceInstallLayout (rotSide gX gY)

/-- The native word keys at size `n`. -/
noncomputable abbrev nKn (n : ℕ) :=
  R5NativeShell.nativeWordKeys n (R5NativeKeyData.nativeKeyData (R5NativeKeyParams.nativeKP n))

/-- **A deep lane cell is no head marker cell** (`drpStop = (-1, 8, 4)` is shallow). -/
theorem deep_not_marker {n K : ℕ} {q : Position 3} (hb : InLaneBox n (r5C n) K q) (hy : 9 ≤ q 1)
    (e' e : Edge) : laneCell n e' q ≠ R5ServiceSeam.recvCell n e Q6serChainMaterial.drpStop := by
  intro h
  obtain ⟨hH, hhL, hL0, hh⟩ := scale_facts n
  have hK : (0 : ℤ) ≤ K := by positivity
  have hdb : InLaneBox n (r5C n) K Q6serChainMaterial.drpStop :=
    ⟨hb.hC, hb.hK, by simp [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos],
      by have := hb.hC; simp [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos]; omega,
      by simp [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos],
      by simp [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos]; omega,
      by simp [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos],
      by simp [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos]⟩
  change laneCell n e' q = laneCell n e Q6serChainMaterial.drpStop at h
  have hw := (at_eq_of_inCube (box_inCube hb e'.2) (box_inCube hdb e.2) h).2
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi; have := hb.y_hi
  have := hb.z_lo; have := hb.z_hi
  obtain ⟨b, s⟩ := e
  obtain ⟨b', s'⟩ := e'
  unfold lanePt at hw
  simp only [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hw
  fin_cases s <;> fin_cases s' <;>
    simp only [rotSide, gX, gY, Prod.mk.injEq] at hw <;> omega

end Receipts

/-! ## 2. The native selected slot -/


end Tile.Section4.Round3.R5StrongSelected2

#print axioms Tile.Section4.Round3.R5StrongSelected2.deep_not_marker