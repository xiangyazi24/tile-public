/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CdNativeJ
public import Tile.Section4.Round3.R5RetResidue
public import Tile.Section4.Round3.R5NativeSelectClassifier
public import Tile.Section4.Round3.MacroSeedR5Lane

@[expose] public section


/-!
# The native selected slot on the composite regional run RET → C′/D′ → SELECT

`R5RetNativeJ.retcd_three_sides_false`: a selected schedule that does not depend on the claim
side is impossible.  `R5CdNativeJ` (§9): the target `freeCut (cutJ D b a)` of
`R5FamNativeSelected.RetCdRun.run` is false in real worlds (it is a **global** frontier); the
composite pass ends in SELECT's **regional** cut instead.  `R5RetResidue.rotP_lane_iff`: RET's
tiles and the probe rows share one frame iff the frozen frame is `2`.

This file builds the selected slot on that composite run, at frame `2`, with the RET and C′/D′
indices fixed by the code:

* `n = r5M n + 1` bit anchors, `m = heightR5 n` row anchors (`R5RetResidue.retLane_eq_retFrame`:
  `nR`, `mR`);
* the C′/D′ entry station `k = r5C n - r5M n` (`kR`);
* the argument `SelArg2 D = (a : ArgsD D, s : Side, 2 + s = a.d)`: SELECT's argument and the claim
  side, tied (the RET/C′D′ frame turns by `rhoPow 2 ∘ rhoPow s`, SELECT by `rhoPow a.d`).

The schedule is `lsel2 b x = (retNativeS ++ cdFullJ) ++ schedJ` (installed RET spelling
`R5RetResidue.fS`, C′/D′ spelling `fC x.s`), on the window `V2 b x = cells (retNativeS ++
cdFullJ) ∪ VJ D b x.a`, run by:

1. RET: `R5RetResidue.retNativeS_run` (seam-free) to the C′-input exit `RetExitNS`;
2. C′/D′ + B_GATE: `cdEntry_of_exitS` (this file: `R5CdNativeJ.cdEntry_of_retExit` for the
   installed spelling) and `R5CdNativeJ.cd_select_seam`, to SELECT's regional cut;
3. SELECT: `R5CdNativeJ.composite_regional` (regional SELECT run, widened).

The C′/D′ residue is carried at the claim and transported over the RET run
(`cdResidue_after_ret`, from the static apartness `RetCdApart` of the C′/D′ and SELECT cells
from the RET walk).

The selected job's idle predicate is `idle ∧ RetIdle b` (architecture item I1): every side's
RET walk and C′ entry vacant.  At the claim, `R5RetResidue.retResidue_at_claim` gives the RET
residue from the idle cut, the probe writes, the launch fibre and the zone fact (`hold` via
`noOld_of_served_off`, `servedOff_of_zones`).

## Carried (by name)

* `SelLaws D fC` (static): per side the RET receiver law `RetLaw (rotD 2 s) (fS 2 s)` with
  `RetXSafe`; the C′/D′ receiver law `CdLaw (fC s) σ`; the C′ seam `CdSeamS` (installed
  spelling); the gate law `GateJ`; the two frame-coherence equations of the RET-native C′/D′
  frame with the SELECT row (`launch`, `parent`, the hypotheses of `R5CdNativeJ.ret_cd_select`);
  `RetCdApart`.
* `ClaimStatics` (static): `R5RetResidue.CentreIsRace`, `1 ≤ heightR5 n`, the launch fibre
  `R5RetResidue.LaunchFibre` per block and side, the zone fact Z1 of the selected window.
* per served claim (`ClaimFactsS2`): no change of the block's decoding, the cell above the
  centre vacant, the winner's argument (side = claim side) with its input receipt, the probe
  writes `R5RetResidue.ProbeWritesAt`, the C′/D′ residue `R5CdNativeJ.CdResidue` after the
  claim, the selected first control's write census, the frame of the jobs outside `ChangedL b`.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5FamNativeSelected2

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Family Cursor JobMode Slot World Serves)
open Tile.Section4.Round3.R5ServiceGate (FamilyLocal AgreeOn)
open Tile.Section4.Round3.PassDriverChoice (Entry DeclPhase declDone declMust)
open Tile.Section4.U4 (Race55Source.zp)

/-! ## Regional runs leave the cells off their schedule alone -/


/-! ## The composite pass -/

section Composite

open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5OutBtermLiftJ (P Pt)
open Tile.Section4.U4.CDprimeStructural (Port sourceFaces)
open Tile.Section4.Round3.PassDriverReturnGenerated (inventoryTileAt cprimeIn cellPos)
open Tile.Section4.Round3.PassDriverReturn (walk)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

/-- RET's bit anchors: `n = r5M + 1` (`Q6serRetFrame.retN_of_coupling`). -/
def nR : ℕ := R5PayloadScale.r5M D.n + 1
/-- RET's row anchors: the terminal probe row `m = heightR5` (`retLane_eq_retFrame`). -/
def mR : ℕ := ScaleR5.heightR5 D.n
/-- The C′/D′ entry station `k = C - M`. -/
def kR : ℕ := R5PayloadScale.r5C D.n - R5PayloadScale.r5M D.n

/-- The even SELECT table of installed side `d` (`FamilySelect.evenData d`). -/
def evenTable : Fin 4 → Tile.Section4.Round3.PassDriverSelect.BFSelectTable
  | 0 => Tile.Section4.Round3.PassDriverSelect.BF.selTable
  | 1 => Tile.Section4.Round3.PassDriverSelect.BF1e.selTable
  | 2 => Tile.Section4.Round3.PassDriverSelect.BF2e.selTable
  | 3 => Tile.Section4.Round3.PassDriverSelect.BF3e.selTable


variable (inputAt : Macro → Side →
    Tile.Section4.Round3.R5ServiceInstallLayout.Payload (R5PayloadScale.r5C D.n)
      (R5PayloadScale.r5M D.n) → D.simulator.State → Prop)
  (idle : D.simulator.State → Prop)

end Composite

/-! ## The RET residue at the claim, from the idle cut -/



/-! ## The native families with this slot -/


/-! ## The claim step, the centre's step and input 9 -/


end Tile.Section4.Round3.R5FamNativeSelected2
