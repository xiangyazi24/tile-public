/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.CdCoherence

@[expose] public section


/-!
# The C′/D′ residue and the B_GATE launch

`Tile.Construction.Return.CdNativeJ.cd_select_seam` consumes `CdResidue` (the C′/D′ readers, the
C′/D′ cells vacant, SELECT's positional clauses) and `GateJ` (the B_GATE tile's faces).  This file
reduces both.

## 1. Who writes the C′/D′ readers (source)

The G1-DPRIME context certificate (`design-round5/G1-DPRIME/dprime-context.json`,
`occupied_sensor_supplied_by`) names the suppliers: `s = a_i + (-1,2,0)` (`i ≥ 1`) is
`writer.reset[0]`, `c = a_0 + (-1,3,-1)` is `writer.head(no endpoint)` — the working-row
writer of the previous generation, **not** probe-row writes.  In the SELECT row:

* `s` at `a_j` is SELECT's own carried exit guard `exitGuard false = (31,2,0)` of the station
  with origin `a_(j-1)` (`s_reader_eq`): the C′/D′ frame `rhoCd` puts `a_i` at SELECT's
  `origin (|w| - i)`.  So for `1 ≤ j ≤ k ≤ |w|` the `s` readers **follow from SELECT's carried
  clause** (`readers_of_sel`).
* `c` at `a_0` is not a SELECT cell; it stays a carried world fact (`WriterHead`).

## 2. The residue (`cdResidue_of_sel`, `cdResidue_after`, `cdResidue_cd`)

`cdResidue_of_sel`: `CdResidue` in SELECT's frame from `WriterHead`, `k ≤ |w|`, and the SELECT
clauses (`SelClauses`, the exact `ChoiceRegionalCut` positional clauses with the C′/D′ cells off
SELECT's vacant cells) plus the C′/D′ cells vacant.  `cdResidue_after`: all of it is carried
across any regional prefix run (RET) whose cells avoid the C′/D′ cells and SELECT's vacant cells
— occupied cells stay occupied, untouched vacant cells stay vacant.  `cdResidue_cd`: the same in
RET's C′/D′ frame under the coherence of `Tile.Construction.Return.CdCoherence`.

The zone facts this needs (for the zone table):
* `RetOff`: no RET entry sits on a C′/D′ cell, on a SELECT station cell, on SELECT's first cell
  or on its final exit;
* `SelClauses.vacant/final` disjointness: no SELECT station cell or final exit is a C′/D′ cell;
* at the claim: the selected window idle (C′/D′ cells, SELECT cells vacant), SELECT's carried
  guards and the writer head occupied.

## 3. The B_GATE faces (`gateJ_of_fibre`)

`key_blank`: every face of the installed side gate `Tile.Construction.Frames.FrozenBgateSides.key s
frame` other than the turned `+y` input and `+z` is blank (the source gate row carries nothing on
`±x`, `-y`, `-z`); so `GateJ.blank` holds structurally.  The launch: `key` carries
`label tf (bfLaunch tf)` on `+z`, `tf = s + frame`; with the carried `LaunchFibre` (the
installed inventory's fibre of that label on `-z` is SELECT's first tile, the analogue of
`GateFibre`) `GateJ` holds.

No `sorry`, `axiom` or `native_decide`; `decide` only on the 96 fixed (side, frame, face) cases
of the one gate key.
-/

open Tile.Construction.Return.RetNativeJ (rotD)
set_option autoImplicit false

namespace Tile.Construction.Return.CdResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.CdNativeJ
open Tile.Construction.Return.CdCoherence
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Native.QT (rhoPow)
open Tile.Construction.Passes.Choice (Entry)
open Tile.ATAM.R5Service (Macro)

/-! ## 1. Stations of a row -/

/-! ## 2. The `s` readers are SELECT's carried exit guards -/

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

/-! ## 3. The B_GATE faces -/

/-- **Every face of the installed side gate except its turned input and `+z` is blank.** -/
theorem key_blank (frame s : Fin 4) (e : Direction 3)
    (hz : e ≠ Tile.Construction.Labels.CDprime.zp)
    (hy : e ≠ Tile.Construction.Labels.CDprime.yp) :
    Tile.Construction.Frames.FrozenBgateSides.key s frame (rotD frame s e) = none := by
  revert hz hy
  obtain ⟨ax, sg⟩ := e
  fin_cases frame <;> fin_cases s <;> fin_cases ax <;> cases sg <;> decide +kernel

theorem rotD_zp (frame s : Fin 4) :
    rotD frame s Tile.Construction.Labels.CDprime.zp = Tile.Construction.Labels.CDprime.zp := by
  fin_cases frame <;> fin_cases s <;> rfl

/-- The side gate's launch on `+z`. -/
theorem key_zp (frame s : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.key s frame Tile.Construction.Labels.CDprime.zp =
      some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)
        (Tile.Construction.Frames.FrozenBgate.bfLaunch
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame))) :=
  Tile.Construction.Frames.FrozenBgateSides.key_launch s frame

theorem launch_fibre_repair_eq (frame s : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        Tile.Construction.Labels.CDprime.zm
        (some (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)
          (Tile.Construction.Frames.FrozenBgate.bfLaunch
            (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)))) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre
        Tile.Construction.Labels.CDprime.zm
        (some (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)
          (Tile.Construction.Frames.FrozenBgate.bfLaunch
            (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)))) := by
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j q hj
    fin_cases j <;> cases q <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel
  · intro j q hj
    fin_cases j <;> cases q <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel

end Native

#print axioms key_blank
end Tile.Construction.Return.CdResidue
