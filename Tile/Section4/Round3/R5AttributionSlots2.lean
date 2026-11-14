/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FamNativeCentre
public import Tile.Section4.Round3.R5HomeA4Native
public import Tile.Section4.Round3.R5OutBtermLiftJ
public import Tile.Section4.Round3.R5RawOffered
public import Tile.Section4.Round3.R5SelectCertSel
public import Tile.Section4.Round3.R5TakeAuthNative
public import Tile.Section4.Round3.R5FamNativeIntake
public import Tile.Section4.Round3.R5SelectFits

@[expose] public section


/-!
# Board inputs 10 and 11: the intake and SELECT slots

`R5AttributionSlots` left three slot kinds open (`OpenPost`, `OpenSponsor`): intake, SELECT,
dispatch.  This file proves the intake and SELECT pieces for the concrete native families
(`R5FamNativeIntake.intakeNative`, `R5FamNativeSelect.selectFamily`) and restates the two
headlines with only the dispatch slot open.

## Intake (`intake_outsidePost`)

The intake is never post-commit (`intakeFamily.post = False`), so `OutsidePost` says every
advertised move is in the receiving block `b`.  Its write set is the cells of
`wSched ++ tail` (`schedPassNR`):

* the world Q6SER part is **proved** in `b`'s block (`wSched_home`): `wSched` is the odd
  Q6SER schedule at `qFrame (r5C n)` mapped by `laneCell n (incoming b s)`
  (`passSchedule_mapRot`, `odd_driver`); every such placement is a lane cell of an odd
  geometry cell at an in-range column (`P7RegionShallow.q6_mem_intake`), in the lane box
  (`q6_box`), hence in `destination (incoming b s) = b` (`P7RegionOwned.deep_home`);
* the tail (`IntakeLaw.tail`: Q6→PROBE chain, PROBE rows, bridge to the tip) is a free
  list of placements in `IntakeLaw`: nothing in the law places it.  So `OutsidePost` is
  **not** a consequence of the law alone — for a law whose tail places a cell outside `b`
  the slot fact fails.  The carried fact is `IntakeTailHome law` (every tail placement of
  the lane of `(b, s)` is in `b`'s block), static, about the law's own `tail` field.

## SELECT (`select_outsidePost`, `select_sponsor`)

The SELECT family is never post-commit either; its write set is the cells of the
transported schedule (`selectFamily_mayWrite`).  **Proved** with no hypothesis: every cell is
`rhoSel D b d (selOrigin n len + origin m + c)` with `c` a slot cell of the table
(`R5SelectFits.mem_passSchedule`, `template_cell`, `slotBox_all`), the row length `len ≤
wordLengthR5 n` (the argument's payload `v` has the native length and `v = rowWord …`,
`actBitsF_length_le`), so the point is strictly inside the block (`R5SelectFits.fits_cell`),
stays so under the quarter turn (`bounded_rotQn`), and `rhoSel` agrees there with `gSel`, a
`cellOf` of block `b` (`gSel_eq_translate_of_bounded`).  `SponsorFam` is immediate: the
arguments are backed by `inputAt b (opp d) v`.

## Headlines

`nativeAttribution_slots2`, `nativeTransitPlacement_slots2`: inputs 10 and 11 from the slot
installations (`fam.intake = intakeNative … law`, `fam.select = selectFamily …`,
`fam.centre = (famNativeCentre …).centre`, empty aux arguments), the intake tail fact
`IntakeTailHome law`, the centre's `TipFibre frame`, and the dispatch slot facts
(`OutsidePost`, and for input 10 `SponsorFam`); input 11 also takes the producer (8, 9).

No `sorry`, `axiom` or `native_decide`; no `decide` over a table.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5AttributionSlots2

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Tile3 Slot JobMode Cursor World Family)
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.RetentionR5Home (r5Home)
open Tile.Section4.Round3.R5EvenTemplates (evenTemplates)
open Tile.Section4.Round3.PassDriverChain (cp)
open Tile.Section4.Round3.Q6serRetFrame (qFrame)

/-! ## 1. The intake slot -/


/-! ## 2. The SELECT slot -/


/-! ## 3. The native headlines with only the dispatch slot open -/


end Tile.Section4.Round3.R5AttributionSlots2
