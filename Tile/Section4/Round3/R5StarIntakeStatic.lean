/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarIntakeBands

/-! # M4 §2.2: static intake facts

`R5StarCaseHeadNoClaim` carries two static residuals about the finite intake
list `I(c) = intakeRoles hcode hseed c` of an actual receiver context `c`
(`docs/r5-m4-proof.md` §2.2 line 113/117):

* `IntakeFunctional` — one prescribed tile per site (equal sites carry equal
  tiles);
* `ClaimSiteUnique` — the centre claim is the only `I(c)` entry at the centre.

## `ClaimSiteUnique` (proved here)

`R5StarIntakeBands.intake_band` already puts every non-claim intake role of `c`
at the centred point `rotSide (opp c.side) u` of the receiver block with
`u : Band` (`u.x ≤ 0`, `u.y < 0`), and `claim_at` puts the claim at the centre
`(0,0,-14)`. `centre_not_band` says the centre is in no turned band, and
`at_inj` says the centred representation is injective. Hence no non-claim intake
role shares the claim's centre, which is exactly `ClaimSiteUnique`. Every
ingredient is a checked theorem; this file only composes them.

## `IntakeFunctional` (obstruction recorded, see `DS1-REPORT.md`)

The same band decomposition does not separate two **same-side** intake roles of
different families: all of them are turned by the *same* `opp c.side`, so
`band_apart` (which needs different sides) is unavailable. A checked proof of
`IntakeFunctional` therefore has to establish, at the receiver-context level,
the position-functional property of the *whole* source schedule

`Q6(per column) ++ completeScheduleS ++ apexSched`

together with the seam tile identifications. The native analogue of the last
step exists (`NativeP5.actualSchedule_functional`, with its `q6_p5_off`
and p5/apex separations over `R5CodeData`), but the receiver-context
`q6Moves`/`probeMoves`/`apexMove` use the `FrozenFrames.tile turn`-spelled
per-column Q6 station pieces, and no checked bridge identifies those placements
and tiles with the native `q6N`/`p5N`/`apexN` `fQ`-spelled lists. The sibling
static residual `R5StarCaseClaimNoEntry.RetCdFunctional` is likewise left open,
confirming that this is a genuinely new obligation rather than a bookkeeping
step. So this file does not assert `IntakeFunctional`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarIntakeStatic
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarCaseHeadNoClaim
open Tile.Section4.Round3.R5ServiceInstallLayout (opp)
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The claim is the only `I(c)` entry at the centre.** The centre is in no
turned intake band (`centre_not_band`) while every non-claim intake role lies in
one (`intake_band`). -/
theorem claimSiteUnique : ClaimSiteUnique code hcode hseed := by
  intro st placements run raw ancestry materials child c role hreg hnoclaim hnosel hund
    r hr hmove
  by_contra hnc
  obtain ⟨u, hu, hp⟩ := R5StarIntakeBands.intake_band c r
    (R5StarIntakeBands.isIntake_of_mem c r hr) hnc
  rw [R5StarIntakeBands.claim_at, hp] at hmove
  exact R5StarIntakeBands.centre_not_band (opp c.side) u hu
    (R5StarIntakeBands.at_inj _ _ hmove).symm

#print axioms claimSiteUnique

end
end Tile.Section4.Round3.R5StarIntakeStatic
