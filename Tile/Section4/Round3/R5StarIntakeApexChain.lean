/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarIntakeChain
import Tile.Section4.Round3.R5IntakeTailLaws

/-! # M4 §2.2: the APEX bridge and the claim are a positive chain

`docs/r5-m4-proof.md` §2.2 (CP3 §§3–7). In `I(c)` the 55 APEX roles are followed by the
claim. Each APEX role `k+1` has the role `k` on its input face, and the claim has
`apex 54` on its input face, with a matching label (`R5StarIntakeChain.Link`):

* positions: the APEX sites are `centre + rotP 2 side (apexOff k)` and
  `apexOff (k+1) = apexOff k + step (aOut k)` (`R5IntakeTailRuns.geo_out`); the
  claim is the centre and `apexOff 54 = step ym` (`apexOff_last`);
* labels: the framed RACE55 faces (`R5IntakeTailRuns.apexTile_face`, `claim_face`)
  carry `aOutLabel k = aInLabel (k+1)` (`aInLabel_succ`) on the turned ports
  `rotD 2 side (aOut k)` and its opposite (`aOut_opposite`), and `centre` on the
  claim's input `ym` and on `apex 54`'s output `yp`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarIntakeApexChain
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarSource R5StarIntakeChain
open Tile.Section4.U4.Race55Source (aIn aOut aInLabel aOutLabel nativeTile)
open Tile.Section4.Round3.R5RetNativeJ (rotD rotP)
open Tile.Section4.Round3.R5IntakeTailConcrete (apexOff apexTile)
open Tile.Section4.Round3.QT (rhoPow)
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The faces of the framed claim: face `rotD 2 s e` is the RACE55 claim face `e`, spelled. -/
theorem claim_face (c : ReceiverContext code) (e : Direction 3) :
    c.claimTile (rotD 2 c.side e) =
      ((nativeTile .claim e).map (fun g => Race55Source.spell (c.side, g))).map
        (FrozenFrames.label 2) := by
  simp only [ReceiverContext.claimTile, FrozenFrames.tile]
  rw [R5FamNativeCentre.stringFamily_face]
  change ((nativeTile .claim ((rhoPow c.side.val).inverse.rotateDirection
    ((rhoPow (2 : Fin 4).val).inverse.rotateDirection (rotD 2 c.side e)))).map _).map _ = _
  simp only [rotD, QuarterTurn.rotateDirection_inverse]

/-- The APEX parity of `c`. -/
def par (c : ReceiverContext code) : Bool :=
  P5TDrivers.bitOf (ProbeRowFrame.rowParity c.height)

/-- **`apex k` is the positive parent of `apex (k+1)`.** -/
theorem apex_link (c : ReceiverContext code) (k : ℕ) (hk : k + 1 < 55) :
    Link hcode hseed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex ⟨k, by omega⟩))
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex ⟨k+1, hk⟩)) := by
  have hgeo := R5IntakeTailRuns.geo_out ⟨k, by omega⟩
  rw [R5IntakeTailRuns.offN_eq ⟨k, by omega⟩] at hgeo
  have hoff : apexOff ⟨k+1, hk⟩ = apexOff ⟨k, by omega⟩ + (aOut ⟨k, by omega⟩).step := by
    rw [← R5IntakeTailRuns.offN_eq ⟨k+1, hk⟩]
    exact hgeo.symm
  refine ⟨(rotD 2 c.side (aOut ⟨k, by omega⟩)).opposite, ?_, ?_⟩
  · show Position.translate _ (Position.translate (c.centre hcode hseed)
        (rotP 2 c.side (apexOff ⟨k+1, hk⟩))) =
      Position.translate (c.centre hcode hseed) (rotP 2 c.side (apexOff ⟨k, by omega⟩))
    rw [hoff, R5RetNativeJ.rotP_add, Direction.step_opposite, R5RetNativeJ.rotD_step]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨FrozenFrames.label 2 (Race55Source.spell (c.side, aOutLabel (par c) ⟨k, by omega⟩)),
      ?_, ?_, strength_pos _⟩
    · show apexTile c.side (par c) ⟨k+1, hk⟩ _ = _
      rw [← R5IntakeTailLaws.rotD_opposite, R5IntakeTailLaws.aOut_opposite k hk,
        R5IntakeTailRuns.apexTile_face, R5IntakeTailLaws.aIn_spec,
        R5IntakeTailLaws.aInLabel_succ (par c) k hk]
      rfl
    · show apexTile c.side (par c) ⟨k, by omega⟩ _ = _
      rw [Direction.opposite_opposite, R5IntakeTailRuns.apexTile_face, R5IntakeTailLaws.aOut_spec]
      rfl

/-- **`apex 54` is the positive parent of the claim.** -/
theorem claim_link (c : ReceiverContext code) :
    Link hcode hseed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex (Fin.last 54)))
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) .claim) := by
  refine ⟨rotD 2 c.side Race55Source.ym, ?_, ?_⟩
  · show Position.translate _ (c.centre hcode hseed) =
      Position.translate (c.centre hcode hseed) (rotP 2 c.side (apexOff (Fin.last 54)))
    rw [R5IntakeTailConcrete.apexOff_last, R5RetNativeJ.rotD_step]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨FrozenFrames.label 2 (Race55Source.spell (c.side, .centre)), ?_, ?_, strength_pos _⟩
    · show c.claimTile _ = _
      rw [claim_face, show nativeTile .claim Race55Source.ym = some .centre from
        (Race55Source.nativeTile_some_iff _ _ _).mpr .claimIn]
      rfl
    · show apexTile c.side (par c) (Fin.last 54) _ = _
      rw [← R5IntakeTailLaws.rotD_opposite,
        show Race55Source.ym.opposite = aOut (Fin.last 54) from rfl,
        R5IntakeTailRuns.apexTile_face, R5IntakeTailLaws.aOut_spec]
      rfl

end

#print axioms Tile.Section4.Round3.R5StarIntakeApexChain.apex_link
#print axioms Tile.Section4.Round3.R5StarIntakeApexChain.claim_link

end Tile.Section4.Round3.R5StarIntakeApexChain
