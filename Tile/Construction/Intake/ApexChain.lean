/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.Chain
import Tile.Construction.Intake.TailLaws

/-! # M4 §2.2: the APEX bridge and the claim are a positive chain

`docs/r5-m4-proof.md` §2.2 (CP3 §§3–7). In `I(c)` the 55 APEX roles are followed by the
claim. Each APEX role `k+1` has the role `k` on its input face, and the claim has
`apex 54` on its input face, with a matching label (`Tile.Construction.Intake.Chain.Link`):

* positions: the APEX sites are `centre + rotP 2 side (apexOff k)` and
  `apexOff (k+1) = apexOff k + step (aOut k)` (`Tile.Construction.Intake.TailRuns.geo_out`); the
  claim is the centre and `apexOff 54 = step ym` (`apexOff_last`);
* labels: the framed RACE55 faces (`Tile.Construction.Intake.TailRuns.apexTile_face`, `claim_face`)
  carry `aOutLabel k = aInLabel (k+1)` (`aInLabel_succ`) on the turned ports
  `rotD 2 side (aOut k)` and its opposite (`aOut_opposite`), and `centre` on the
  claim's input `ym` and on `apex 54`'s output `yp`. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.ApexChain
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain
open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile)
open Tile.Construction.Return.RetNativeJ (rotD rotP)
open Tile.Construction.Intake.TailConcrete (apexOff apexTile)
open Tile.Construction.Native.QT (rhoPow)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The faces of the framed claim: face `rotD 2 s e` is the RACE55 claim face `e`, spelled. -/
theorem claim_face (c : ReceiverContext code) (e : Direction 3) :
    c.claimTile (rotD 2 c.side e) =
      ((nativeTile .claim e).map (fun g => Tile.Construction.Race.Race55Source.spell
          (c.side, g))).map
        (Tile.Construction.Frames.Frozen.label 2) := by
  simp only [ReceiverContext.claimTile, Tile.Construction.Frames.Frozen.tile]
  rw [Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  change ((nativeTile .claim ((rhoPow c.side.val).inverse.rotateDirection
    ((rhoPow (2 : Fin 4).val).inverse.rotateDirection (rotD 2 c.side e)))).map _).map _ = _
  simp only [rotD, QuarterTurn.rotateDirection_inverse]

/-- The APEX parity of `c`. -/
def par (c : ReceiverContext code) : Bool :=
  Tile.Construction.Prefix.ProbeTailDrivers.bitOf (Tile.Construction.Probe.RowFrame.rowParity
      c.height)

/-- **`apex k` is the positive parent of `apex (k+1)`.** -/
theorem apex_link (c : ReceiverContext code) (k : ℕ) (hk : k + 1 < 55) :
    Link hcode hseed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex ⟨k, by omega⟩))
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex ⟨k+1, hk⟩)) := by
  have hgeo := Tile.Construction.Intake.TailRuns.geo_out ⟨k, by omega⟩
  rw [Tile.Construction.Intake.TailRuns.offN_eq ⟨k, by omega⟩] at hgeo
  have hoff : apexOff ⟨k+1, hk⟩ = apexOff ⟨k, by omega⟩ + (aOut ⟨k, by omega⟩).step := by
    rw [← Tile.Construction.Intake.TailRuns.offN_eq ⟨k+1, hk⟩]
    exact hgeo.symm
  refine ⟨(rotD 2 c.side (aOut ⟨k, by omega⟩)).opposite, ?_, ?_⟩
  · show Position.translate _ (Position.translate (c.centre hcode hseed)
        (rotP 2 c.side (apexOff ⟨k+1, hk⟩))) =
      Position.translate (c.centre hcode hseed) (rotP 2 c.side (apexOff ⟨k, by omega⟩))
    rw [hoff, Tile.Construction.Return.RetNativeJ.rotP_add, Direction.step_opposite,
        Tile.Construction.Return.RetNativeJ.rotD_step]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
        (c.side, aOutLabel (par c) ⟨k, by omega⟩)),
      ?_, ?_, strength_pos _⟩
    · show apexTile c.side (par c) ⟨k+1, hk⟩ _ = _
      rw [← Tile.Construction.Intake.TailLaws.rotD_opposite,
          Tile.Construction.Intake.TailLaws.aOut_opposite k hk,
        Tile.Construction.Intake.TailRuns.apexTile_face, Tile.Construction.Intake.TailLaws.aIn_spec,
        Tile.Construction.Intake.TailLaws.aInLabel_succ (par c) k hk]
      rfl
    · show apexTile c.side (par c) ⟨k, by omega⟩ _ = _
      rw [Direction.opposite_opposite, Tile.Construction.Intake.TailRuns.apexTile_face,
          Tile.Construction.Intake.TailLaws.aOut_spec]
      rfl

/-- **`apex 54` is the positive parent of the claim.** -/
theorem claim_link (c : ReceiverContext code) :
    Link hcode hseed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex (Fin.last 54)))
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) .claim) := by
  refine ⟨rotD 2 c.side Tile.Construction.Race.Race55Source.ym, ?_, ?_⟩
  · show Position.translate _ (c.centre hcode hseed) =
      Position.translate (c.centre hcode hseed) (rotP 2 c.side (apexOff (Fin.last 54)))
    rw [Tile.Construction.Intake.TailConcrete.apexOff_last,
        Tile.Construction.Return.RetNativeJ.rotD_step]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
        (c.side, .centre)), ?_, ?_, strength_pos _⟩
    · show c.claimTile _ = _
      rw [claim_face, show nativeTile .claim Tile.Construction.Race.Race55Source.ym =
          some .centre from
        (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr .claimIn]
      rfl
    · show apexTile c.side (par c) (Fin.last 54) _ = _
      rw [← Tile.Construction.Intake.TailLaws.rotD_opposite,
        show Tile.Construction.Race.Race55Source.ym.opposite = aOut (Fin.last 54) from rfl,
        Tile.Construction.Intake.TailRuns.apexTile_face,
            Tile.Construction.Intake.TailLaws.aOut_spec]
      rfl

end

#print axioms Tile.Construction.Intake.ApexChain.apex_link
#print axioms Tile.Construction.Intake.ApexChain.claim_link

end Tile.Construction.Intake.ApexChain
