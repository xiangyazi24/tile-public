/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.DesiredReceiver
import Tile.Construction.Intake.ProspectiveReceiverAmbient

/-! Ambient vacancy for the exact prospective native-seed receiver.
The native residue is disjoint from Q6 reading its own word; any actual
foreign crossing would require a registered dispatch at the seed centre. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.ReceiverAmbient
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Seed.DesiredReceiver (context)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The native context's literal word is exactly its fed residue word.
This does not use an actual receiver HEAD or material recipe. -/
theorem context_fedWord (branch : Fin 4) (futureHead : EntryRef) :
    (context (hcode := hcode) (hseed := hseed) branch futureHead).original.bits=
      Tile.Construction.Seed.Intake.fedWord code hcode hseed
        (context (hcode := hcode) (hseed := hseed) branch futureHead) := by
  change (nativeSeedInput code hseed).words hcode branch=
    (nativeSeedInput code hseed).words hcode
      (Tile.Construction.Seed.MacroSeedLane.sideIdx
          (Tile.Construction.Model.ServiceInstallLayout.opp
        (Tile.Construction.Model.ServiceInstallLayout.opp
            (Tile.Construction.Seed.MacroSeedLane.sideIdx branch))))
  rw [Tile.Construction.Model.ServiceInstallLayout.opp_opp,
      Tile.Construction.Seed.Input.sideIdx_sideIdx]

/-- The native Q6 list is disjoint from its literal seed residue, including
all read guards and ports. -/
theorem q6_seed_vacant (branch : Fin 4) (futureHead : EntryRef)
    (column : Fin (context (hcode := hcode) (hseed := hseed) branch
        futureHead).original.bits.length)
    (index : Fin ((context (hcode := hcode) (hseed := hseed) branch futureHead).q6Moves
        column).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := context (hcode := hcode) (hseed := hseed) branch futureHead)
            (.q6 column index)).1=none := by
  apply Tile.Construction.Seed.Intake.q6_seed
  · exact Tile.Construction.Model.ServiceInstallLayout.destination_ne_source
      ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  · intro _
    exact context_fedWord branch futureHead

/-- Complete desired-list vacancy in the original ambient assembly, for
both finite and omega lineage certificates. -/
theorem vacant (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : EntryRef)
    (hy : alpha.1 (seedQ6Receiver code hseed branch)=none)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take) :
    ∀ a∈Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take,G.1 a.1=none := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  intro a ha
  cases hp : G.1 a.1 with
  | none => rfl
  | some tile =>
    obtain ⟨column,index,heq⟩ :=
      Tile.Construction.Intake.ProspectiveReceiverAmbient.desired_occupied_q6 cert c hy take htake a
          ha tile hp
    have hc := Tile.Construction.Intake.DesiredTakeContinuation.cube c take htake a ha
    rcases Tile.Construction.Intake.ProspectiveReceiverAmbient.occupied_census cert c.receiver hy
        a.1 tile hc hp with
      hs | ⟨o,x,hx,hpos,htile,hne,f,hd⟩
    · rw [heq,q6_seed_vacant branch futureHead] at hs
      cases hs
    · obtain ⟨src,d,bay,hreg,hanc,hlt,hO⟩ :=
        Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch cert.ancestry o
            x hx
      have hpoint : (cert.history.placement o).position=
          (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
              (.q6 column index)).1 := by
        rw [hpos,heq]
      have hedge := Tile.Construction.Labels.ForeignIntakeGeometry.foreign_edge cert.ancestry
          cert.materials o x hx c
        (.q6 column index) hne (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c _
            trivial) hpoint hO
      have hsender : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side).1=
          (nativeSeedInput code hseed).origin := by
        exact congrArg Prod.fst (Tile.Construction.Model.ServiceInstallLayout.incoming_destination
          ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx branch))
      exact False.elim
          (Tile.Construction.Labels.ForeignIntakeSeed.registered_dispatch_sender_ne_native_seed
        cert.ancestry src d hreg ((congrArg Prod.fst hedge).trans hsender))

theorem compatible (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : EntryRef)
    (hy : alpha.1 (seedQ6Receiver code hseed branch)=none)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take) :
    Tile.Construction.Progress.FirstMissing.Compatible G.1
      (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
          (hseed := hseed)
        (context (hcode := hcode) (hseed := hseed) branch futureHead) take) := by
  intro a ha
  exact Or.inl (vacant cert branch futureHead hy take htake a ha)

#print axioms q6_seed_vacant
#print axioms vacant
#print axioms compatible
end
end Tile.Construction.Seed.ReceiverAmbient
