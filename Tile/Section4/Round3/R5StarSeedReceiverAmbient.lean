/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSeedDesiredReceiver
import Tile.Section4.Round3.R5StarProspectiveReceiverAmbient

/-! Ambient vacancy for the exact prospective native-seed receiver.
The native residue is disjoint from Q6 reading its own word; any actual
foreign crossing would require a registered dispatch at the seed centre. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSeedReceiverAmbient
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
open R5StarSeedDesiredReceiver (context)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The native context's literal word is exactly its fed residue word.
This does not use an actual receiver HEAD or material recipe. -/
theorem context_fedWord (branch : Fin 4) (futureHead : EntryRef) :
    (context (hcode := hcode) (hseed := hseed) branch futureHead).original.bits=
      R5StarSeedIntake.fedWord code hcode hseed
        (context (hcode := hcode) (hseed := hseed) branch futureHead) := by
  change (nativeSeedInput code hseed).words hcode branch=
    (nativeSeedInput code hseed).words hcode
      (MacroSeedR5Lane.sideIdx (R5ServiceInstallLayout.opp
        (R5ServiceInstallLayout.opp (MacroSeedR5Lane.sideIdx branch))))
  rw [R5ServiceInstallLayout.opp_opp,R5SeedInput.sideIdx_sideIdx]

/-- The native Q6 list is disjoint from its literal seed residue, including
all read guards and ports. -/
theorem q6_seed_vacant (branch : Fin 4) (futureHead : EntryRef)
    (column : Fin (context (hcode := hcode) (hseed := hseed) branch futureHead).original.bits.length)
    (index : Fin ((context (hcode := hcode) (hseed := hseed) branch futureHead).q6Moves column).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := context (hcode := hcode) (hseed := hseed) branch futureHead) (.q6 column index)).1=none := by
  apply R5StarSeedIntake.q6_seed
  · exact R5ServiceInstallLayout.destination_ne_source
      ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch)
  · intro _
    exact context_fedWord branch futureHead

/-- Complete desired-list vacancy in the original ambient assembly, for
both finite and omega lineage certificates. -/
theorem vacant (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : EntryRef)
    (hy : alpha.1 (seedQ6Receiver code hseed branch)=none)
    (take : SelectStationRole) (htake : R5StarCaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take) :
    ∀ a∈R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take,G.1 a.1=none := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  intro a ha
  cases hp : G.1 a.1 with
  | none => rfl
  | some tile =>
    obtain ⟨column,index,heq⟩ :=
      R5StarProspectiveReceiverAmbient.desired_occupied_q6 cert c hy take htake a ha tile hp
    have hc := R5StarDesiredTakeContinuation.cube c take htake a ha
    rcases R5StarProspectiveReceiverAmbient.occupied_census cert c.receiver hy a.1 tile hc hp with
      hs | ⟨o,x,hx,hpos,htile,hne,f,hd⟩
    · rw [heq,q6_seed_vacant branch futureHead] at hs
      cases hs
    · obtain ⟨src,d,bay,hreg,hanc,hlt,hO⟩ :=
        R5StarForeignIntakeCoupling.registered_outgoing_dispatch cert.ancestry o x hx
      have hpoint : (cert.history.placement o).position=
          (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 := by
        rw [hpos,heq]
      have hedge := R5StarForeignIntakeGeometry.foreign_edge cert.ancestry cert.materials o x hx c
        (.q6 column index) hne (R5StarCaseHeadNoClaim.mem_intakeRoles c _ trivial) hpoint hO
      have hsender : (R5ServiceInstallLayout.incoming c.receiver c.side).1=
          (nativeSeedInput code hseed).origin := by
        exact congrArg Prod.fst (R5ServiceInstallLayout.incoming_destination
          ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch))
      exact False.elim (R5StarForeignIntakeSeed.registered_dispatch_sender_ne_native_seed
        cert.ancestry src d hreg ((congrArg Prod.fst hedge).trans hsender))

theorem compatible (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : EntryRef)
    (hy : alpha.1 (seedQ6Receiver code hseed branch)=none)
    (take : SelectStationRole) (htake : R5StarCaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take) :
    R5StarFirstMissing.Compatible G.1
      (R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
        (context (hcode := hcode) (hseed := hseed) branch futureHead) take) := by
  intro a ha
  exact Or.inl (vacant cert branch futureHead hy take htake a ha)

#print axioms q6_seed_vacant
#print axioms vacant
#print axioms compatible
end
end Tile.Section4.Round3.R5StarSeedReceiverAmbient
