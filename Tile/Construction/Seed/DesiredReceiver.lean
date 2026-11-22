/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.SeedGate
import Tile.Construction.Intake.DesiredTakeContinuation
import Tile.Construction.Select.SeamLifts
import Tile.Construction.Transport.WitnessTransport
import Tile.Construction.Tower.BlockedOccupied

/-! The literal native singleton seed supplies a prospective receiver and
an exact TAKE for each requested positive bond. Activity is derived from
that bond; no future HEAD or receiver occurrence is assumed. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.DesiredReceiver
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)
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

/-- The same delivered-input fields as the literal native seed word. -/
def input (branch : Fin 4) :=
  Tile.Construction.Intake.DeliveredContext.castInput
      (Tile.Construction.Intake.DeliveredContext.receiverC_eq code.tiles.length).symm
    (Tile.Construction.Intake.DeliveredContext.receiverM_eq code.tiles.length).symm
    (Tile.Construction.Seed.Input.seedInput code hcode code.tiles.length
      ((nativeSeedInput code hseed).tileId+1) (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
          rfl)

/-- A prospective context with the original native seed anchor, word, job
and version; only its future HEAD reference is supplied. -/
def context (branch : Fin 4) (futureHead : EntryRef) : ReceiverContext code where
  receiver := seedQ6Receiver code hseed branch
  side := Tile.Construction.Model.ServiceInstallLayout.opp
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  original := seedQ6Word code hcode hseed branch
  gate := .seed (seedQ6GatePosition code hseed branch)
  head := futureHead
  fields := input (hcode := hcode) (hseed := hseed) branch
  word_eq := by
    exact Tile.Construction.Seed.Input.seedWord_eq_delivered code hcode code.tiles.length
      ((nativeSeedInput code hseed).tileId+1) (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  sender_eq := by
    change (nativeSeedInput code hseed).origin=
      (Tile.Construction.Model.ServiceInstallLayout.incoming
        (Tile.Construction.Model.ServiceInstallLayout.destination
            ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx
            branch))
        (Tile.Construction.Model.ServiceInstallLayout.receivingSide
            ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx
            branch))).1
    rw [Tile.Construction.Model.ServiceInstallLayout.incoming_destination]
  shape := Tile.Construction.Select.SeamLifts.seedInput_shape code hcode code.tiles.length
    ((nativeSeedInput code hseed).tileId+1) (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
        rfl
  probe_eq := by
    exact (Tile.Construction.Intake.ReceiverCube.receiverProbe_eq code.tiles.length).symm

/-- This context is seed-anchored whenever its actual native branch is active. -/
theorem context_seedAnchored (branch : Fin 4) (futureHead : EntryRef)
    (ha : (nativeSeedInput code hseed).mask hcode branch=true) :
    Tile.Construction.Invariant.ReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) := by
  exact ⟨Tile.Construction.Native.SeedGate.seed_anchor_of_active code hcode hseed branch ha,rfl,rfl,
      rfl⟩


/-- The context's launch parent is the literal native gate position. -/
theorem context_gatePosition (branch : Fin 4) (futureHead : EntryRef) :
    (context (hcode := hcode) (hseed := hseed) branch futureHead).gatePosition=
      seedQ6GatePosition code hseed branch := by
  change Tile.Construction.Intake.Lane.laneCell code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming
      (Tile.Construction.Model.ServiceInstallLayout.destination
          ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx branch))
      (Tile.Construction.Model.ServiceInstallLayout.receivingSide
          ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch))) _=_
  rw [Tile.Construction.Model.ServiceInstallLayout.incoming_destination,
      Tile.Construction.Intake.Lane.laneCell_gate _ _ rfl rfl rfl]
  exact (Tile.Construction.Native.SeedGate.seed_gate_position_eq code hseed branch).symm

/-- The first Q6 frame is the installed native branch frame. -/
theorem context_firstFrame (branch : Fin 4) (futureHead : EntryRef) :
    (context (hcode := hcode) (hseed := hseed) branch futureHead).firstFrame=
      seedQ6FirstFrame code hseed branch := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  have ht : c.firstFrame.turn=(seedQ6FirstFrame code hseed branch).turn := by
    change Tile.Construction.Model.ServiceInstallLayout.opp
        (Tile.Construction.Seed.MacroSeedLane.sideIdx
        branch)+2=Tile.Construction.Seed.MacroSeedLane.sideIdx branch
    fin_cases branch <;> rfl
  have hp : c.firstFrame.place (Tile.Checker.TreeStock.pos (-1) 1 0)=
      (seedQ6FirstFrame code hseed branch).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
    rw [Tile.Construction.Intake.DeliveryGeometry.firstFrame_place,
        Tile.Construction.Tower.BlockedOccupied.seed_gate]
    exact context_gatePosition branch futureHead
  apply Tile.Construction.Passes.Out.OutgoingFrames.frame_ext _ ht
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place Position.translate at hp
  rw [ht] at hp
  exact add_right_cancel hp

/-- The native centre decoder identifies the unique singleton target seed
entry through the already checked seed representation. -/
theorem seed_centre_identifies {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed x)
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some
        u) :
    x=(nativeSeedInput code hseed).origin ∧ u=code.tileOfId
        (nativeSeedInput code hseed).tileId := by
  have hw : Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness code hcode hseed
      (simulator code hcode hseed).seedState x u := .seed tau (by
        rw [Blocks.extract_apply,Tile.Construction.Invariant.RootOwnership.layout_center]
        exact hp) hd
  have hr := hw.represented_eq
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw] at hr
  have hs := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed=(code.system hcode).seed at hs
  rw [hs,CanonicalTargetCode.system_seed] at hr
  obtain ⟨entry,hentry,hx,hu⟩ := CanonicalTargetCode.decodeSeed_eq_some hr
  rw [(nativeSeedInput code hseed).seed_eq,List.mem_singleton] at hentry
  subst entry
  exact ⟨hx.symm,hu.symm⟩

/-- A binding candidate makes the exact facing native branch active. -/
theorem active_of_binding (branch : Fin 4) {t : TileType 2 (GluePort code.Label)}
    (hb : t∈Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (code.tileOfId (nativeSeedInput code hseed).tileId)
      (Tile.Construction.Select.CarriedWordSelection.segDir
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch))) :
    (nativeSeedInput code hseed).mask hcode branch=true := by
  have hp : 1≤(nativeSeedInput code hseed).tileId+1 ∧
      (nativeSeedInput code hseed).tileId+1≤code.tiles.length :=
    ⟨by omega,by have := Tile.Construction.Seed.Receiver.seed_tileId_lt code hcode hseed; omega⟩
  rw [←Tile.Construction.Seed.Receiver.seed_recTile code hcode hseed hp] at hb
  obtain ⟨j,hj,-,-⟩ := Tile.Construction.Select.PrefixStations.exists_site_of_mem_bindingSet hp
    (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
        (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) hb
  have hjb : Tile.Construction.Encoding.SideEncoder.tileAt code
      j∈Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code
          ((nativeSeedInput code hseed).tileId+1) hp)
      (Tile.Construction.Select.CarriedWordSelection.segDir
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)) := by rw [hj]; exact hb
  have ht := (Tile.Construction.Select.CarriedWordSelection.takeable_iff_mem_bindingSet code hcode _
      hp _ j).2 hjb
  apply List.any_eq_true.mpr
  exact ⟨_,List.getElem_mem _,by simpa only [bne_iff_ne] using ht⟩

/-- Every requested binding tile is realized by a specified TAKE of the
same native-word receiver context. -/
theorem specified_take (branch : Fin 4) (futureHead : EntryRef)
    {t : TileType 2 (GluePort code.Label)}
    (hb : t∈Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (code.tileOfId (nativeSeedInput code hseed).tileId)
      (Tile.Construction.Select.CarriedWordSelection.segDir
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch))) :
    ∃ (take : SelectStationRole) (k : Nat),
      Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
          (context (hcode := hcode) (hseed := hseed) branch futureHead) take ∧
      take.IsTake ∧ k<Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      take.column.val=Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
      Tile.Construction.Select.Sites.cand code code.tiles.length
        (2+(context (hcode := hcode) (hseed := hseed) branch futureHead).side) k=some t ∧
      ∀ X : RawAssembly 3 (GluePort String),
        (∀ a∈Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
            (hseed := hseed)
          (context (hcode := hcode) (hseed := hseed) branch futureHead) take,X a.1=some a.2) →
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
          (seedQ6Receiver code hseed branch)=some t := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 c.original.bits
      ((nativeSeedInput code hseed).tileId+1) (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) :=
    Tile.Construction.Seed.Receiver.seed_word_encodes code hcode hseed branch
  rw [←Tile.Construction.Seed.Receiver.seed_recTile code hcode hseed hEnc.1] at hb
  obtain ⟨j,hj,hk,hcand⟩ := Tile.Construction.Select.PrefixStations.exists_site_of_mem_bindingSet
      hEnc.1
    (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) (2+c.side) hb
  have hjb : Tile.Construction.Encoding.SideEncoder.tileAt code
      j∈Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code
          ((nativeSeedInput code hseed).tileId+1) hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)) := by rw [hj]; exact hb
  obtain ⟨take,hrole,htake,hcol⟩ := Tile.Construction.Select.TakeRealized.takeRole_exists c hEnc j
      hjb
  exact ⟨take,_,hrole,htake,hk,hcol,hcand,fun X hall =>
    Tile.Construction.Intake.DesiredTakeContinuation.decode c hEnc take hrole htake _ hk hcol t
        hcand X hall⟩


/-- A positive requested bond from the actual literal seed-centre branch
selects an active facing native branch, its original-word receiver context,
and a TAKE whose completed desired list decodes the requested tile. -/
theorem seedContextAndSpecifiedTake_of_seedCentre (y : Position 2) (e : Direction 2)
    (t u : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y))
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some u)
    (futureHead : EntryRef) :
    ∃ branch : Fin 4,
      (nativeSeedInput code hseed).mask hcode branch=true ∧
      (context (hcode := hcode) (hseed := hseed) branch futureHead).receiver=y ∧
      Tile.Construction.Invariant.ReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed)
        (context (hcode := hcode) (hseed := hseed) branch futureHead) ∧
      ∃ (take : SelectStationRole) (k : Nat),
        Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
            (context (hcode := hcode) (hseed := hseed) branch futureHead) take ∧
        take.IsTake ∧ k<Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
        take.column.val=Tile.Construction.Select.Sites.siteBit code.tiles.length
            (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
        Tile.Construction.Select.Sites.cand code code.tiles.length
          (2+(context (hcode := hcode) (hseed := hseed) branch futureHead).side) k=some t ∧
        ∀ X : RawAssembly 3 (GluePort String),
          (∀ a∈Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
              (hseed := hseed)
            (context (hcode := hcode) (hseed := hseed) branch futureHead) take,X a.1=some a.2) →
          (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
              X y=some t := by
  obtain ⟨hx,hu⟩ := seed_centre_identifies tau hp hd
  obtain ⟨s,hs⟩ := Tile.Construction.Intake.DeliveryGeometry.side_of_dir e
  have hdest : Tile.Construction.Model.ServiceInstallLayout.destination
      ((nativeSeedInput code hseed).origin,s)=y := by
    rw [←hx]
    exact (Tile.Construction.Intake.DeliveryGeometry.dest_iff y e s).2 hs
  have hb := Tile.Construction.Intake.DeliveryGeometry.bondSide hcode t u e s hs ht hbond
  rw [hu] at hb
  let branch := Tile.Construction.Seed.MacroSeedLane.sideIdx s
  have hb' : t∈Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (code.tileOfId (nativeSeedInput code hseed).tileId)
      (Tile.Construction.Select.CarriedWordSelection.segDir
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)) := by
    simpa only [branch,Tile.Construction.Seed.Input.sideIdx_sideIdx] using hb
  have ha := active_of_binding branch hb'
  have hrecv : seedQ6Receiver code hseed branch=y := by
    simpa only [seedQ6Receiver,branch,Tile.Construction.Seed.Input.sideIdx_sideIdx] using hdest
  obtain ⟨take,k,hr,htake,hk,hcol,hcand,hdecode⟩ := specified_take branch futureHead hb'
  refine ⟨branch,ha,hrecv,context_seedAnchored branch futureHead ha,take,k,hr,htake,hk,hcol,hcand,
      ?_⟩
  intro X hall
  rw [←hrecv]
  exact hdecode X hall

#print axioms context_seedAnchored
#print axioms seed_centre_identifies
#print axioms active_of_binding
#print axioms specified_take
#print axioms context_firstFrame
#print axioms seedContextAndSpecifiedTake_of_seedCentre
end
end Tile.Construction.Seed.DesiredReceiver
