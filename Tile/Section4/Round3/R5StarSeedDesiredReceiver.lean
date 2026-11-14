/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarNativeSeedGate
import Tile.Section4.Round3.R5StarDesiredTakeContinuation
import Tile.Section4.Round3.R5StarSeamLifts
import Tile.Section4.Round3.R5StarWitnessTransport
import Tile.Section4.Round3.R5StarBlockedOccupied

/-! The literal native singleton seed supplies a prospective receiver and
an exact TAKE for each requested positive bond. Activity is derived from
that bond; no future HEAD or receiver occurrence is assumed. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSeedDesiredReceiver
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0
open R5StarOutgoingSource (EntryRef)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The same delivered-input fields as the literal native seed word. -/
def input (branch : Fin 4) :=
  R5StarDeliveredContext.castInput (R5StarDeliveredContext.receiverC_eq code.tiles.length).symm
    (R5StarDeliveredContext.receiverM_eq code.tiles.length).symm
    (R5SeedInput.seedInput code hcode code.tiles.length
      ((nativeSeedInput code hseed).tileId+1) (MacroSeedR5Lane.sideIdx branch) rfl)

/-- A prospective context with the original native seed anchor, word, job
and version; only its future HEAD reference is supplied. -/
def context (branch : Fin 4) (futureHead : EntryRef) : ReceiverContext code where
  receiver := seedQ6Receiver code hseed branch
  side := R5ServiceInstallLayout.opp (MacroSeedR5Lane.sideIdx branch)
  original := seedQ6Word code hcode hseed branch
  gate := .seed (seedQ6GatePosition code hseed branch)
  head := futureHead
  fields := input (hcode := hcode) (hseed := hseed) branch
  word_eq := by
    exact R5SeedInput.seedWord_eq_delivered code hcode code.tiles.length
      ((nativeSeedInput code hseed).tileId+1) (MacroSeedR5Lane.sideIdx branch)
  sender_eq := by
    change (nativeSeedInput code hseed).origin=
      (R5ServiceInstallLayout.incoming
        (R5ServiceInstallLayout.destination ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch))
        (R5ServiceInstallLayout.receivingSide ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch))).1
    rw [R5ServiceInstallLayout.incoming_destination]
  shape := R5StarSeamLifts.seedInput_shape code hcode code.tiles.length
    ((nativeSeedInput code hseed).tileId+1) (MacroSeedR5Lane.sideIdx branch) rfl
  probe_eq := by
    exact (R5StarReceiverCube.receiverProbe_eq code.tiles.length).symm

/-- This context is seed-anchored whenever its actual native branch is active. -/
theorem context_seedAnchored (branch : Fin 4) (futureHead : EntryRef)
    (ha : (nativeSeedInput code hseed).mask hcode branch=true) :
    R5StarReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) := by
  exact ⟨R5StarNativeSeedGate.seed_anchor_of_active code hcode hseed branch ha,rfl,rfl,rfl⟩


/-- The context's launch parent is the literal native gate position. -/
theorem context_gatePosition (branch : Fin 4) (futureHead : EntryRef) :
    (context (hcode := hcode) (hseed := hseed) branch futureHead).gatePosition=
      seedQ6GatePosition code hseed branch := by
  change R5LaneR5.laneCell code.tiles.length
    (R5ServiceInstallLayout.incoming
      (R5ServiceInstallLayout.destination ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch))
      (R5ServiceInstallLayout.receivingSide ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch))) _=_
  rw [R5ServiceInstallLayout.incoming_destination,R5LaneR5.laneCell_gate _ _ rfl rfl rfl]
  exact (R5StarNativeSeedGate.seed_gate_position_eq code hseed branch).symm

/-- The first Q6 frame is the installed native branch frame. -/
theorem context_firstFrame (branch : Fin 4) (futureHead : EntryRef) :
    (context (hcode := hcode) (hseed := hseed) branch futureHead).firstFrame=
      seedQ6FirstFrame code hseed branch := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  have ht : c.firstFrame.turn=(seedQ6FirstFrame code hseed branch).turn := by
    change R5ServiceInstallLayout.opp (MacroSeedR5Lane.sideIdx branch)+2=MacroSeedR5Lane.sideIdx branch
    fin_cases branch <;> rfl
  have hp : c.firstFrame.place (Tile.Checker.TreeStock.pos (-1) 1 0)=
      (seedQ6FirstFrame code hseed branch).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
    rw [R5StarDeliveryGeometry.firstFrame_place,R5StarBlockedOccupied.seed_gate]
    exact context_gatePosition branch futureHead
  apply R5StarOutgoingFrames.frame_ext _ ht
  unfold R5StarOutgoingSource.NativeFrame.place Position.translate at hp
  rw [ht] at hp
  exact add_right_cancel hp

/-- The native centre decoder identifies the unique singleton target seed
entry through the already checked seed representation. -/
theorem seed_centre_identifies {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf (ReprR5.blockScale code.tiles.length)
      (Paper.GridLayout.slice.embed x) (ReprR5.centerOff code.tiles.length))=some tau)
    (hd : (R5StarConstruction.layout code hcode hseed 0 []).seedOf tau=some u) :
    x=(nativeSeedInput code hseed).origin ∧ u=code.tileOfId (nativeSeedInput code hseed).tileId := by
  have hw : R5StarDecoderWitness.ExactDecoderWitness code hcode hseed
      (simulator code hcode hseed).seedState x u := .seed tau (by
        rw [Blocks.extract_apply,R5StarRootOwnership.layout_center]
        exact hp) hd
  have hr := hw.represented_eq
  rw [R5StarOutgoingSource.PaperStatic.seedState_raw] at hr
  have hs := R5StarConstruction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Paper.GridLayout.slice
      (simulator code hcode hseed).seed=(code.system hcode).seed at hs
  rw [hs,CanonicalTargetCode.system_seed] at hr
  obtain ⟨entry,hentry,hx,hu⟩ := CanonicalTargetCode.decodeSeed_eq_some hr
  rw [(nativeSeedInput code hseed).seed_eq,List.mem_singleton] at hentry
  subst entry
  exact ⟨hx.symm,hu.symm⟩

/-- A binding candidate makes the exact facing native branch active. -/
theorem active_of_binding (branch : Fin 4) {t : TileType 2 (GluePort code.Label)}
    (hb : t∈Paper.SideEncoder.bindingSet code hcode
      (code.tileOfId (nativeSeedInput code hseed).tileId)
      (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch))) :
    (nativeSeedInput code hseed).mask hcode branch=true := by
  have hp : 1≤(nativeSeedInput code hseed).tileId+1 ∧
      (nativeSeedInput code hseed).tileId+1≤code.tiles.length :=
    ⟨by omega,by have := R5StarSeedReceiver.seed_tileId_lt code hcode hseed; omega⟩
  rw [←R5StarSeedReceiver.seed_recTile code hcode hseed hp] at hb
  obtain ⟨j,hj,-,-⟩ := R5StarSelectPrefixStations.exists_site_of_mem_bindingSet hp
    (MacroSeedR5Lane.sideIdx branch) (MacroSeedR5Lane.sideIdx branch) hb
  have hjb : Paper.SideEncoder.tileAt code j∈Paper.SideEncoder.bindingSet code hcode
      (CarriedWordSelection.recTile code ((nativeSeedInput code hseed).tileId+1) hp)
      (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch)) := by rw [hj]; exact hb
  have ht := (CarriedWordSelection.takeable_iff_mem_bindingSet code hcode _ hp _ j).2 hjb
  apply List.any_eq_true.mpr
  exact ⟨_,List.getElem_mem _,by simpa only [bne_iff_ne] using ht⟩

/-- Every requested binding tile is realized by a specified TAKE of the
same native-word receiver context. -/
theorem specified_take (branch : Fin 4) (futureHead : EntryRef)
    {t : TileType 2 (GluePort code.Label)}
    (hb : t∈Paper.SideEncoder.bindingSet code hcode
      (code.tileOfId (nativeSeedInput code hseed).tileId)
      (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch))) :
    ∃ (take : SelectStationRole) (k : Nat),
      R5StarCaseEntry.ScriptRole hcode hseed (context (hcode := hcode) (hseed := hseed) branch futureHead) take ∧
      take.IsTake ∧ k<R5SelectSites.siteCount code.tiles.length ∧
      take.column.val=R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k ∧
      R5SelectSites.cand code code.tiles.length
        (2+(context (hcode := hcode) (hseed := hseed) branch futureHead).side) k=some t ∧
      ∀ X : RawAssembly 3 (GluePort String),
        (∀ a∈R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
          (context (hcode := hcode) (hseed := hseed) branch futureHead) take,X a.1=some a.2) →
        (representation code hcode hseed).represented Paper.GridLayout.slice X
          (seedQ6Receiver code hseed branch)=some t := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  have hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1 c.original.bits
      ((nativeSeedInput code hseed).tileId+1) (MacroSeedR5Lane.sideIdx branch) :=
    R5StarSeedReceiver.seed_word_encodes code hcode hseed branch
  rw [←R5StarSeedReceiver.seed_recTile code hcode hseed hEnc.1] at hb
  obtain ⟨j,hj,hk,hcand⟩ := R5StarSelectPrefixStations.exists_site_of_mem_bindingSet hEnc.1
    (MacroSeedR5Lane.sideIdx branch) (2+c.side) hb
  have hjb : Paper.SideEncoder.tileAt code j∈Paper.SideEncoder.bindingSet code hcode
      (CarriedWordSelection.recTile code ((nativeSeedInput code hseed).tileId+1) hEnc.1)
      (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch)) := by rw [hj]; exact hb
  obtain ⟨take,hrole,htake,hcol⟩ := R5StarSelectTakeRealized.takeRole_exists c hEnc j hjb
  exact ⟨take,_,hrole,htake,hk,hcol,hcand,fun X hall =>
    R5StarDesiredTakeContinuation.decode c hEnc take hrole htake _ hk hcol t hcand X hall⟩


/-- A positive requested bond from the actual literal seed-centre branch
selects an active facing native branch, its original-word receiver context,
and a TAKE whose completed desired list decodes the requested tile. -/
theorem seedContextAndSpecifiedTake_of_seedCentre (y : Position 2) (e : Direction 2)
    (t u : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf (ReprR5.blockScale code.tiles.length)
      (Paper.GridLayout.slice.embed (Position.translate e.step y)) (ReprR5.centerOff code.tiles.length))=some tau)
    (hd : (R5StarConstruction.layout code hcode hseed 0 []).seedOf tau=some u)
    (futureHead : EntryRef) :
    ∃ branch : Fin 4,
      (nativeSeedInput code hseed).mask hcode branch=true ∧
      (context (hcode := hcode) (hseed := hseed) branch futureHead).receiver=y ∧
      R5StarReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed)
        (context (hcode := hcode) (hseed := hseed) branch futureHead) ∧
      ∃ (take : SelectStationRole) (k : Nat),
        R5StarCaseEntry.ScriptRole hcode hseed (context (hcode := hcode) (hseed := hseed) branch futureHead) take ∧
        take.IsTake ∧ k<R5SelectSites.siteCount code.tiles.length ∧
        take.column.val=R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k ∧
        R5SelectSites.cand code code.tiles.length
          (2+(context (hcode := hcode) (hseed := hseed) branch futureHead).side) k=some t ∧
        ∀ X : RawAssembly 3 (GluePort String),
          (∀ a∈R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
            (context (hcode := hcode) (hseed := hseed) branch futureHead) take,X a.1=some a.2) →
          (representation code hcode hseed).represented Paper.GridLayout.slice X y=some t := by
  obtain ⟨hx,hu⟩ := seed_centre_identifies tau hp hd
  obtain ⟨s,hs⟩ := R5StarDeliveryGeometry.side_of_dir e
  have hdest : R5ServiceInstallLayout.destination ((nativeSeedInput code hseed).origin,s)=y := by
    rw [←hx]
    exact (R5StarDeliveryGeometry.dest_iff y e s).2 hs
  have hb := R5StarDeliveryGeometry.bondSide hcode t u e s hs ht hbond
  rw [hu] at hb
  let branch := MacroSeedR5Lane.sideIdx s
  have hb' : t∈Paper.SideEncoder.bindingSet code hcode
      (code.tileOfId (nativeSeedInput code hseed).tileId)
      (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch)) := by
    simpa only [branch,R5SeedInput.sideIdx_sideIdx] using hb
  have ha := active_of_binding branch hb'
  have hrecv : seedQ6Receiver code hseed branch=y := by
    simpa only [seedQ6Receiver,branch,R5SeedInput.sideIdx_sideIdx] using hdest
  obtain ⟨take,k,hr,htake,hk,hcol,hcand,hdecode⟩ := specified_take branch futureHead hb'
  refine ⟨branch,ha,hrecv,context_seedAnchored branch futureHead ha,take,k,hr,htake,hk,hcol,hcand,?_⟩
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
end Tile.Section4.Round3.R5StarSeedDesiredReceiver
