/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDeliveredContext
import Tile.Section4.Round3.R5StarChainFactsOfEnvelope
import Tile.Section4.Round3.R5StarSourceSelection
import Tile.Section4.Round3.R5StarDeliveryGeometry
import Tile.Section4.Round3.R5StarSelectTakeRealized
import Tile.Section4.Round3.R5StarCaseEntrySf

/-! # Prospective receiver data of an actual canonical outgoing root

The context's input is the actual canonical final bay word. Its receiver and side are
chosen from that bay's outgoing edge; the supplied gate/head references and version
are future metadata, with no claim that those references are registered or occupied.
This module does not assert delivery-prefix production or ambient compatibility.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarProspectiveReceiver
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Edge)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarSourceSelection
open R5ServiceInstallLayout (destination incoming receivingSide exitSide)
open CarriedWord (outMarks)
open FanStructuralWord (chainDigits chainId digVal_chainDigits)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : R5StarAdm0.LineageCertificate code hcode hseed G alpha}
variable {x : Position 2} {u : TileType 2 (GluePort code.Label)}

/-- The actual selected root names the inventory index of its decoded source tile. -/
theorem selected_tile (sel : SourceSelection cert x u) :
    code.tileOfId sel.root.chosen.val = u := by
  obtain ⟨hp, hu⟩ := sel.value
  have ht : CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hp =
      code.tileOfId sel.root.chosen.val := by
    simp [CarriedWordSelection.recTile, Paper.SideEncoder.tileAt,
      CanonicalTargetCode.tileOfId, List.getD_eq_getElem?_getD, sel.chosen_lt]
  exact ht.symm.trans hu.symm

theorem selected_index (sel : SourceSelection cert x u) :
    R5WordCodec.tileIdx code u = sel.root.chosen.val := by
  calc
    _ = R5WordCodec.tileIdx code (code.tileOfId sel.root.chosen.val) :=
      congrArg (R5WordCodec.tileIdx code) (selected_tile sel).symm
    _ = _ := R5WordCodec.tileIdx_tileOfId code hcode _ sel.chosen_lt

/-- Rendered equality is sufficient; no equality of the unused content table is claimed. -/
theorem final_word_completed (sel : SourceSelection cert x u) (bay : Fin 3) :
    R5StarOutgoingEnvelope.wFin sel.root bay =
      R5DeliverySource.completedWord code hcode code.tiles.length
        (-sel.root.side) (chainDigits bay) u := by
  have hr := R5StarChainFactsOfEnvelope.renderedEq_spent
    (R5StarChainFactsOfEnvelope.renderedEq_cK sel.canonical bay) (chainId bay)
  have hm : { R5StarOutgoingEnvelope.mk0 sel.root bay with sstar := none } =
      outMarks sel.root.side
        (CarriedWordSelection.codeContent code hcode (chainDigits bay)
          (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length))
        (R5WordCodec.tileIdx code u + 1) := by
    rw [selected_index sel]
    rfl
  unfold R5StarOutgoingEnvelope.wFin
  rw [R5StarRenderFields.render_congr hr, hm, R5DeliverySource.completedWord_eq,
    neg_neg, digVal_chainDigits]

/-- The bay's actual installed exit edge, from the selected root's owner. -/
def edge (sel : SourceSelection cert x u) (bay : Fin 3) : Edge :=
  (sel.root.word.sender, exitSide (CBPElbow.cbpFrameIndex sel.root.side) bay)

/-- Future metadata constructs a context; it does not assert an actual receiver occurrence. -/
def context (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat) : ReceiverContext code :=
  R5StarDeliveredContext.deliveredContext hcode
    (destination (edge sel bay)) (receivingSide (edge sel bay))
    futureGate futureHead sel.root.word.job futureVersion
    (-sel.root.side) (chainDigits bay) u

theorem context_original_bits (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).original.bits =
      R5StarOutgoingEnvelope.wFin sel.root bay :=
  (final_word_completed sel bay).symm

theorem context_receiver (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).receiver = destination (edge sel bay) := rfl

theorem context_sender (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).original.sender = sel.root.word.sender := by
  change (incoming (destination (edge sel bay)) (receivingSide (edge sel bay))).1 = _
  rw [R5ServiceInstallLayout.incoming_destination]
  rfl

theorem context_encodes (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat) :
    R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      (context sel bay futureGate futureHead futureVersion).original.bits
      (sel.root.chosen.val + 1) (CarriedWord.outSide sel.root.side (chainId bay)) := by
  have hu : u ∈ code.tileFinset := by
    rw [← selected_tile sel]
    rw [R5WordCodec.tileOfId_eq_getElem code _ sel.chosen_lt]
    simpa [Paper.SideEncoder.tileAt, List.getElem_map] using
      Paper.SideEncoder.tileAt_mem_tileFinset code ⟨sel.root.chosen.val, sel.chosen_lt⟩
  have h := R5StarDeliveredContext.deliveredContext_encodes hcode
    (destination (edge sel bay)) (receivingSide (edge sel bay)) futureGate futureHead
    sel.root.word.job futureVersion (-sel.root.side) (chainDigits bay) u hu
  rw [selected_index sel, neg_neg, digVal_chainDigits] at h
  exact h


theorem bay_exit_segment (d : Fin 4) (bay : Fin 3) :
    CarriedWord.outSide d (chainId bay) = exitSide (CBPElbow.cbpFrameIndex d) bay := by
  have hi : (RetentionR5Commit.faceIdx (R5ServiceInstallLayout.slotSite bay)).val = chainId bay := by
    fin_cases bay <;> rfl
  simpa only [hi, neg_neg, CBPElbow.cbpFrameIndex] using
    R5WordCodec.outSide_neg_exit (-d) bay

theorem context_encodes_exit (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat) :
    R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      (context sel bay futureGate futureHead futureVersion).original.bits
      (sel.root.chosen.val + 1) (edge sel bay).2 := by
  rw [show (edge sel bay).2 = CarriedWord.outSide sel.root.side (chainId bay) from
    (bay_exit_segment sel.root.side bay).symm]
  exact context_encodes sel bay futureGate futureHead futureVersion

theorem context_frame (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).firstFrame =
      ⟨R5LaneR5.laneCell code.tiles.length (edge sel bay) 0, (edge sel bay).2⟩ :=
  R5StarDeliveryGeometry.firstFrame_of_edge _ (edge sel bay).1 (edge sel bay).2 rfl rfl

theorem selected_record (sel : SourceSelection cert x u)
    (hp : 1 ≤ sel.root.chosen.val + 1 ∧ sel.root.chosen.val + 1 ≤ code.tiles.length) :
    CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hp = u := by
  have ht : CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hp =
      code.tileOfId sel.root.chosen.val := by
    simp [CarriedWordSelection.recTile, Paper.SideEncoder.tileAt,
      CanonicalTargetCode.tileOfId, List.getD_eq_getElem?_getD, sel.chosen_lt]
  exact ht.trans (selected_tile sel)

/-- Membership uses the complete retained option path of this particular TAKE. -/
theorem take_mem (take : SelectStationRole) :
    take ∈ R5StarCaseEntrySf.rolesThroughTake take := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨⟨take.slot.val, Nat.lt_succ_self _⟩, List.mem_finRange _, ?_⟩
  cases take
  rfl

theorem prefix_mem (take : SelectStationRole) (column : Nat) (hlt : column < take.column.val)
    (slot : Fin ((R5StarOutgoingSource.cbpData take.side take.odd).slots
      (R5StarCaseEntrySf.prefixColumn take column hlt).row.b
      (R5StarCaseEntrySf.prefixColumn take column hlt).row.bp).length) :
    R5StarCaseEntrySf.prefixStation take column hlt slot ∈ R5StarCaseEntrySf.rolesThroughTake take := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨⟨column, hlt⟩, List.mem_finRange _, ?_⟩
  apply List.mem_map.mpr
  exact ⟨slot, List.mem_finRange _, rfl⟩

/-- Exact decoding is conditional on the future claim and the coherent SELECT list's cells.
No occurrence or current occupancy is asserted by this implication. -/
theorem decode_from_script (c : ReceiverContext code) {p : Nat} {side : Fin 4}
    (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      c.original.bits p side)
    (take : SelectStationRole) (hrole : R5StarCaseEntry.ScriptRole hcode hseed c take)
    (htake : take.IsTake) (k : Nat) (hk : k < R5SelectSites.siteCount code.tiles.length)
    (hcol : take.column.val = R5SelectSites.siteBit code.tiles.length
      (ScaleR5.widths code.tiles.length).1 k)
    (t : TileType 2 (GluePort code.Label))
    (hcand : R5SelectSites.cand code code.tiles.length (2 + c.side) k = some t)
    (X : RawAssembly 3 (GluePort String))
    (hclaim : X (c.centre hcode hseed) = some c.claimTile)
    (hall : ∀ a ∈ R5StarCaseEntry.entryScript (R5StarCaseEntrySf.rolesThroughTake take),
      X a.1 = some a.2) :
    (representation code hcode hseed).represented Paper.GridLayout.slice X c.receiver = some t := by
  apply R5StarCaseEntrySf.take_decodes_exact c hEnc take hrole htake k hk hcol t hcand X hclaim
  · exact hall _ (List.mem_map.mpr ⟨take, take_mem take, rfl⟩)
  · intro j hj hlt h8
    exact hall _ (List.mem_map.mpr ⟨_, prefix_mem take _ hlt ⟨8, h8⟩, rfl⟩)

/-- A bay facing the requested target constructs a TAKE of that exact binding tile.
The seed-source branch is outside this nonseed SourceSelection factory. -/
theorem specified_take_exists (y : Position 2) (e : Direction 2)
    (sel : SourceSelection cert (Position.translate e.step y) u) (bay : Fin 3)
    (hface : destination (edge sel bay) = y)
    (futureGate futureHead : R5StarOutgoingSource.EntryRef) (futureVersion : Nat)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    ∃ (take : SelectStationRole) (j : Fin code.tiles.length),
      let c := context sel bay futureGate futureHead futureVersion
      let k := R5StarSelectPrefixStations.bindingSite code.tiles.length
        (sel.root.chosen.val + 1) (edge sel bay).2 j.val
      R5StarCaseEntry.ScriptRole hcode hseed c take ∧ take.IsTake ∧
      k < R5SelectSites.siteCount code.tiles.length ∧
      take.column.val = R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k ∧
      R5SelectSites.cand code code.tiles.length (2 + c.side) k = some t ∧
      R5StarDeliveryLinks.Serial (R5StarCaseEntry.entryScript (R5StarCaseEntrySf.rolesThroughTake take)) ∧
      ∀ (X : RawAssembly 3 (GluePort String)),
        X (c.centre hcode hseed) = some c.claimTile →
        (∀ a ∈ R5StarCaseEntry.entryScript (R5StarCaseEntrySf.rolesThroughTake take), X a.1 = some a.2) →
        (representation code hcode hseed).represented Paper.GridLayout.slice X y = some t := by
  let c := context sel bay futureGate futureHead futureVersion
  have hEnc := context_encodes_exit sel bay futureGate futureHead futureVersion
  have hrec := selected_record sel hEnc.1
  have hback : R5ServiceInstallLayout.sideStep (edge sel bay).2 = -e.step := by
    apply (R5StarDeliveryGeometry.dest_iff y e (edge sel bay).2).mp
    have he : edge sel bay = (Position.translate e.step y, (edge sel bay).2) := by
      apply Prod.ext
      · exact sel.root_sender
      · rfl
    rw [he] at hface
    exact hface
  have hbind : t ∈ Paper.SideEncoder.bindingSet code hcode
      (CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hEnc.1)
      (CarriedWordSelection.segDir (edge sel bay).2) := by
    rw [hrec]
    exact R5StarDeliveryGeometry.bondSide hcode t u e (edge sel bay).2 hback ht hb
  obtain ⟨j, hjtile, hk, hcand⟩ := R5StarSelectPrefixStations.exists_site_of_mem_bindingSet
    (hcode := hcode) hEnc.1 (edge sel bay).2 (2 + c.side) hbind
  have hbindj : Paper.SideEncoder.tileAt code j ∈ Paper.SideEncoder.bindingSet code hcode
      (CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hEnc.1)
      (CarriedWordSelection.segDir (edge sel bay).2) := by
    rw [hjtile]
    exact hbind
  obtain ⟨take, hrole, htake, hcol⟩ :=
    R5StarSelectTakeRealized.takeRole_exists (hcode := hcode) (hseed := hseed) c hEnc j hbindj
  refine ⟨take, j, hrole, htake, hk, hcol, hcand,
    R5StarCaseEntrySf.rolesThroughTake_serial take hrole.2.2.1, ?_⟩
  intro X hclaim hall
  have hdec := decode_from_script c hEnc take hrole htake _ hk hcol t hcand X hclaim hall
  have hy : c.receiver = y := hface
  rw [hy] at hdec
  exact hdec

#print axioms selected_index
#print axioms final_word_completed
#print axioms context
#print axioms context_original_bits
#print axioms context_sender
#print axioms context_encodes
#print axioms context_encodes_exit
#print axioms context_frame
#print axioms decode_from_script
#check specified_take_exists
#print axioms specified_take_exists
end
end Tile.Section4.Round3.R5StarProspectiveReceiver
