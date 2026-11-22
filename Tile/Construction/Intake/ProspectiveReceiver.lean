/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveredContext
import Tile.Construction.Chain.FactsOfEnvelope
import Tile.Construction.Intake.SourceSelection
import Tile.Construction.Intake.DeliveryGeometry
import Tile.Construction.Select.TakeRealized
import Tile.Construction.Progress.CaseEntrySf

/-! # Prospective receiver data of an actual canonical outgoing root

The context's input is the actual canonical final bay word. Its receiver and side are
chosen from that bay's outgoing edge; the supplied gate/head references and version
are future metadata, with no claim that those references are registered or occupied.
This module does not assert delivery-prefix production or ambient compatibility.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.ProspectiveReceiver
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Edge)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Intake.SourceSelection
open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide exitSide)
open Tile.Construction.Passes.Out.CarriedWord (outMarks)
open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
variable {x : Position 2} {u : TileType 2 (GluePort code.Label)}

/-- The actual selected root names the inventory index of its decoded source tile. -/
theorem selected_tile (sel : SourceSelection cert x u) :
    code.tileOfId sel.root.chosen.val = u := by
  obtain ⟨hp, hu⟩ := sel.value
  have ht : Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1)
      hp =
      code.tileOfId sel.root.chosen.val := by
    simp [Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt,
      CanonicalTargetCode.tileOfId, List.getD_eq_getElem?_getD, sel.chosen_lt]
  exact ht.symm.trans hu.symm

theorem selected_index (sel : SourceSelection cert x u) :
    Tile.Construction.Model.WordCodec.tileIdx code u = sel.root.chosen.val := by
  calc
    _ = Tile.Construction.Model.WordCodec.tileIdx code (code.tileOfId sel.root.chosen.val) :=
      congrArg (Tile.Construction.Model.WordCodec.tileIdx code) (selected_tile sel).symm
    _ = _ := Tile.Construction.Model.WordCodec.tileIdx_tileOfId code hcode _ sel.chosen_lt

/-- Rendered equality is sufficient; no equality of the unused content table is claimed. -/
theorem final_word_completed (sel : SourceSelection cert x u) (bay : Fin 3) :
    Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root bay =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length
        (-sel.root.side) (chainDigits bay) u := by
  have hr := Tile.Construction.Chain.FactsOfEnvelope.renderedEq_spent
    (Tile.Construction.Chain.FactsOfEnvelope.renderedEq_cK sel.canonical bay) (chainId bay)
  have hm : { Tile.Construction.Passes.Out.OutgoingEnvelope.mk0 sel.root bay with sstar := none } =
      outMarks sel.root.side
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode (chainDigits bay)
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Model.WordCodec.tileIdx code u + 1) := by
    rw [selected_index sel]
    rfl
  unfold Tile.Construction.Passes.Out.OutgoingEnvelope.wFin
  rw [Tile.Construction.Transport.RenderFields.render_congr hr, hm,
      Tile.Construction.Intake.DeliverySource.completedWord_eq,
    neg_neg, digVal_chainDigits]

/-- The bay's actual installed exit edge, from the selected root's owner. -/
def edge (sel : SourceSelection cert x u) (bay : Fin 3) : Edge :=
  (sel.root.word.sender, exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex sel.root.side)
      bay)

/-- Future metadata constructs a context; it does not assert an actual receiver occurrence. -/
def context (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) : ReceiverContext code :=
  Tile.Construction.Intake.DeliveredContext.deliveredContext hcode
    (destination (edge sel bay)) (receivingSide (edge sel bay))
    futureGate futureHead sel.root.word.job futureVersion
    (-sel.root.side) (chainDigits bay) u

theorem context_original_bits (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).original.bits =
      Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root bay :=
  (final_word_completed sel bay).symm

theorem context_receiver (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).receiver = destination (edge sel bay) :=
        rfl

theorem context_encodes (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (context sel bay futureGate futureHead futureVersion).original.bits
      (sel.root.chosen.val + 1) (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side
          (chainId bay)) := by
  have hu : u ∈ code.tileFinset := by
    rw [← selected_tile sel]
    rw [Tile.Construction.Model.WordCodec.tileOfId_eq_getElem code _ sel.chosen_lt]
    simpa [Tile.Construction.Encoding.SideEncoder.tileAt, List.getElem_map] using
      Tile.Construction.Encoding.SideEncoder.tileAt_mem_tileFinset code
          ⟨sel.root.chosen.val, sel.chosen_lt⟩
  have h := Tile.Construction.Intake.DeliveredContext.deliveredContext_encodes hcode
    (destination (edge sel bay)) (receivingSide (edge sel bay)) futureGate futureHead
    sel.root.word.job futureVersion (-sel.root.side) (chainDigits bay) u hu
  rw [selected_index sel, neg_neg, digVal_chainDigits] at h
  exact h


theorem bay_exit_segment (d : Fin 4) (bay : Fin 3) :
    Tile.Construction.Passes.Out.CarriedWord.outSide d (chainId bay) =
        exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d) bay := by
  have hi : (Tile.Construction.Chain.RetentionCommit.faceIdx
      (Tile.Construction.Model.ServiceInstallLayout.slotSite bay)).val = chainId bay := by
    fin_cases bay <;> rfl
  simpa only [hi, neg_neg, Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex] using
    Tile.Construction.Model.WordCodec.outSide_neg_exit (-d) bay

theorem context_encodes_exit (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (context sel bay futureGate futureHead futureVersion).original.bits
      (sel.root.chosen.val + 1) (edge sel bay).2 := by
  rw [show (edge sel bay).2 = Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side
      (chainId bay) from
    (bay_exit_segment sel.root.side bay).symm]
  exact context_encodes sel bay futureGate futureHead futureVersion

theorem context_frame (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).firstFrame =
      ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length (edge sel bay) 0,
          (edge sel bay).2⟩ :=
  Tile.Construction.Intake.DeliveryGeometry.firstFrame_of_edge _ (edge sel bay).1 (edge sel bay).2
      rfl rfl

theorem selected_record (sel : SourceSelection cert x u)
    (hp : 1 ≤ sel.root.chosen.val + 1 ∧ sel.root.chosen.val + 1 ≤ code.tiles.length) :
    Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hp =
        u := by
  have ht : Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1)
      hp =
      code.tileOfId sel.root.chosen.val := by
    simp [Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt,
      CanonicalTargetCode.tileOfId, List.getD_eq_getElem?_getD, sel.chosen_lt]
  exact ht.trans (selected_tile sel)

/-- Membership uses the complete retained option path of this particular TAKE. -/
theorem take_mem (take : SelectStationRole) :
    take ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨⟨take.slot.val, Nat.lt_succ_self _⟩, List.mem_finRange _, ?_⟩
  cases take
  rfl

theorem prefix_mem (take : SelectStationRole) (column : Nat) (hlt : column < take.column.val)
    (slot : Fin ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      (Tile.Construction.Progress.CaseEntrySf.prefixColumn take column hlt).row.b
      (Tile.Construction.Progress.CaseEntrySf.prefixColumn take column hlt).row.bp).length) :
    Tile.Construction.Progress.CaseEntrySf.prefixStation take column hlt slot ∈
        Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨⟨column, hlt⟩, List.mem_finRange _, ?_⟩
  apply List.mem_map.mpr
  exact ⟨slot, List.mem_finRange _, rfl⟩

/-- Exact decoding is conditional on the future claim and the coherent SELECT list's cells.
No occurrence or current occupancy is asserted by this implication. -/
theorem decode_from_script (c : ReceiverContext code) {p : Nat} {side : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.original.bits p side)
    (take : SelectStationRole) (hrole : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        c take)
    (htake : take.IsTake) (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount
        code.tiles.length)
    (hcol : take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 k)
    (t : TileType 2 (GluePort code.Label))
    (hcand : Tile.Construction.Select.Sites.cand code code.tiles.length (2 + c.side) k = some t)
    (X : RawAssembly 3 (GluePort String))
    (hclaim : X (c.centre hcode hseed) = some c.claimTile)
    (hall : ∀ a ∈ Tile.Construction.Progress.CaseEntry.entryScript
        (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take),
      X a.1 = some a.2) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
        c.receiver = some t := by
  apply Tile.Construction.Progress.CaseEntrySf.take_decodes_exact c hEnc take hrole htake k hk hcol
      t hcand X hclaim
  · exact hall _ (List.mem_map.mpr ⟨take, take_mem take, rfl⟩)
  · intro j hj hlt h8
    exact hall _ (List.mem_map.mpr ⟨_, prefix_mem take _ hlt ⟨8, h8⟩, rfl⟩)

/-- A bay facing the requested target constructs a TAKE of that exact binding tile.
The seed-source branch is outside this nonseed SourceSelection factory. -/
theorem specified_take_exists (y : Position 2) (e : Direction 2)
    (sel : SourceSelection cert (Position.translate e.step y) u) (bay : Fin 3)
    (hface : destination (edge sel bay) = y)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    ∃ (take : SelectStationRole) (j : Fin code.tiles.length),
      let c := context sel bay futureGate futureHead futureVersion
      let k := Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length
        (sel.root.chosen.val + 1) (edge sel bay).2 j.val
      Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed c take ∧ take.IsTake ∧
      k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
      Tile.Construction.Select.Sites.cand code code.tiles.length (2 + c.side) k = some t ∧
      Tile.Construction.Intake.DeliveryLinks.Serial
          (Tile.Construction.Progress.CaseEntry.entryScript
          (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take)) ∧
      ∀ (X : RawAssembly 3 (GluePort String)),
        X (c.centre hcode hseed) = some c.claimTile →
        (∀ a ∈ Tile.Construction.Progress.CaseEntry.entryScript
            (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take), X a.1 = some a.2) →
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
            y = some t := by
  let c := context sel bay futureGate futureHead futureVersion
  have hEnc := context_encodes_exit sel bay futureGate futureHead futureVersion
  have hrec := selected_record sel hEnc.1
  have hback : Tile.Construction.Model.ServiceInstallLayout.sideStep (edge sel bay).2 =
      -e.step := by
    apply (Tile.Construction.Intake.DeliveryGeometry.dest_iff y e (edge sel bay).2).mp
    have he : edge sel bay = (Position.translate e.step y, (edge sel bay).2) := by
      apply Prod.ext
      · exact sel.root_sender
      · rfl
    rw [he] at hface
    exact hface
  have hbind : t ∈ Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir (edge sel bay).2) := by
    rw [hrec]
    exact Tile.Construction.Intake.DeliveryGeometry.bondSide hcode t u e (edge sel bay).2 hback ht
        hb
  obtain ⟨j, hjtile, hk, hcand⟩ :=
      Tile.Construction.Select.PrefixStations.exists_site_of_mem_bindingSet
    (hcode := hcode) hEnc.1 (edge sel bay).2 (2 + c.side) hbind
  have hbindj : Tile.Construction.Encoding.SideEncoder.tileAt code j ∈
      Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir (edge sel bay).2) := by
    rw [hjtile]
    exact hbind
  obtain ⟨take, hrole, htake, hcol⟩ :=
    Tile.Construction.Select.TakeRealized.takeRole_exists (hcode := hcode) (hseed := hseed) c hEnc j
        hbindj
  refine ⟨take, j, hrole, htake, hk, hcol, hcand,
    Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_serial take hrole.2.2.1, ?_⟩
  intro X hclaim hall
  have hdec := decode_from_script c hEnc take hrole htake _ hk hcol t hcand X hclaim hall
  have hy : c.receiver = y := hface
  rw [hy] at hdec
  exact hdec

#print axioms selected_index
#print axioms final_word_completed
#print axioms context
#print axioms context_original_bits
#print axioms context_encodes
#print axioms context_encodes_exit
#print axioms context_frame
#print axioms decode_from_script
#check specified_take_exists
#print axioms specified_take_exists
end
end Tile.Construction.Intake.ProspectiveReceiver
