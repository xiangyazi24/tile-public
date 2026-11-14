/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCaseEntry
import Tile.Section4.Round3.R5StarPreEntryDeep
import Tile.Section4.Round3.R5StarReturnTake
import Tile.Section4.Round3.R5StarCleanRoot
import Tile.Section4.Round3.R5StarParentPresent

/-! # The actual parent of the prospective SELECT entry

An actual SELECT occurrence in an undecoded receiver has a column-zero,
slot-zero station ancestor. Every anchored entry role has that ancestor's
position and full tile: its empty input prefix fixes state 3, and the first
slot is the well-formed table's LU slot. Its raw positive parent is already
present in the final state and therefore supplies the prospective script root.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSelectEntryRoot
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarCaseEntry R5StarCaseClaimNoEntry
open R5StarFiniteEnvelope R5StarParentPresent
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The empty input prefix fixes SELECT's source control to its start state. -/
theorem entry_source (role : SelectStationRole) (hcol : role.column.val = 0) :
    role.trace.row.s = 3 := by
  have hp : SelectPrefixEffect.OutputPath (R5StarOutgoingSource.cbpData role.side role.odd)
      3 [] role.trace.writtenPrefix role.trace.state := by
    simpa only [hcol, List.take_zero] using role.trace.path
  have key : ∀ {D : PassDriverSelect.Data} {s t : Nat} {out : List Bool},
      SelectPrefixEffect.OutputPath D s [] out t → t = s := by
    intro D s t out hp
    cases hp
    rfl
  have hs : role.trace.state = 3 := key hp
  exact role.trace.source_eq.trans hs

/-- Every even column-zero, slot-zero station has the same side's `LU(3)` tile. -/
theorem entry_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hcol : role.column.val = 0) (hslot : role.slot.val = 0) :
    role.tile = FrozenFrames.tile (CBPElbow.cbpFrameIndex role.side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell role.side (false,l))
        ((FamilySelect.evenData role.side).luTile 3)) := by
  let D := R5StarOutgoingSource.cbpData role.side role.odd
  have hD : D = FamilySelect.evenData role.side := by
    dsimp only [D]; rw [hodd]; rfl
  have hW : D.WF := by rw [hD]; exact R5StarSelectExitTake.evenData_wf _
  have hz : 0 < (D.slots role.trace.row.b role.trace.row.bp).length := by
    have := role.slot.isLt
    simpa only [hslot] using this
  have hhead := hW.head role.trace.row.b role.trace.row.bp
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hz] at hhead
  have hsource : role.station.sourceSlot =
      (PassDriverSelect.pos (-1) 1 1, D.luKind, PassDriverSelect.Mode.plain) := by
    simpa only [SelectStationRole.station, R5StarOutgoingSource.CbpStationRole.sourceSlot,
      hslot] using Option.some.inj hhead
  unfold SelectStationRole.tile R5StarOutgoingSource.CbpStationRole.fullTile
    R5StarOutgoingSource.CbpStationRole.sourceTile R5StarOutgoingSource.CbpStationRole.rawTile
  change FrozenFrames.tile _ (GlueLift.liftTile _ (D.tile role.station.sourceSlot.2.1
    role.trace.row)) = _
  rw [hsource, hW.tile_lu, entry_source role hcol, hD]
  simp only [SelectStationRole.station, hodd]

/-- All anchored entry roles agree on both position and full tile. -/
theorem entry_move_eq (context : ReceiverContext code) (a b : SelectStationRole)
    (ha : IsEntryRole hcode hseed context a) (hb : IsEntryRole hcode hseed context b) :
    a.position = b.position ∧ a.tile = b.tile := by
  refine ⟨?_, ?_⟩
  · rw [R5StarPreEntryDeep.lu_position context a ha,
      R5StarPreEntryDeep.lu_position context b hb]
  · rw [entry_tile a ha.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2,
      entry_tile b hb.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2, ha.2.1, hb.2.1]

/-- Actual SELECT material supplies an actual native entry station. -/
theorem entry_actual : Setting4 code hcode hseed fun _ placements run raw ancestry c =>
    ∃ (o : (SourceHistory.finite placements run).NonseedOccurrence)
      (role : SelectStationRole) (choice : Option R5StarOutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectStation role choice ∧
        IsEntryRole hcode hseed c role := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
  obtain ⟨o, hos | hor⟩ := hsel
  · obtain ⟨role, choice, hreg, howner⟩ := hos
    have hs := station_anchored ancestry hclaim hreg howner
    obtain ⟨a, r, ch, hreg', hcol, hrole⟩ :
        ∃ (a : (SourceHistory.finite placements run).NonseedOccurrence)
          (r : SelectStationRole) (ch : Option R5StarOutgoingSource.EntryRef),
          (ancestry.registration a).source = .selectStation r ch ∧
            r.column.val = 0 ∧ ScriptRole hcode hseed c r := by
      by_cases hc : role.column.val = 0
      · exact ⟨o, role, choice, hreg, hc, hs⟩
      · obtain ⟨a,r,ch,-,hr,hcol,-,hw,hside,hodd,hframe⟩ :=
          R5StarSourceAncestry.station_column_ancestor ancestry o role choice hreg 0 (by omega)
        exact ⟨a,r,ch,hr,hcol,hw.trans hs.1,hside.trans hs.2.1,
          hodd.trans hs.2.2.1,hframe.trans hs.2.2.2⟩
    obtain ⟨a0,r0,ch0,-,hr0,hcol0,hslot0,hw0,hs0,ho0,hf0⟩ :=
      R5StarSourceAncestry.station_slot_ancestor ancestry a r ch hreg' 0 (Nat.zero_le _)
    exact ⟨a0,r0,ch0,hr0,hw0.trans hrole.1,hs0.trans hrole.2.1,
      ho0.trans hrole.2.2.1,hf0.trans hrole.2.2.2,hcol0.trans hcol,hslot0⟩
  · obtain ⟨role,choice,hreg,howner⟩ := hor
    have hdec := R5StarReturnTake.noPostSelectBeforeDecode_of_encoded
      (R5StarSenderPrime.cdInputEncoded (R5StarCleanRoot.chainFacts code hcode hseed))
      st placements run raw ancestry materials o role choice hreg
    rw [howner] at hdec
    exact (hdec hund).elim

/-- The raw positive parent of an actual entry remains present in the final state. -/
theorem entry_parent_present : Setting4 code hcode hseed fun st _ _ _ _ c =>
    ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu →
      ∃ (e : Direction 3) (nb : TileType 3 (GluePort String)),
        (simulator code hcode hseed).temperature ≤
          bondStrength (simulator code hcode hseed).glue.interactionLaw lu.tile nb e ∧
        st.1 (Position.translate e.step lu.position) = some nb := by
  intro st placements run raw ancestry materials child c hclaim hsel hund lu hlu
  obtain ⟨o,role,choice,hreg,hrole⟩ :=
    entry_actual st placements run raw ancestry materials child c hclaim hsel hund
  have hm := entry_move_eq c lu role hlu hrole
  have heq := (ancestry.registration o).node_eq
  rw [hreg] at heq
  change (role.position, role.tile) = (_, _) at heq
  have hp : lu.position = ((SourceHistory.finite placements run).placement o).position :=
    hm.1.trans (congrArg Prod.fst heq)
  have ht : lu.tile = ((SourceHistory.finite placements run).placement o).tile :=
    hm.2.trans (congrArg Prod.snd heq)
  obtain ⟨past⟩ := (SourceHistory.finite placements run).finitePast_nonempty o
  refine ⟨(raw.parent o).direction, (raw.parent o).atom.tile, ?_, ?_⟩
  · rw [R5StarConstruction.simulator_temperature, ht]
    exact (raw.parent o).positive
  · rw [hp, (raw.parent o).adjacent]
    exact past_sub o past _ _ (past_parent_present raw o past)

/-- A script whose first role is a native entry has its root parent in the actual state. -/
theorem entryRootPresent (S : ReceiverContext code → List SelectStationRole)
    (hfirst : ∀ c (i : Fin (S c).length), i.val = 0 →
      IsEntryRole hcode hseed c ((S c).get i)) :
    EntryRootPresent code hcode hseed S := by
  intro st placements run raw ancestry materials child c hclaim hsel hund i hi
  have hlen : (entryScript (S c)).length = (S c).length := by simp [entryScript]
  let j : Fin (S c).length := ⟨i.val, by rw [← hlen]; exact i.isLt⟩
  have hget : (entryScript (S c)).get i =
      (((S c).get j).position, ((S c).get j).tile) := by
    change ((S c).map (fun r => (r.position,r.tile)))[i.val] = _
    rw [List.getElem_map]
    rfl
  obtain ⟨e,nb,hbond,hpres⟩ :=
    entry_parent_present st placements run raw ancestry materials child c hclaim hsel hund
      ((S c).get j) (hfirst c j hi)
  refine ⟨e,nb,?_,Or.inr ?_⟩
  · simpa only [hget] using hbond
  · simpa only [hget] using hpres

end
end Tile.Section4.Round3.R5StarSelectEntryRoot

#print axioms Tile.Section4.Round3.R5StarSelectEntryRoot.entry_tile
#print axioms Tile.Section4.Round3.R5StarSelectEntryRoot.entry_actual
#print axioms Tile.Section4.Round3.R5StarSelectEntryRoot.entry_parent_present
#print axioms Tile.Section4.Round3.R5StarSelectEntryRoot.entryRootPresent
