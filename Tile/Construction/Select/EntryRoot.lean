/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseEntry
import Tile.Construction.Progress.PreEntryDeep
import Tile.Construction.Return.Take
import Tile.Construction.Invariant.CleanRoot
import Tile.Construction.Invariant.ParentPresent

/-! # The actual parent of the prospective SELECT entry

An actual SELECT occurrence in an undecoded receiver has a column-zero,
slot-zero station ancestor. Every anchored entry role has that ancestor's
position and full tile: its empty input prefix fixes state 3, and the first
slot is the well-formed table's LU slot. Its raw positive parent is already
present in the final state and therefore supplies the prospective script root.
-/
set_option autoImplicit false
namespace Tile.Construction.Select.EntryRoot
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry
open Tile.Construction.Progress.CaseClaimNoEntry
open Tile.Construction.Progress.FiniteEnvelope Tile.Construction.Invariant.ParentPresent
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The empty input prefix fixes SELECT's source control to its start state. -/
theorem entry_source (role : SelectStationRole) (hcol : role.column.val = 0) :
    role.trace.row.s = 3 := by
  have hp : Tile.Construction.Select.PrefixEffect.OutputPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd)
      3 [] role.trace.writtenPrefix role.trace.state := by
    simpa only [hcol, List.take_zero] using role.trace.path
  have key : ∀ {D : Tile.Construction.Select.Select.Data} {s t : Nat} {out : List Bool},
      Tile.Construction.Select.PrefixEffect.OutputPath D s [] out t → t = s := by
    intro D s t out hp
    cases hp
    rfl
  have hs : role.trace.state = 3 := key hp
  exact role.trace.source_eq.trans hs

/-- Every even column-zero, slot-zero station has the same side's `LU(3)` tile. -/
theorem entry_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hcol : role.column.val = 0) (hslot : role.slot.val = 0) :
    role.tile =
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        role.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
          (false,l))
        ((Tile.Construction.Family.Select.evenData role.side).luTile 3)) := by
  let D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd
  have hD : D = Tile.Construction.Family.Select.evenData role.side := by
    dsimp only [D]; rw [hodd]; rfl
  have hW : D.WF := by rw [hD]; exact Tile.Construction.Select.ExitTake.evenData_wf _
  have hz : 0 < (D.slots role.trace.row.b role.trace.row.bp).length := by
    have := role.slot.isLt
    simpa only [hslot] using this
  have hhead := hW.head role.trace.row.b role.trace.row.bp
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hz] at hhead
  have hsource : role.station.sourceSlot =
      (Tile.Construction.Select.Select.pos (-1) 1 1, D.luKind,
          Tile.Construction.Select.Select.Mode.plain) := by
    simpa only
        [SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
      hslot] using Option.some.inj hhead
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
  change Tile.Construction.Frames.Frozen.tile _ (GlueLift.liftTile _
      (D.tile role.station.sourceSlot.2.1
    role.trace.row)) = _
  rw [hsource, hW.tile_lu, entry_source role hcol, hD]
  simp only [SelectStationRole.station, hodd]

/-- All anchored entry roles agree on both position and full tile. -/
theorem entry_move_eq (context : ReceiverContext code) (a b : SelectStationRole)
    (ha : IsEntryRole hcode hseed context a) (hb : IsEntryRole hcode hseed context b) :
    a.position = b.position ∧ a.tile = b.tile := by
  refine ⟨?_, ?_⟩
  · rw [Tile.Construction.Progress.PreEntryDeep.lu_position context a ha,
      Tile.Construction.Progress.PreEntryDeep.lu_position context b hb]
  · rw [entry_tile a ha.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2,
      entry_tile b hb.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2, ha.2.1, hb.2.1]

/-- Actual SELECT material supplies an actual native entry station. -/
theorem entry_actual : Setting4 code hcode hseed fun _ placements run raw ancestry c =>
    ∃ (o : (SourceHistory.finite placements run).NonseedOccurrence)
      (role : SelectStationRole)
          (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectStation role choice ∧
        IsEntryRole hcode hseed c role := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
  obtain ⟨o, hos | hor⟩ := hsel
  · obtain ⟨role, choice, hreg, howner⟩ := hos
    have hs := station_anchored ancestry hclaim hreg howner
    obtain ⟨a, r, ch, hreg', hcol, hrole⟩ :
        ∃ (a : (SourceHistory.finite placements run).NonseedOccurrence)
          (r : SelectStationRole)
              (ch : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
          (ancestry.registration a).source = .selectStation r ch ∧
            r.column.val = 0 ∧ ScriptRole hcode hseed c r := by
      by_cases hc : role.column.val = 0
      · exact ⟨o, role, choice, hreg, hc, hs⟩
      · obtain ⟨a,r,ch,-,hr,hcol,-,hw,hside,hodd,hframe⟩ :=
          Tile.Construction.Invariant.SourceAncestry.station_column_ancestor ancestry o role choice
              hreg 0 (by omega)
        exact ⟨a,r,ch,hr,hcol,hw.trans hs.1,hside.trans hs.2.1,
          hodd.trans hs.2.2.1,hframe.trans hs.2.2.2⟩
    obtain ⟨a0,r0,ch0,-,hr0,hcol0,hslot0,hw0,hs0,ho0,hf0⟩ :=
      Tile.Construction.Invariant.SourceAncestry.station_slot_ancestor ancestry a r ch hreg' 0
          (Nat.zero_le _)
    exact ⟨a0,r0,ch0,hr0,hw0.trans hrole.1,hs0.trans hrole.2.1,
      ho0.trans hrole.2.2.1,hf0.trans hrole.2.2.2,hcol0.trans hcol,hslot0⟩
  · obtain ⟨role,choice,hreg,howner⟩ := hor
    have hdec := Tile.Construction.Return.Take.noPostSelectBeforeDecode_of_encoded
      (Tile.Construction.Transport.SenderPrime.cdInputEncoded
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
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
  · rw [Tile.Construction.Platform.Construction.simulator_temperature, ht]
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
end Tile.Construction.Select.EntryRoot

#print axioms Tile.Construction.Select.EntryRoot.entry_tile
#print axioms Tile.Construction.Select.EntryRoot.entry_actual
#print axioms Tile.Construction.Select.EntryRoot.entry_parent_present
#print axioms Tile.Construction.Select.EntryRoot.entryRootPresent
