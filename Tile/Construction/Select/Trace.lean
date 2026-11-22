/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.SourceAncestry

/-! # Written prefixes along actual SELECT station ancestry

Along the actual raw ancestry of a registered SELECT station, the written
prefix of the option path is inherited: serial and pending slot edges keep it,
and a column edge appends the written bit of the previous column's last slot
(`SelectStationEdge`). After the choice slot of an even read-zero row the row
is fixed: a pending refinement needs `choiceReached = false`.

* `stationEdge_trace`: the per-edge facts;
* `choiceReached_of_eight`: an even read-zero station at slot `≥ 8` has reached
  its choice;
* `slot_ancestor_trace`: every earlier slot of the same column is an ancestor
  station with the same written prefix, and from slot 8 on with the same row;
* `column_ancestor_trace`: every earlier column `c` has an ancestor station at
  its last slot whose written bit is entry `c` of the descendant's written prefix.

These are the trace-agreement half of `docs/r5-m4-proof.md` §2.4 "actual earlier
advertised PASS stores". -/
set_option autoImplicit false
namespace Tile.Construction.Select.Trace
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The written-prefix facts of one SELECT station edge. -/
theorem stationEdge_trace {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    (after.slot.val = before.slot.val + 1 ∧
        before.trace.writtenPrefix = after.trace.writtenPrefix ∧
        (before.trace.row = after.trace.row ∨ before.choiceReached = false)) ∨
      (after.slot.val = 0 ∧
        after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :=
  match edge with
  | .serial _ _ _ _ _ _ _ row _ written next => Or.inl ⟨next, written, Or.inl row⟩
  | .pending _ _ refinement next =>
      Or.inl ⟨next, refinement.2.2.2.2.2.2.1, Or.inr refinement.2.2.2.2.2.2.2.1⟩
  | .nextColumn _ _ _ _ _ _ _ first _ _ written => Or.inr ⟨first, written⟩

/-- The read bit of a station is its word bit at its column. -/
theorem read_at {r : SelectStationRole} {w : List Bool} {c : Nat}
    (hw : r.word.bits = w) (hc : r.column.val = c) : w[c]? = some r.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key r.word.bits r.column r.trace.row.b r.trace.read_eq.symm hw hc

/-- Two stations of one word at one column read the same bit. -/
theorem read_eq_of {r r' : SelectStationRole} (hw : r.word = r'.word)
    (hc : r.column.val = r'.column.val) : r.trace.row.b = r'.trace.row.b := by
  have h1 := read_at (r := r) (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
      hw) hc
  have h2 := read_at (r := r') rfl rfl
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-- An even read-zero station at slot `≥ 8` has reached its choice slot. -/
theorem choiceReached_of_eight (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : 8 ≤ r.slot.val) : r.choiceReached = true := by
  have key : ∀ (o b : Bool), o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side o).slots b r.trace.row.bp).take
        (r.slot.val+1)).any (fun slot => decide (slot.2.2 =
            Tile.Construction.Select.Select.Mode.choice)) = true := by
    intro o b ho hb'
    subst ho; subst hb'
    have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem r.side r.trace.row.bp
    have h8' : (((Tile.Construction.Family.Select.evenData r.side).slots false r.trace.row.bp).take
        (r.slot.val+1))[8]? =
        some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
          Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
          Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
      rw [List.getElem?_take_of_lt (by omega)]
      exact hget
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_of_getElem? h8', by simp⟩
  unfold SelectStationRole.choiceReached
  exact key r.odd r.trace.row.b hodd hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Every earlier slot of the same column is an ancestor station with the same
written prefix**, and from slot 8 of an even read-zero row on, with the same row. -/
theorem slot_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix = role.trace.writtenPrefix ∧
        (role.odd = false → role.trace.row.b = false → 8 ≤ i →
          role'.trace.row = role.trace.row) := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ => rfl⟩
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, hwp, hrow⟩ | ⟨hslot, -⟩
        · have hcol : role.column.val = before.column.val := by
            rcases hstep with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
          obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf', hwp', hrow'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          refine ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hwp'.trans hwp, ?_⟩
          intro hodd hb h8
          have hodd' : before.odd = false := ho.trans hodd
          have hb' : before.trace.row.b = false :=
            (read_eq_of hw hcol.symm).trans hb
          have hbr : before.trace.row = role.trace.row := by
            rcases hrow with h | h
            · exact h
            · have := choiceReached_of_eight before hodd' hb' (by omega)
              rw [h] at this
              cases this
          exact (hrow' hodd' hb' h8).trans hbr
        · omega

/-- **Every earlier column `c` has an ancestor station at its last slot whose
written bit is entry `c` of the descendant's written prefix.** -/
theorem column_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ c < role.column.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = c ∧
        role'.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role'.side
            role'.odd).slots
          role'.trace.row.b role'.trace.row.bp).length ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix ++ [role'.trace.row.bp] <+: role.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0, hwp0, -⟩ :=
    slot_ancestor_trace ancestry child role choice hsrc 0 (Nat.zero_le _)
  have hle0 := anc_rank_le hanc0
  rcases ancestry.source_edge a0 with hinit | ⟨parent, href, hedge⟩
  · rw [hreg0] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent a0 := href
    have hlt := parentOf_rank_lt hpc
    rw [hreg0] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, -, -⟩ | ⟨-, hwp⟩
        · omega
        · rcases hstep with ⟨hslot', -⟩ | ⟨-, hcol, hlast⟩
          · omega
          · have hpre : before.trace.writtenPrefix ++ [before.trace.row.bp] <+:
                role.trace.writtenPrefix := by
              rw [← hwp0, hwp]
            by_cases hcb : c = before.column.val
            · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
                hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0, hpre⟩
            · rw [← hn] at ih
              obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
                ih _ (by omega) parent rfl before oldChoice hps c (by omega)
              exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
                hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
                hf'.trans (hf.trans hf0),
                hpre'.trans ((List.prefix_append _ _).trans hpre)⟩

/-- The written prefix of a station has its column's length. -/
theorem writtenPrefix_length (r : SelectStationRole) :
    r.trace.writtenPrefix.length = r.column.val := by
  rw [r.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt r.column.isLt)]

/-- **Entry `c` of a station's written prefix is the written bit of its actual
last-slot ancestor at column `c`.** -/
theorem written_of_column_ancestor {role r : SelectStationRole}
    (hpre : r.trace.writtenPrefix ++ [r.trace.row.bp] <+: role.trace.writtenPrefix) :
    role.trace.writtenPrefix[r.column.val]? = some r.trace.row.bp := by
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.getElem?_append_left (by simp [writtenPrefix_length]),
    List.getElem?_append_right (le_of_eq (writtenPrefix_length r)),
    writtenPrefix_length, Nat.sub_self]
  rfl

#print axioms stationEdge_trace
#print axioms read_at
#print axioms read_eq_of
#print axioms choiceReached_of_eight
#print axioms slot_ancestor_trace
#print axioms column_ancestor_trace
#print axioms writtenPrefix_length
#print axioms written_of_column_ancestor

end
end Tile.Construction.Select.Trace
