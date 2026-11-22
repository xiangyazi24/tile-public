/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.ParentPresent
import Tile.Construction.Select.Input

/-!
# Raw-parent ancestry of authenticated SELECT and receiver occurrences

The chronology of `docs/r5-m1m2-proof.md` §3.3 (claim-centre and late-pass cases) uses the
actual source ancestors of an old TAKE: its receiver's claim and its earlier SELECT stations.
`Tile.Construction.Invariant.ParentPresent.ancestor_present_producible` transports presence along
the raw-parent relation `ParentOf`; every `AuthenticatedAncestry.source_edge` parent is a `ParentOf`
parent. This file records the needed ancestors as `ParentOf` chains (`Anc`).

* `exists_occurrence`: a nonseed tile of the final assembly is an occurrence of the history;
* `claim_ancestor`: every registered receiver RET or C′/D′ occurrence (and the claim itself)
  has a registered claim of the same receiver context among its ancestors;
* `select_station_ancestor`: every registered SELECT station has, among its ancestors, a
  registered C′/D′ occurrence of a receiver whose `selectWord`, `selectSide`, even parity and
  `selectFrame` it carries (the ancestry form of `select_station_input`);
* `station_slot_ancestor`: every earlier slot of the same column is an ancestor station;
* `station_column_ancestor`: every earlier column has an ancestor station at its last slot;
  both ancestors carry the same word, side, parity and frame.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **A nonseed tile of the final assembly is an occurrence of the history.** -/
theorem exists_occurrence {p : Position 3} {t : TileType 3 (GluePort String)}
    (hfinal : finish.1 p = some t) (hseedp : (simulator code hcode hseed).seed p = none) :
    ∃ o : history.NonseedOccurrence,
      (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement (simulator code hcode hseed) hfinal with
      hstart | ⟨pl, hmem, hpos, htile⟩
    · change (simulator code hcode hseed).seed p = some t at hstart
      rw [hseedp] at hstart; exact absurd hstart (by simp)
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨(⟨i, hi⟩ : Fin placements.length), ?_, ?_⟩
      · change (placements.get ⟨i, hi⟩).position = p
        rw [List.get_eq_getElem, hget, hpos]
      · change (placements.get ⟨i, hi⟩).tile = t
        rw [List.get_eq_getElem, hget, htile]
  | omega source trace finish_eq =>
    rw [← finish_eq] at hfinal
    rw [System.OmegaSequence.limitState_val] at hfinal
    obtain ⟨n, hn⟩ := (source.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp hfinal
    rcases (trace.prefixRun n).start_value_or_exists_placement (simulator code hcode hseed) hn
      with hstart | ⟨pl, hmem, hpos, htile⟩
    · change (simulator code hcode hseed).seed p = some t at hstart
      rw [hseedp] at hstart; exact absurd hstart (by simp)
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
      refine ⟨(i.1 : Nat), ?_, ?_⟩
      · change (trace.placement i.1).position = p
        rw [hi, hpos]
      · change (trace.placement i.1).tile = t
        rw [hi, htile]

/-- The raw-ancestor relation. -/
abbrev Anc (raw : RawSkeleton history) := Relation.ReflTransGen (ParentOf raw)

/-- A raw parent is strictly earlier. -/
theorem parentOf_rank_lt {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) : history.rank parent < history.rank child := by
  have hearly := (raw.parent child).atom.earlier
  unfold ParentOf at h
  rw [h] at hearly
  exact hearly

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Receiver roles from the claim onwards: the claim, RET and C′/D′. -/
def AfterClaim {context : ReceiverContext code} : ReceiverRole hcode hseed context → Prop
  | .claim => True
  | .ret _ => True
  | .cd _ => True
  | _ => False

/-- **Every registered claim, RET or C′/D′ occurrence of a receiver has a registered claim
of the same receiver among its raw ancestors.** -/
theorem claim_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (context : ReceiverContext code)
      (role : ReceiverRole hcode hseed context),
      (ancestry.registration child).source = .receiver context role → AfterClaim role →
      ∃ anc, Anc raw anc child ∧ (ancestry.registration anc).source = .receiver context .claim := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro context role hsrc hrole
  have step : ∀ r : ReceiverRole hcode hseed context,
      (ancestry.registration child).source = .receiver context r → r ≠ .claim → AfterClaim r →
      ∃ anc, Anc raw anc child ∧
        (ancestry.registration anc).source = .receiver context .claim := by
    intro r hr hne hrr
    rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
    · rw [hr] at hinit
      cases r with
      | q6 _ _ => exact hrr.elim
      | _ => simp only [AuthSource.Initial] at hinit
    · have hpc : ParentOf raw parent child := href
      have hlt := parentOf_rank_lt hpc
      rw [hr] at hedge
      generalize hps : (ancestry.registration parent).source = ps at hedge
      cases hedge with
      | receiver _ before _ edge =>
          have hb : AfterClaim before := by
            cases edge <;> first | exact trivial | exact (hne rfl).elim | exact hrr.elim
          rw [← hn] at ih
          obtain ⟨anc, hanc, hreg⟩ := ih _ hlt parent rfl context before hps hb
          exact ⟨anc, hanc.tail hpc, hreg⟩
      | outgoingReceiver => exact hrr.elim
  cases role with
  | claim => exact ⟨child, .refl, hsrc⟩
  | ret i => exact step _ hsrc (by simp) trivial
  | cd j => exact step _ hsrc (by simp) trivial
  | _ => exact hrole.elim

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

/-- **Every earlier slot of the same column is an ancestor station.** -/
theorem station_slot_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl⟩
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
        rcases hstep with ⟨hslot, hcol⟩ | ⟨hslot, -, -⟩
        · obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          exact ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf⟩
        · omega

/-- **Every earlier column has an ancestor station at its last slot.** -/
theorem station_column_ancestor (ancestry : AuthenticatedAncestry raw) :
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
        role'.frame = role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0⟩ :=
    station_slot_ancestor ancestry child role choice hsrc 0 (Nat.zero_le _)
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
        rcases hstep with ⟨hslot, -⟩ | ⟨-, hcol, hlast⟩
        · omega
        · by_cases hcb : c = before.column.val
          · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
              hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0⟩
          · rw [← hn] at ih
            obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf'⟩ :=
              ih _ (by omega) parent rfl before oldChoice hps c (by omega)
            exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
              hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
              hf'.trans (hf.trans hf0)⟩

end

#print axioms exists_occurrence
#print axioms parentOf_rank_lt
#print axioms anc_rank_le
#print axioms claim_ancestor
#print axioms stationEdge_facts
#print axioms select_station_ancestor
#print axioms station_slot_ancestor
#print axioms station_column_ancestor

end Tile.Construction.Invariant.SourceAncestry
