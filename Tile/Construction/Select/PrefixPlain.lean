/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Return.Take
import Tile.Construction.Take.Sites
import Tile.Construction.Invariant.CleanRoot

set_option autoImplicit false
namespace Tile.Construction.Select.PrefixPlain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)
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

variable {code : CanonicalTargetCode 2}
  {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- All *completed earlier* columns of a registered, anchored native-even
SELECT station have the plain annotation.  The current row is untouched. -/
theorem station_prefix_events_false_of_noTake
    (noTake : Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed)
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (ctx : ReceiverContext code)
    (hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ctx.receiver = none)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (role : SelectStationRole)
    (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source =
      .selectStation role choice)
    (anch : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed ctx role) :
    ∃ events,
      EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd)
        namedTakeB 3 (role.word.bits.take role.column.val)
        role.trace.writtenPrefix events role.trace.state ∧
      ∀ e ∈ events, e = false := by
  classical
  obtain ⟨hword, -, hodd, -⟩ := anch
  set D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd
  have hD : D = Tile.Construction.Family.Select.evenData role.side :=
    Tile.Construction.Return.Take.cbpData_even hodd
  have hW : D.WF := by
    rw [hD]
    exact Tile.Construction.Select.ExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.column.val
  obtain ⟨events, hev⟩ :=
    Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath namedTakeB role.trace.path

  -- A true event at *any earlier* column produces a registered SA TAKE.
  have bad_event : ∀ c : Nat, events[c]? = some true → False := by
    intro c hc
    have hclen : c < L := by
      have h1 := (List.getElem?_eq_some_iff.mp hc).1
      have h2 := hev.lengths.2
      rw [List.length_take, Nat.min_eq_left
        (Nat.le_of_lt role.column.isLt)] at h2
      omega
    have hcv : c < v.length := lt_trans hclen role.column.isLt
    have hsplit :
        v.take L = v.take c ++ (v.drop c).take (L - c) := by
      calc
        v.take L = v.take (c + (L-c)) := by
          rw [Nat.add_sub_cancel' (Nat.le_of_lt hclen)]
        _ = v.take c ++ (v.drop c).take (L-c) :=
          List.take_add
    obtain ⟨m, hm⟩ : ∃ m, L-c = m+1 :=
      ⟨L-c-1, by omega⟩
    have hrest :
        (v.drop c).take (L-c) =
          v[c] :: (v.drop (c+1)).take m := by
      rw [List.drop_eq_getElem_cons hcv, hm, List.take_succ_cons]
    have hev' := hev
    rw [hsplit, hrest] at hev'
    obtain ⟨u1, o₁, o₂, e₁, e₂, hout, hevs, h₁, h₂⟩ :=
      Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hev'
    have hl₁ := h₁.lengths
    rw [List.length_take, Nat.min_eq_left
      (Nat.le_of_lt hcv)] at hl₁
    cases h₂ with
    | cons _ _ _ out2 ev2 _ r1 hr1 hs1 hb1 hk1 _ =>
      have hnamed :
          namedTakeB u1 v[c] r1.bp r1.t = true := by
        rw [hevs, List.getElem?_append_right (by omega),
          show c - e₁.length = 0 by omega] at hc
        exact Option.some.inj hc

      -- Unlike return_take, the supplied station IS the descendant:
      -- no return_station and no completed exit are used.
      obtain ⟨anc, r', ch', hanc', hreg', hcol', hlast',
          hw', hs', ho', hf', hpre⟩ :=
        Tile.Construction.Select.Trace.column_ancestor_trace ancestry
          child role choice hsrc c hclen
      have hw : r'.word = role.word := hw'
      have hsd : r'.side = role.side := hs'
      have hod : r'.odd = role.odd := ho'
      have hwplen : r'.trace.writtenPrefix.length = c := by
        rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol']
      have hdesc : role.trace.writtenPrefix =
          o₁ ++ r1.bp :: out2 := hout
      rw [hdesc] at hpre
      obtain ⟨tl, htl⟩ := hpre
      rw [List.append_assoc, List.singleton_append] at htl
      have hinj := List.append_inj htl (by
        rw [hwplen]
        omega)
      have hwpo : r'.trace.writtenPrefix = o₁ := hinj.1
      have hbp : r'.trace.row.bp = r1.bp :=
        (List.cons.inj hinj.2).1

      -- Both actual prefixes start at 3, read the same input,
      -- write exactly o₁, and hence end in one identical state.
      have hp' : OutputPath D 3 (v.take c)
          r'.trace.writtenPrefix r'.trace.state := by
        have h0 := r'.trace.path
        have hI :
            r'.word.bits.take r'.column.val = v.take c := by
          rw [hcol', hw]
        have hDD :
            Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
          rw [hsd, hod]
        rw [hI, hDD] at h0
        exact h0
      have hu1 : u1 = r'.trace.state :=
        Tile.Construction.Return.Take.outputPath_unique
          hW h₁.output hp' hwpo.symm
      have hr'mem : r'.trace.row ∈ D.rows := by
        have h0 := r'.trace.row_mem
        have hDD :
            Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
          rw [hsd, hod]
        rw [hDD] at h0
        exact h0
      have hbit : v[c]? = some r'.trace.row.b :=
        Tile.Construction.Select.Trace.read_at (r := r')
          (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits hw) hcol'
      have hbit' : r1.b = r'.trace.row.b := by
        rw [hb1]
        rw [List.getElem?_eq_getElem hcv] at hbit
        exact Option.some.inj hbit
      have hrow : r1 = r'.trace.row :=
        Tile.Construction.Select.Select.Data.row_eq_of_opts _
          hW.optsFun_prop r'.trace.row r1 hr'mem hr1
          (by rw [hs1, hu1, r'.trace.source_eq])
          hbit' hbp.symm
      have htake : namedTakeB r'.trace.row.s
          r'.trace.row.b r'.trace.row.bp r'.trace.row.t = true := by
        have hh : namedTakeB r1.s r1.b r1.bp r1.t = true := by
          rw [hs1, hb1]
          exact hnamed
        rw [← hrow]
        exact hh
      obtain ⟨-, -, -, -, hb0, -, -⟩ :=
        Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _ htake
      have hodd' : r'.odd = false := hod.trans hodd
      have h8len :
          8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData
              r'.side r'.odd).slots
              r'.trace.row.b r'.trace.row.bp).length :=
        (List.getElem?_eq_some_iff.mp
          (Tile.Construction.Return.Take.slot_eight _ _ _ _ hodd' hb0)).1
      obtain ⟨a8, r'', c'', hanc8, hreg8, hcol8, hslot8,
          hw8, hs8, ho8, hf8, hwp8, hrow8⟩ :=
        Tile.Construction.Select.Trace.slot_ancestor_trace ancestry
          anc r' ch' hreg' 8 (by omega)
      have hrow'' : r''.trace.row = r'.trace.row :=
        hrow8 hodd' hb0 le_rfl
      have ho'' : r''.odd = false := ho8.trans hodd'
      have hb'' : r''.trace.row.b = false := by
        rw [hrow'']
        exact hb0
      have hmode :
          (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r''.side r''.odd).slots
            r''.trace.row.b r''.trace.row.bp).get
            r''.slot).2.2 = Tile.Construction.Select.Select.Mode.choice := by
        have h := Tile.Construction.Return.Take.slot_eight r''.side
          r''.odd r''.trace.row.b r''.trace.row.bp ho'' hb''
        rw [← hslot8] at h
        rw [List.get_eq_getElem,
          (List.getElem_eq_iff r''.slot.isLt).mpr h]
      have htake8 : r''.IsTake := by
        exact ⟨hmode, by rw [hrow'']; exact htake⟩
      have hdec :=
        noTake st placements run raw ancestry materials
          a8 r'' c'' hreg8 htake8
      have hsend : r''.word.sender = ctx.receiver := by
        rw [hw8, hw, hword]
        rfl
      rw [hsend] at hdec
      exact hdec hund

  refine ⟨events, ?_, ?_⟩
  · change EffectPath D namedTakeB 3 (v.take L)
      role.trace.writtenPrefix events role.trace.state
    exact hev
  · intro e he
    cases e with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hval⟩ := List.getElem_of_mem he
      have ht : events[i]? = some true := by
        rw [List.getElem?_eq_getElem hi]
        exact congrArg some hval
      exact (bad_event i ht).elim

/-- All earlier completed columns of an actual undecoded SELECT station have false events,
with the existing encoded-input producer discharging the TAKE-decodedness contract. -/
theorem station_prefix_events_false
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (ctx : ReceiverContext code)
    (hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ctx.receiver = none)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (role : SelectStationRole)
    (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source =
      .selectStation role choice)
    (anch : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed ctx role) :
    ∃ events,
      EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd)
        namedTakeB 3 (role.word.bits.take role.column.val)
        role.trace.writtenPrefix events role.trace.state ∧
      ∀ e ∈ events, e = false := by
  exact station_prefix_events_false_of_noTake
    (Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded code hcode
      (Tile.Construction.Transport.SenderPrime.cdInputEncoded
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)))
    ancestry materials ctx hund child role choice hsrc anch

/-- A currently named-TAKE row can occur in an undecoded receiver only before
its choice station. Its future choice is not treated as an actual birth. -/
theorem station_named_preSA
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (ctx : ReceiverContext code)
    (hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ctx.receiver = none)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (role : SelectStationRole)
    (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source =
      .selectStation role choice)
    (anch : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed ctx role)
    (hnamed : namedTakeB role.trace.row.s role.trace.row.b
      role.trace.row.bp role.trace.row.t = true) : role.slot.val < 8 := by
  classical
  have hodd : role.odd = false := anch.2.2.1
  obtain ⟨-, -, -, -, hb0, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      hnamed
  by_contra hlt
  have h8 : 8 ≤ role.slot.val := Nat.le_of_not_gt hlt
  obtain ⟨a8,r8,ch8,hanc,hreg8,hcol8,hslot8,hw8,hs8,ho8,hf8,hpre8,hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry child role choice hsrc 8 h8
  have hrow : r8.trace.row = role.trace.row := hrow8 hodd hb0 le_rfl
  have hodd8 : r8.odd = false := ho8.trans hodd
  have hb8 : r8.trace.row.b = false := by rw [hrow]; exact hb0
  have hmode : (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r8.side r8.odd).slots
      r8.trace.row.b r8.trace.row.bp).get r8.slot).2.2 =
          Tile.Construction.Select.Select.Mode.choice := by
    have h := Tile.Construction.Return.Take.slot_eight r8.side r8.odd r8.trace.row.b r8.trace.row.bp
        hodd8 hb8
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r8.slot.isLt).mpr h]
  have htake : r8.IsTake := ⟨hmode, by rw [hrow]; exact hnamed⟩
  have hdec := Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded code hcode
    (Tile.Construction.Transport.SenderPrime.cdInputEncoded
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
    st placements run raw ancestry materials a8 r8 ch8 hreg8 htake
  have hsend : r8.word.sender = ctx.receiver := by rw [hw8,anch.1]; rfl
  rw [hsend] at hdec
  exact hdec hund

#print axioms station_named_preSA
#print axioms station_prefix_events_false

end
end Tile.Construction.Select.PrefixPlain
