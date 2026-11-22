/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.PostDecode
import Tile.Construction.Select.ExitTake

/-! # An actual SELECT return has an actual semantic TAKE station of its sender

`docs/r5-m4-proof.md` §1 NoPostSelectBeforeDecode: "reverse actual ancestry to a
completed canonical SELECT row; its earlier semantic TAKE". This proves
`Tile.Construction.Progress.PostDecode.ReturnHasTake` from lane (A)'s `CdInputEncoded`.

* `return_station`: a registered SELECT return descends, through return edges and
  the final-station fork, from a registered station of the same word, side,
  parity and exit column, with the exit's written prefix;
* `outputPath_unique`: options are told apart by the written bit, so an actual
  option path is determined by its input and output;
* the exit's own option path, followed by its exit row with a live key, has a named
  TAKE edge at some column `c` (`Tile.Construction.Select.ExitTake.exit_took`);
* the actual last-slot station of column `c` (`column_ancestor_trace`) has the
  same prefix output, hence the same row; its slot-8 ancestor
  (`slot_ancestor_trace`) is the TAKE station.

The TAKE comes from the trace, not from the return's choice reference (which may
name a PASS slot of the last column). -/
set_option autoImplicit false
namespace Tile.Construction.Return.Take
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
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

/-! ## 1. Option paths are determined by input and output -/

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

/-! ## 2. The final station of a return -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **A registered SELECT return descends from a registered station** of the same
word, side, parity and exit column, carrying the exit's written prefix. -/
theorem return_station (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      ∃ (fin : history.NonseedOccurrence) (r : SelectStationRole)
        (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        (ancestry.registration fin).source = .selectStation r c ∧
        r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧
        r.column.val = role.exit.column.val ∧
        r.trace.writtenPrefix = role.exit.trace.writtenPrefix := by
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
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, -, hcol, -, -, hwp, -⟩ := edge
        exact ⟨parent, before, _, hps, hw, hs, ho, hcol, hwp⟩
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, -, hcol, -, -, -, hwp, -⟩ := edge
        obtain ⟨fin, r, c, hreg, hw', hs', ho', hcol', hwp'⟩ :=
          ih _ hlt parent rfl before choice hps
        exact ⟨fin, r, c, hreg, hw'.trans hw, hs'.trans hs, ho'.trans ho, hcol'.trans hcol,
          hwp'.trans hwp⟩

/-! ## 3. The TAKE station -/

theorem cbpData_even {side : Fin 4} {odd : Bool} (h : odd = false) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd =
        Tile.Construction.Family.Select.evenData side := by
  rw [h]; rfl

/-- The choice slot 8 of an even read-zero row. -/
theorem slot_eight (side : Fin 4) (odd b bp : Bool) (ho : odd = false) (hb : b = false) :
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)[8]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind side false bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
  subst ho; subst hb
  exact Tile.Construction.Native.SelectClassifier.even_commit_getElem side bp

/-- **A registered SELECT return with an encoded even word has an actual semantic
TAKE station of its sender.** -/
theorem return_take (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole)
      (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧
        sr.word.sender = role.word.sender := by
  set D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd with hDdef
  have hD : D = Tile.Construction.Family.Select.evenData role.side := cbpData_even hodd
  have hW : D.WF := by rw [hD]; exact Tile.Construction.Select.ExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.exit.column.val
  set ex := role.exit.trace
  -- the exit's own option path and its named TAKE column
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath namedTakeB
      ex.path
  have hL : L + 1 = v.length := role.exit.final
  have hbL : v[L]? = some ex.row.b := by
    rw [ex.read_eq]; exact List.getElem?_eq_getElem role.exit.column.isLt
  obtain ⟨c, hc⟩ : ∃ c : Nat, events[c]? = some true := by
    have hev' := hev
    rw [← hDdef, hD] at hev'
    have hr := ex.row_mem
    change ex.row ∈ D.rows at hr
    rw [hD] at hr
    have hlive := role.exit.live
    change D.keyOf ex.row.t = _ at hlive
    rw [hD] at hlive
    refine Tile.Construction.Select.ExitTake.exit_took code hcode role.side W v p s hEnc L hL _
        events
      ex.state hev' ex.row hr ex.source_eq hbL ?_
    rw [hlive]
    cases role.exit.key <;> decide
  have hclen : c < L := by
    have h1 := (List.getElem?_eq_some_iff.mp hc).1
    have h2 := hev.lengths.2
    rw [List.length_take, Nat.min_eq_left (by omega)] at h2
    omega
  -- split the exit path at column c
  have hsplit : v.take L = v.take c ++ (v.drop c).take (L - c) := by
    calc v.take L = v.take (c + (L - c)) := by rw [Nat.add_sub_cancel' (Nat.le_of_lt hclen)]
      _ = v.take c ++ (v.drop c).take (L - c) := List.take_add
  have hcv : c < v.length := by omega
  obtain ⟨m, hm⟩ : ∃ m, L - c = m + 1 := ⟨L - c - 1, by omega⟩
  have hrest : (v.drop c).take (L - c) = v[c] :: (v.drop (c+1)).take m := by
    rw [List.drop_eq_getElem_cons hcv, hm, List.take_succ_cons]
  rw [hsplit, hrest] at hev
  obtain ⟨u1, o₁, o₂, e₁, e₂, hout, hevs, h₁, h₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hev
  have hl₁ := h₁.lengths
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hcv)] at hl₁
  cases h₂ with
  | cons _ _ _ out2 ev2 _ r1 hr1 hs1 hb1 hk1 _ =>
  have hnamed : namedTakeB u1 v[c] r1.bp r1.t = true := by
    rw [hevs, List.getElem?_append_right (by omega), show c - e₁.length = 0 by omega] at hc
    exact Option.some.inj hc
  -- the final station and the last-slot station of column c
  obtain ⟨fin, rf, cf, hfin, hwf, hsf, hof, hcolf, hwpf⟩ :=
    return_station ancestry child role choice hsrc
  obtain ⟨anc, r', c', -, hreg', hcol', hlast', hw', hs', ho', -, hpre⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace ancestry fin rf cf hfin c
        (by rw [hcolf]; exact hclen)
  have hw : r'.word = role.word := hw'.trans hwf
  have hsd : r'.side = role.side := hs'.trans hsf
  have hod : r'.odd = role.odd := ho'.trans hof
  -- its written prefix and bit are those of the exit path at column c
  have hwplen : r'.trace.writtenPrefix.length = c := by
    rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol']
  have hexwp : ex.writtenPrefix = o₁ ++ r1.bp :: out2 := hout
  rw [hwpf, hexwp] at hpre
  obtain ⟨tl, htl⟩ := hpre
  rw [List.append_assoc, List.singleton_append] at htl
  have hinj := List.append_inj htl (by rw [hwplen]; omega)
  have hwpo : r'.trace.writtenPrefix = o₁ := hinj.1
  have hbp : r'.trace.row.bp = r1.bp := (List.cons.inj hinj.2).1
  -- the station's own path ends where the exit path is at column c
  have hp' : OutputPath D 3 (v.take c) r'.trace.writtenPrefix r'.trace.state := by
    have h0 := r'.trace.path
    have hI : r'.word.bits.take r'.column.val = v.take c := by rw [hcol', hw]
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hI, hDD] at h0
    exact h0
  have hu1 : u1 = r'.trace.state :=
    outputPath_unique hW h₁.output hp' hwpo.symm
  have hr'mem : r'.trace.row ∈ D.rows := by
    have h0 := r'.trace.row_mem
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hDD] at h0
    exact h0
  have hbit : v[c]? = some r'.trace.row.b :=
    Tile.Construction.Select.Trace.read_at (r := r') (congrArg
        Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits hw) hcol'
  have hbit' : r1.b = r'.trace.row.b := by
    rw [hb1]
    rw [List.getElem?_eq_getElem hcv] at hbit
    exact Option.some.inj hbit
  have hrow : r1 = r'.trace.row :=
    Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r'.trace.row r1 hr'mem hr1
      (by rw [hs1, hu1, r'.trace.source_eq]) hbit' hbp.symm
  have htake : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t = true := by
    have h1 : namedTakeB r1.s r1.b r1.bp r1.t = true := by rw [hs1, hb1]; exact hnamed
    rw [← hrow]; exact h1
  obtain ⟨-, -, -, -, hb0, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      htake
  have hodd' : r'.odd = false := hod.trans hodd
  -- its slot-8 ancestor is the TAKE station
  have h8len : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd).slots
      r'.trace.row.b
      r'.trace.row.bp).length :=
    (List.getElem?_eq_some_iff.mp (slot_eight _ _ _ _ hodd' hb0)).1
  obtain ⟨a8, r'', c'', -, hreg8, -, hslot8, hw8, -, ho8, -, -, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry anc r' c' hreg' 8 (by omega)
  have hrow'' : r''.trace.row = r'.trace.row := hrow8 hodd' hb0 le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd'
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb0
  refine ⟨a8, r'', c'', hreg8, ⟨?_, ?_⟩, by rw [hw8, hw]⟩
  · have h := slot_eight r''.side r''.odd r''.trace.row.b r''.trace.row.bp ho'' hb''
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
  · rw [hrow'']; exact htake

/-! ## 4. `ReturnHasTake` -/

/-- **`ReturnHasTake`** from lane (A)'s input encoding. -/
theorem returnHasTake_of_encoded (enc : Tile.Construction.Take.Decode.CdInputEncoded code hcode
    hseed) :
    Tile.Construction.Progress.PostDecode.ReturnHasTake code hcode hseed := by
  intro st placements run raw ancestry materials o role choice hreg
  obtain ⟨fin, rf, cf, hfin, hwf, -, hof, -, -⟩ := return_station ancestry o role choice hreg
  obtain ⟨src, context, index, -, hsrc, -, -, hodd, -⟩ :=
    Tile.Construction.Select.Input.select_station_word ancestry hfin
  obtain ⟨src', context', index', -, hsrc', htrans⟩ :=
    Tile.Construction.Select.Input.select_station_encodes ancestry hfin
  obtain ⟨p, s, hEnc⟩ := enc st placements run raw ancestry materials src' context' index' hsrc'
  have hEnc' := htrans _ p s hEnc
  rw [hwf] at hEnc'
  exact return_take ancestry o role choice hreg (hof.symm.trans hodd) _ p s hEnc'

/-- **NoPostSelectBeforeDecode** from lane (A)'s input encoding alone. -/
theorem noPostSelectBeforeDecode_of_encoded
    (enc : Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed) :
    Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode code hcode hseed :=
  Tile.Construction.Progress.PostDecode.noPostSelectBeforeDecode_of
    (Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded code hcode enc)
    (returnHasTake_of_encoded enc)

#print axioms outputPath_unique
#print axioms return_station
#print axioms cbpData_even
#print axioms slot_eight
#print axioms return_take
#print axioms returnHasTake_of_encoded
#print axioms noPostSelectBeforeDecode_of_encoded

end
end Tile.Construction.Return.Take
