/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.TakeUnique
import Tile.Construction.Select.SameTakeOutput
import Tile.Construction.Intake.DeliveryPrefixStock

/-! # Same-path identity for old SELECT returns (AMB-P, M3 §7.3)

Every registered SELECT extra/keyed-return occurrence of the sender `x` of a source
selection `sel` is literally a move of the selection's SELECT continuation, hence of
the delivery prefix `pre sel bay fork`, for every bay and fork:

* `return_station_frame`: the return descends from its final station, with the same
  word, side, parity, FRAME, column and written prefix;
* `return_take_prefix`: the return's exit path passes an actual registered TAKE
  station whose written prefix and TAKE bit are a prefix of the exit output (the proof
  of `Tile.Construction.Return.Take.return_take`, exporting the prefix);
* `Tile.Construction.Select.TakeUnique.take_role_eq`: that TAKE is `sel.role`;
* `Tile.Construction.Select.SameTakeOutput.same_take_exit_output_unique`: the exit output is
  `sel.exit`'s; functional options (`outputPath_unique`, `row_eq_of_opts`) and the live key fix the
  final row and key, hence the complete extra and keyed-return move lists.
-/
set_option autoImplicit false
namespace Tile.Construction.Select.ReturnSamePath
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.ParentPresent
open Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

section History
variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- A registered SELECT return descends from a registered final station with the same
word, side, parity, frame, exit column and written prefix. -/
theorem return_station_frame (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole) (choice : EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      ∃ (fin : history.NonseedOccurrence) (r : SelectStationRole) (c : Option EntryRef),
        (ancestry.registration fin).source = .selectStation r c ∧
        r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧ r.frame = role.frame ∧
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
        obtain ⟨hw, hs, ho, hf, hcol, -, -, hwp, -⟩ := edge
        exact ⟨parent, before, _, hps, hw, hs, ho, hf, hcol, hwp⟩
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hcol, -, -, -, hwp, -⟩ := edge
        obtain ⟨fin, r, c, hreg, hw', hs', ho', hf', hcol', hwp'⟩ :=
          ih _ hlt parent rfl before choice hps
        exact ⟨fin, r, c, hreg, hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf,
          hcol'.trans hcol, hwp'.trans hwp⟩

/-- **The exit of an actual even SELECT return extends an actual registered TAKE.** -/
theorem return_take_prefix (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole) (choice : EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole) (c : Option EntryRef),
      (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧ sr.odd = false ∧
        sr.word = role.word ∧
        sr.trace.writtenPrefix ++ [sr.trace.row.bp] <+: role.exit.output := by
  set D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd with hDdef
  have hD : D = Tile.Construction.Family.Select.evenData role.side :=
      Tile.Construction.Return.Take.cbpData_even hodd
  have hW : D.WF := by rw [hD]; exact Tile.Construction.Select.ExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.exit.column.val
  set ex := role.exit.trace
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
  obtain ⟨fin, rf, cf, hfin, hwf, hsf, hof, hcolf, hwpf⟩ :=
    Tile.Construction.Return.Take.return_station ancestry child role choice hsrc
  obtain ⟨anc, r', c', -, hreg', hcol', hlast', hw', hs', ho', -, hpre⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace ancestry fin rf cf hfin c
        (by rw [hcolf]; exact hclen)
  have hw : r'.word = role.word := hw'.trans hwf
  have hsd : r'.side = role.side := hs'.trans hsf
  have hod : r'.odd = role.odd := ho'.trans hof
  have hwplen : r'.trace.writtenPrefix.length = c := by
    rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol']
  have hexwp : ex.writtenPrefix = o₁ ++ r1.bp :: out2 := hout
  rw [hwpf, hexwp] at hpre
  obtain ⟨tl, htl⟩ := hpre
  rw [List.append_assoc, List.singleton_append] at htl
  have hinj := List.append_inj htl (by rw [hwplen]; omega)
  have hwpo : r'.trace.writtenPrefix = o₁ := hinj.1
  have hbp : r'.trace.row.bp = r1.bp := (List.cons.inj hinj.2).1
  have hp' : OutputPath D 3 (v.take c) r'.trace.writtenPrefix r'.trace.state := by
    have h0 := r'.trace.path
    have hI : r'.word.bits.take r'.column.val = v.take c := by rw [hcol', hw]
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hI, hDD] at h0
    exact h0
  have hu1 : u1 = r'.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW h₁.output hp' hwpo.symm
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
  have h8len : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd).slots
      r'.trace.row.b
      r'.trace.row.bp).length :=
    (List.getElem?_eq_some_iff.mp (Tile.Construction.Return.Take.slot_eight _ _ _ _ hodd' hb0)).1
  obtain ⟨a8, r'', c'', -, hreg8, -, hslot8, hw8, -, ho8, -, hwp8, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry anc r' c' hreg' 8 (by omega)
  have hrow'' : r''.trace.row = r'.trace.row := hrow8 hodd' hb0 le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd'
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb0
  refine ⟨a8, r'', c'', hreg8, ⟨?_, ?_⟩, ho'', hw8.trans hw, ?_⟩
  · have h := Tile.Construction.Return.Take.slot_eight r''.side r''.odd r''.trace.row.b
      r''.trace.row.bp ho'' hb''
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
  · rw [hrow'']; exact htake
  · rw [hwp8, hwpo, hrow'', hbp]
    refine ⟨out2 ++ [ex.row.bp], ?_⟩
    show o₁ ++ [r1.bp] ++ (out2 ++ [ex.row.bp]) = ex.writtenPrefix ++ [ex.row.bp]
    rw [hexwp]
    simp

end History

/-- Two exits of one word/side/parity with the same final row and key have the same
extra and keyed-return moves. -/
theorem exit_moves_eq {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (e₁ e₂ : CbpExit word side odd start) (hcol : e₁.column.val = e₂.column.val)
    (hrow : e₁.trace.row = e₂.trace.row) (hkey : e₁.key = e₂.key) :
    e₁.extraMoves = e₂.extraMoves ∧ e₁.returnMoves = e₂.returnMoves := by
  unfold CbpExit.extraMoves CbpExit.returnMoves
  rw [hcol, hrow, hkey]
  exact ⟨rfl, rfl⟩

theorem keyId_injective : Function.Injective keyId := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [keyId] at h)

/-- Two exits of an even SELECT word with the same output have the same final row and key. -/
theorem exit_row_key_eq {word : WordVersion} {side : Fin 4} {odd : Bool}
    (hodd : odd = false) (e₁ e₂ : CbpExit word side odd 3) (hout : e₁.output = e₂.output) :
    e₁.column.val = e₂.column.val ∧ e₁.trace.row = e₂.trace.row ∧ e₁.key = e₂.key := by
  have hW : (cbpData side odd).WF := by
    rw [Tile.Construction.Return.Take.cbpData_even hodd]; exact
        Tile.Construction.Select.ExitTake.evenData_wf side
  have hc1 := e₁.final
  have hc2 := e₂.final
  have hcol : e₁.column.val = e₂.column.val := by omega
  have hcolF : e₁.column = e₂.column := Fin.ext hcol
  have hl1 := Tile.Construction.Select.Tail.prefix_length e₁
  have hl2 := Tile.Construction.Select.Tail.prefix_length e₂
  have hsplit := List.append_inj hout (by rw [hl1, hl2])
  have hwp : e₁.trace.writtenPrefix = e₂.trace.writtenPrefix := hsplit.1
  have hbp : e₁.trace.row.bp = e₂.trace.row.bp := List.singleton_inj.mp hsplit.2
  have hp2 : OutputPath (cbpData side odd) 3 (word.bits.take e₁.column.val)
      e₂.trace.writtenPrefix e₂.trace.state := by
    have h := e₂.trace.path
    rw [← hcol] at h
    exact h
  have hst : e₁.trace.state = e₂.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW e₁.trace.path hp2 hwp
  have hb : e₁.trace.row.b = e₂.trace.row.b := by
    rw [e₁.trace.read_eq, e₂.trace.read_eq]
    simp only [hcolF]
  have hrow : e₂.trace.row = e₁.trace.row :=
    Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop e₁.trace.row e₂.trace.row
      e₁.trace.row_mem e₂.trace.row_mem
      (by rw [e₁.trace.source_eq, e₂.trace.source_eq, hst]) hb.symm hbp.symm
  refine ⟨hcol, hrow.symm, keyId_injective ?_⟩
  have k1 := e₁.live
  have k2 := e₂.live
  rw [hrow] at k2
  exact k2.symm.trans k1 |>.symm

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **Same-path identity for SELECT returns.** Every registered SELECT return of the
selection's sender is a move of the selection's SELECT continuation. -/
theorem return_mem_selectContinuation (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {rr : SelectReturnRole} {ch : EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectReturn rr ch)
    (hsender : rr.word.sender = x) :
    (rr.position, rr.tile) ∈ Tile.Construction.Intake.DeliveryMoves.selectContinuation sel := by
  -- the same receiver context, hence the same word, side, parity and frame
  obtain ⟨fin, rf, cf, hfin, hwf, hsf, hof, hff, -, -⟩ :=
    return_station_frame cert.ancestry o rr ch hreg
  obtain ⟨cdA, ctxA, idxA, -, hcdA, hwordA, hsideA, hoddA, hframeA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry fin rf cf hfin
  obtain ⟨claimA, -, hclaimA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry cdA ctxA (.cd idxA) hcdA
        trivial
  obtain ⟨cdP, ctxP, idxP, -, hcdP, hwordP, hsideP, -, hframeP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry sel.take
        sel.role sel.choice
      sel.take_reg
  obtain ⟨claimP, -, hclaimP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry cdP ctxP (.cd idxP) hcdP
        trivial
  have hsenderP : sel.role.word.sender = x := by
    rw [sel.word_eq]; exact sel.receiver_eq
  have hrA : ctxA.receiver = x := by
    calc ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = rf.word.sender := (congrArg WordVersion.sender hwordA).symm
      _ = rr.word.sender := by rw [hwf]
      _ = x := hsender
  have hrP : ctxP.receiver = x := by
    calc ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender := (congrArg WordVersion.sender hwordP).symm
      _ = x := hsenderP
  have hctx : ctxA = ctxP :=
    Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any cert.ancestry hclaimA
        hclaimP
      (hrA.trans hrP.symm)
  subst hctx
  have hword : rr.word = sel.role.word := hwf.symm.trans (hwordA.trans hwordP.symm)
  have hside : rr.side = sel.role.side := hsf.symm.trans (hsideA.trans hsideP.symm)
  have hodd : rr.odd = false := hof.symm.trans hoddA
  have hframe : rr.frame = sel.role.frame := hff.symm.trans (hframeA.trans hframeP.symm)
  -- the encoded row
  have hEncP : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp, sel.dig, Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
      Tile.Construction.Transport.SenderPrime.framed_seed sel.dig,
          Tile.Construction.Transport.SenderPrime.seedCB_widths code.tiles.length,
      sel.input⟩
  have hEncA : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      rr.word.bits sel.p sel.s := by rw [hword]; exact hEncP
  -- the TAKE passed by the return is the selection's TAKE
  obtain ⟨a, sr, c, hsr, htk, hsro, hsrw, hpreA⟩ :=
    return_take_prefix cert.ancestry o rr ch hreg hodd _ sel.p sel.s hEncA
  obtain ⟨hsrrole, -⟩ := Tile.Construction.Select.TakeUnique.take_role_eq cert sel hsr htk hsro
    (by rw [hsrw]; exact hsender)
  subst hsrrole
  -- transport the return to the selection's word, side and parity
  obtain ⟨w, sd, od, fr, fe, ex, extra, idx⟩ := rr
  simp only at hword hside hodd hframe hsrw hpreA ⊢
  subst hword
  subst hside
  have hodd' : od = sel.role.odd := hodd.trans sel.even.symm
  subst hodd'
  subst hframe
  have hout : ex.output = sel.exit.output :=
    Tile.Construction.Select.SameTakeOutput.same_take_exit_output_unique code hcode sel.role
        sel.even sel.is_take
      _ sel.p sel.s hEncP ex sel.exit hpreA sel.exit_prefix
  obtain ⟨hcol, hrow, hkey⟩ := exit_row_key_eq sel.even ex sel.exit hout
  obtain ⟨hextra, hreturn⟩ := exit_moves_eq ex sel.exit hcol hrow hkey
  -- the move is a placed extra or keyed-return move of `sel.exit`
  have hmem : (SelectReturnRole.mk sel.role.word sel.role.side sel.role.odd sel.role.frame fe ex
        extra idx).localMove ∈ (if extra then sel.exit.extraMoves else sel.exit.returnMoves) := by
    unfold SelectReturnRole.localMove SelectReturnRole.moves
    rw [← hextra, ← hreturn]
    exact List.get_mem _ _
  unfold Tile.Construction.Intake.DeliveryMoves.selectContinuation
  simp only [List.mem_append]
  have hplace : (SelectReturnRole.mk sel.role.word sel.role.side sel.role.odd sel.role.frame fe ex
        extra idx).position = sel.role.frame.place
        (SelectReturnRole.mk sel.role.word sel.role.side sel.role.odd sel.role.frame fe ex
          extra idx).localMove.1 := rfl
  rw [hplace]
  cases extra with
  | true =>
      left; right
      exact List.mem_map.mpr ⟨_, by simpa using hmem, rfl⟩
  | false =>
      right
      exact List.mem_map.mpr ⟨_, by simpa using hmem, rfl⟩

/-- The same membership in the whole delivery prefix. -/
theorem return_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {rr : SelectReturnRole} {ch : EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectReturn rr ch)
    (hsender : rr.word.sender = x) :
    (rr.position, rr.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre
      Tile.Construction.Intake.DeliveryMoves.delivery
  exact List.mem_append_left _ (List.mem_append_left _
    (return_mem_selectContinuation cert sel hreg hsender))

end
end Tile.Construction.Select.ReturnSamePath

#print axioms Tile.Construction.Select.ReturnSamePath.return_station_frame
#print axioms Tile.Construction.Select.ReturnSamePath.return_take_prefix
#print axioms Tile.Construction.Select.ReturnSamePath.exit_row_key_eq
#print axioms Tile.Construction.Select.ReturnSamePath.return_mem_selectContinuation
#print axioms Tile.Construction.Select.ReturnSamePath.return_mem_pre
