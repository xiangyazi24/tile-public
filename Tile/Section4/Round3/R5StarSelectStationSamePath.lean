/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectPostTakeOutput
import Tile.Section4.Round3.R5StarSelectReturnSamePath

/-! # Same-path identity for old SELECT stations after the TAKE (AMB-P item A, M3 §7.3)

Every registered SELECT station of the sender `x` of a source selection `sel` that lies after
the actual TAKE is literally a move of the selection's SELECT continuation, hence of the
delivery prefix `pre sel bay fork`:

* `station_script`: the same receiver context, hence the TAKE's word, side, even parity and
  frame (`claim_context_unique_any`);
* `take_column_row`: a station of the TAKE column at slot `≥ 8` has the TAKE's row and written
  prefix: its slot-8 ancestor (`slot_ancestor_trace`) sits at the TAKE's position (read-zero
  choice slot `(0,-1,0)`), hence IS `sel.take` (`occurrence_eq_of_position`);
* `later_row_eq`: a station of a later column has the row of the continuation's column trace
  `colTrace sel.exit c`: its TAKE-column ancestor (`column_ancestor_trace`) gives the TAKE
  prefix, and `R5StarSelectPostTakeOutput.post_take_unique` fixes first the written prefix
  and control, then (one keyed step further) the written bit;
* `post_take_mem_pre`: the move is in `takeRest sel` (TAKE column, slot `> 8`) or in
  `laterStations sel` (later column).
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSelectStationSamePath
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarParentPresent R5StarSourceAncestry
open R5StarOutgoingSource (WordVersion EntryRef cbpData CbpColumn)
open SelectPrefixEffect (EffectPath OutputPath namedTakeB effectPath_of_outputPath)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-! ## 1. Placed station lists -/

theorem mem_drop_of_getElem {α : Type} (l : List α) (i j : ℕ) (hj : j < l.length)
    (hij : i ≤ j) : l[j] ∈ l.drop i := by
  have h := List.getElem_mem (show j - i < (l.drop i).length by simp only [List.length_drop]; omega)
  rw [List.getElem_drop] at h
  convert h using 2
  omega

/-- A station's move is the entry at its slot of its own placed raw station. -/
theorem mem_placed_station (r : SelectStationRole) (i : ℕ) (hi : i ≤ r.slot.val) :
    (r.position, r.tile) ∈ R5StarDeliveryMoves.placed r.frame
      ((R5StarDeliveryMoves.stationRaw r.side r.odd r.word.bits.length r.column.val
        r.trace.row).drop i) := by
  have hlen : r.slot.val < (R5StarDeliveryMoves.placed r.frame
      (R5StarDeliveryMoves.stationRaw r.side r.odd r.word.bits.length r.column.val
        r.trace.row)).length := by
    simp only [R5StarDeliveryMoves.placed, R5StarDeliveryMoves.stationRaw, List.length_map]
    exact r.slot.isLt
  have h := mem_drop_of_getElem _ i r.slot.val hlen hi
  have e : R5StarDeliveryMoves.placed r.frame
      ((R5StarDeliveryMoves.stationRaw r.side r.odd r.word.bits.length r.column.val
        r.trace.row).drop i) = (R5StarDeliveryMoves.placed r.frame
      (R5StarDeliveryMoves.stationRaw r.side r.odd r.word.bits.length r.column.val
        r.trace.row)).drop i := by
    unfold R5StarDeliveryMoves.placed; simp [List.map_drop]
  rw [e]
  convert h using 1
  simp only [R5StarDeliveryMoves.placed, R5StarDeliveryMoves.stationRaw, List.getElem_map]
  rfl

/-! ## 2. The same receiver context -/

theorem station_script (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) :
    r.word = sel.role.word ∧ r.side = sel.role.side ∧ r.odd = false ∧
      r.frame = sel.role.frame := by
  obtain ⟨cdA, ctxA, idxA, -, hcdA, hwordA, hsideA, hoddA, hframeA⟩ :=
    select_station_ancestor cert.ancestry o r c hreg
  obtain ⟨claimA, -, hclaimA⟩ :=
    claim_ancestor cert.ancestry cdA ctxA (.cd idxA) hcdA trivial
  obtain ⟨cdP, ctxP, idxP, -, hcdP, hwordP, hsideP, -, hframeP⟩ :=
    select_station_ancestor cert.ancestry sel.take sel.role sel.choice sel.take_reg
  obtain ⟨claimP, -, hclaimP⟩ :=
    claim_ancestor cert.ancestry cdP ctxP (.cd idxP) hcdP trivial
  have hsenderP : sel.role.word.sender = x := by
    rw [sel.word_eq]; exact sel.receiver_eq
  have hrA : ctxA.receiver = x := by
    calc ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = r.word.sender := (congrArg WordVersion.sender hwordA).symm
      _ = x := hsender
  have hrP : ctxP.receiver = x := by
    calc ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender := (congrArg WordVersion.sender hwordP).symm
      _ = x := hsenderP
  have hctx : ctxA = ctxP :=
    R5StarProspectiveWordCoupling.claim_context_unique_any cert.ancestry hclaimA hclaimP
      (hrA.trans hrP.symm)
  subst hctx
  exact ⟨hwordA.trans hwordP.symm, hsideA.trans hsideP.symm, hoddA,
    hframeA.trans hframeP.symm⟩

/-! ## 3. The TAKE column -/

/-- The local position of an even read-zero station at slot 8. -/
theorem slot8_localPosition (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : r.slot.val = 8) :
    r.station.localPosition = PassDriverSelect.pos 0 (-1) 0 := by
  have hget := R5StarReturnTake.slot_eight r.side r.odd r.trace.row.b r.trace.row.bp hodd hb
  have h : ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]? =
      some ((PassDriverSelect.pos 0 (-1) 0,
        R5NativeSelectClassifier.commitKind r.side false r.trace.row.bp,
        PassDriverSelect.Mode.choice) : PassDriverSelect.Slot) := by
    rw [h8]; exact hget
  rw [List.getElem?_eq_getElem r.slot.isLt] at h
  have h' := congrArg Prod.fst (Option.some.inj h)
  exact h'

theorem take_read_zero {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) : sel.role.trace.row.b = false := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := R5TakePrimeRecognition.namedTake_names _ _ _ _ sel.is_take.2
  exact hb

/-- **A station of the TAKE column at slot `≥ 8` has the TAKE's row and written prefix.** -/
theorem take_column_row (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hcol : r.column.val = sel.role.column.val) (h8 : 8 ≤ r.slot.val) :
    r.trace.row = sel.role.trace.row ∧
      r.trace.writtenPrefix = sel.role.trace.writtenPrefix := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hb : r.trace.row.b = false :=
    (R5StarSelectTrace.read_eq_of hw hcol).trans (take_read_zero sel)
  obtain ⟨a8, r'', c'', -, hreg8, hcol8, hslot8, hw8, hs8, ho8, hf8, hwp8, hrow8⟩ :=
    R5StarSelectTrace.slot_ancestor_trace cert.ancestry o r c hreg 8 h8
  have hrow'' : r''.trace.row = r.trace.row := hrow8 hodd hb le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb
  have hloc : r''.station.localPosition = sel.role.station.localPosition := by
    rw [slot8_localPosition r'' ho'' hb'' hslot8,
      R5StarSelectTakeUnique.take_localPosition sel.role sel.even sel.is_take]
  have hlen : r''.word.bits.length = sel.role.word.bits.length := by rw [hw8, hw]
  have hpos : r''.position = sel.role.position := by
    unfold SelectStationRole.position SelectStationRole.localPosition
    rw [hf8.trans hf, hloc, hs8.trans hs, ho'', sel.even, hcol8.trans hcol, hlen]
  have nA := (cert.ancestry.registration a8).node_eq
  have nP := (cert.ancestry.registration sel.take).node_eq
  rw [hreg8] at nA
  rw [sel.take_reg] at nP
  have pA := congrArg Prod.fst nA
  have pP := congrArg Prod.fst nP
  change r''.position = _ at pA
  change sel.role.position = _ at pP
  have ho := R5StarContextUnique.occurrence_eq_of_position cert.history
    (pA.symm.trans (hpos.trans pP))
  subst ho
  rw [sel.take_reg] at hreg8
  cases hreg8
  exact ⟨hrow''.symm, hwp8.symm⟩

/-- **Same-path identity at the TAKE column.** -/
theorem take_column_mem_takeRest (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hcol : r.column.val = sel.role.column.val) (hslot : sel.role.slot.val < r.slot.val) :
    (r.position, r.tile) ∈ R5StarDeliveryMoves.takeRest sel := by
  have h8sel := R5StarTakeDecode.take_slot sel.role sel.even sel.is_take
  obtain ⟨hrow, -⟩ := take_column_row cert sel hreg hsender hcol (by omega)
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hod : r.odd = sel.role.odd := hodd.trans sel.even.symm
  have hlen : r.word.bits.length = sel.role.word.bits.length := by rw [hw]
  have h := mem_placed_station r (sel.role.slot.val + 1) hslot
  rw [hrow, hcol, hlen, hf, hs, hod] at h
  exact h

/-! ## 4. Later columns -/

theorem take_effect {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) :
    ∃ E, EffectPath (FamilySelect.evenData sel.role.side) namedTakeB 3
      (sel.role.word.bits.take (sel.role.column.val + 1))
      (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp]) (E ++ [true])
      sel.role.trace.row.t := by
  have hD := R5StarReturnTake.cbpData_even (side := sel.role.side) sel.even
  obtain ⟨E, hE⟩ := effectPath_of_outputPath namedTakeB sel.role.trace.path
  have hstep : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB
      sel.role.trace.state [sel.role.word.bits[sel.role.column.val]'sel.role.column.isLt]
      [sel.role.trace.row.bp]
      [namedTakeB sel.role.trace.state (sel.role.word.bits[sel.role.column.val]'sel.role.column.isLt)
        sel.role.trace.row.bp sel.role.trace.row.t] sel.role.trace.row.t :=
    .cons _ _ [] [] [] _ sel.role.trace.row sel.role.trace.row_mem sel.role.trace.source_eq
      sel.role.trace.read_eq (R5StarSelectTail.take_keyed sel) (.nil _)
  have hev : namedTakeB sel.role.trace.state
      (sel.role.word.bits[sel.role.column.val]'sel.role.column.isLt)
      sel.role.trace.row.bp sel.role.trace.row.t = true := by
    rw [← sel.role.trace.source_eq, ← sel.role.trace.read_eq]
    exact sel.is_take.2
  have h := hE.append hstep
  rw [← List.take_succ_eq_append_getElem sel.role.column.isLt, hev, hD] at h
  exact ⟨E, h⟩

/-- **A station of a later column has the continuation's row.** -/
theorem later_row_eq (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    (col : Fin sel.role.word.bits.length)
    (tr : R5StarSource.SelectColumn sel.role.side sel.role.odd sel.role.word.bits col)
    (hcol : sel.role.column.val < col.val)
    (hT : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+: tr.writtenPrefix) :
    tr.row = (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row := by
  have hD := R5StarReturnTake.cbpData_even (side := sel.role.side) sel.even
  have hW := R5StarSelectTail.sel_wf sel
  have hcc : sel.role.column.val + 1 ≤ col.val := hcol
  have hcl := col.isLt
  have hEncP : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp, sel.dig, MacroSeedR5Word.seedCB code.tiles.length,
      MacroSeedR5Word.seedProbe code.tiles.length,
      R5StarSenderPrime.framed_seed sel.dig, R5StarSenderPrime.seedCB_widths code.tiles.length,
      sel.input⟩
  obtain ⟨E, hTP⟩ := take_effect sel
  have hTo : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] =
      sel.exit.output.take (sel.role.column.val + 1) := R5StarSelectTail.take_prefix sel
  have hpct : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+: (R5StarSelectTail.colTrace sel.exit col.val col.isLt).writtenPrefix := by
    rw [R5StarSelectTail.colTrace_prefix, hTo,
      show sel.exit.output.take (sel.role.column.val + 1) = (sel.exit.output.take col.val).take (sel.role.column.val + 1) by
        rw [List.take_take]; congr 1; omega]
    exact List.take_prefix _ _
  -- the written prefixes and controls agree
  obtain ⟨e₁, h₁⟩ := effectPath_of_outputPath namedTakeB tr.path
  obtain ⟨e₂, h₂⟩ := effectPath_of_outputPath namedTakeB (R5StarSelectTail.colTrace sel.exit col.val col.isLt).path
  rw [hD] at h₁ h₂
  obtain ⟨hwp, hst⟩ := R5StarSelectPostTakeOutput.post_take_unique hcode sel.role.side _ sel.role.word.bits
    sel.p sel.s hEncP hTP (n := col.val) (by omega) (le_of_lt col.isLt) h₁ h₂ hT hpct
  -- the canonical control is keyed
  have hkey : 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf (R5StarSelectTail.colTrace sel.exit col.val col.isLt).state := by
    by_cases hlast : col.val + 1 < sel.role.word.bits.length
    · exact R5StarSelectTail.colTrace_keyed sel.exit col.val hlast
    · rw [hD]
      exact R5StarSelectPostTakeOutput.last_keyed hcode sel.role.side sel.dig
        (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)
        sel.p sel.s (R5StarSenderPrime.framed_seed sel.dig) sel.role.word.bits sel.input col.val (by omega) _ _ _ h₂
  have hkey₁ : 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf tr.state := by
    rw [hst]; exact hkey
  -- one keyed step further fixes the written bit
  have hs₁ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB tr.state
      [sel.role.word.bits[col.val]'col.isLt] [tr.row.bp] [namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt) tr.row.bp tr.row.t]
      tr.row.t :=
    .cons _ _ [] [] [] _ tr.row tr.row_mem tr.source_eq tr.read_eq hkey₁ (.nil _)
  have hs₂ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB (R5StarSelectTail.colTrace sel.exit col.val col.isLt).state
      [sel.role.word.bits[col.val]'col.isLt] [(R5StarSelectTail.colTrace sel.exit col.val col.isLt).row.bp] [namedTakeB (R5StarSelectTail.colTrace sel.exit col.val col.isLt).state (sel.role.word.bits[col.val]'col.isLt) (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row.bp (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row.t]
      (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row.t :=
    .cons _ _ [] [] [] _ (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row_mem (R5StarSelectTail.colTrace sel.exit col.val col.isLt).source_eq (R5StarSelectTail.colTrace sel.exit col.val col.isLt).read_eq hkey (.nil _)
  obtain ⟨e₁', h₁'⟩ := effectPath_of_outputPath namedTakeB tr.path
  obtain ⟨e₂', h₂'⟩ := effectPath_of_outputPath namedTakeB (R5StarSelectTail.colTrace sel.exit col.val col.isLt).path
  have g₁ := h₁'.append hs₁
  have g₂ := h₂'.append hs₂
  rw [← List.take_succ_eq_append_getElem col.isLt, hD] at g₁ g₂
  obtain ⟨hout, -⟩ := R5StarSelectPostTakeOutput.post_take_unique hcode sel.role.side _ sel.role.word.bits
    sel.p sel.s hEncP hTP (n := col.val + 1) (by omega) col.isLt g₁ g₂
    (hT.trans (List.prefix_append _ _)) (hpct.trans (List.prefix_append _ _))
  rw [hwp] at hout
  have hbp : tr.row.bp = (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row.bp := List.singleton_inj.mp (List.append_cancel_left hout)
  exact PassDriverSelect.Data.row_eq_of_opts _ hW.optsFun_prop (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row tr.row (R5StarSelectTail.colTrace sel.exit col.val col.isLt).row_mem
    tr.row_mem (by rw [tr.source_eq, (R5StarSelectTail.colTrace sel.exit col.val col.isLt).source_eq, hst]) (by rw [tr.read_eq, (R5StarSelectTail.colTrace sel.exit col.val col.isLt).read_eq]) hbp

/-- **Same-path identity at a later column.** -/
theorem later_column_mem (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hcol : sel.role.column.val < r.column.val) :
    (r.position, r.tile) ∈ R5StarDeliveryMoves.laterStations sel := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  -- the TAKE prefix is a prefix of the station's written prefix
  obtain ⟨anc, r', c', -, hreg', hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
    R5StarSelectTrace.column_ancestor_trace cert.ancestry o r c hreg sel.role.column.val hcol
  have hsender' : r'.word.sender = x := by rw [hw']; exact hsender
  have hb' : r'.trace.row.b = false :=
    (R5StarSelectTrace.read_eq_of (hw'.trans hw) hcol').trans (take_read_zero sel)
  have h8' : 8 ≤ r'.slot.val := by
    have hget := R5StarReturnTake.slot_eight r'.side r'.odd r'.trace.row.b r'.trace.row.bp
      (ho'.trans hodd) hb'
    have := (List.getElem?_eq_some_iff.mp hget).1
    omega
  obtain ⟨hrow', hwp'⟩ := take_column_row cert sel hreg' hsender' hcol' h8'
  have hT : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+:
      r.trace.writtenPrefix := by
    rw [← hrow', ← hwp']; exact hpre'
  -- transport the station to the TAKE's word, side, parity and frame
  obtain ⟨w, sd, od, col, tr, sl, fr, fe⟩ := r
  simp only at hw hs hodd hf hcol hT ⊢
  subst hw
  subst hs
  have hod : od = sel.role.odd := hodd.trans sel.even.symm
  subst hod
  subst hf
  have hrow := later_row_eq cert sel col tr hcol hT
  unfold R5StarDeliveryMoves.laterStations
  refine List.mem_flatMap.mpr ⟨col, List.mem_filter.mpr ⟨List.mem_finRange col, by simpa using hcol⟩, ?_⟩
  have hm := mem_placed_station ⟨sel.role.word, sel.role.side, sel.role.odd, col, tr, sl,
    sel.role.frame, fe⟩ 0 (Nat.zero_le _)
  simp only [List.drop_zero] at hm
  rw [hrow] at hm
  exact hm

/-- **Same-path identity for SELECT stations after the TAKE.** -/
theorem post_take_mem_continuation (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hpost : sel.role.column.val < r.column.val ∨
      (r.column.val = sel.role.column.val ∧ sel.role.slot.val < r.slot.val)) :
    (r.position, r.tile) ∈ R5StarDeliveryMoves.selectContinuation sel := by
  unfold R5StarDeliveryMoves.selectContinuation
  simp only [List.mem_append]
  rcases hpost with h | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (Or.inr (later_column_mem cert sel hreg hsender h)))
  · exact Or.inl (Or.inl (Or.inl (take_column_mem_takeRest cert sel hreg hsender h1 h2)))

theorem post_take_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hpost : sel.role.column.val < r.column.val ∨
      (r.column.val = sel.role.column.val ∧ sel.role.slot.val < r.slot.val)) :
    (r.position, r.tile) ∈ R5StarDeliveryPrefixStock.pre sel bay fork := by
  unfold R5StarDeliveryPrefixStock.pre R5StarDeliveryMoves.delivery
  exact List.mem_append_left _ (List.mem_append_left _
    (post_take_mem_continuation cert sel hreg hsender hpost))

end
end Tile.Section4.Round3.R5StarSelectStationSamePath

#print axioms Tile.Section4.Round3.R5StarSelectStationSamePath.station_script
#print axioms Tile.Section4.Round3.R5StarSelectStationSamePath.take_column_row
#print axioms Tile.Section4.Round3.R5StarSelectStationSamePath.take_column_mem_takeRest
#print axioms Tile.Section4.Round3.R5StarSelectStationSamePath.later_row_eq
#print axioms Tile.Section4.Round3.R5StarSelectStationSamePath.later_column_mem
#print axioms Tile.Section4.Round3.R5StarSelectStationSamePath.post_take_mem_continuation
#print axioms Tile.Section4.Round3.R5StarSelectStationSamePath.post_take_mem_pre
