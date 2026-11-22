/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.StationSamePath
import Tile.Construction.Select.TrunkConsistent
import Tile.Construction.Select.PrefixGeometry

/-! # Old SELECT stations at sites of the delivery (AMB-PA item A, M3 §7.3)

Every registered SELECT station of the sender `x` of a source selection `sel` (any column,
any slot, before or after the actual TAKE) is a move of the original full SELECT row
`fullRow (selectedRows sel) sel.exit`, hence of an earlier draft lane A's position-distinct original
row chain of SELECT, CBP, FUP and FAN toward `bay`. Since every move of `delivery sel bay`
belongs to that chain (`Tile.Construction.Select.TrunkConsistent.delivery_subset`) and the chain's
positions are distinct (`delivery_full_positions_nodup`), an old station at a site of `delivery sel
bay` IS the delivery move at that site (`station_delivery_site`).

Before the TAKE (M3 §7.3: "before the recorded TAKE, semantic choices must be skips"):
* `canonical_prefix`: the actual TAKE path is event-free (`take_trace_events_false`);
* `take_row_column`: a registered owner-`x` station at slot `≥ 8` whose row is a semantic
  TAKE is at the TAKE column (its slot-8 ancestor is a TAKE, hence `sel.take`);
* `pre_wp` (strong induction on the column): every earlier station writes the selected
  exit output; a plain (event-free) row has the selected written bit
  (`even_eventfree_output_unique`), and a TAKE row off the TAKE column is impossible;
* `pre_take_station_mem`: the station's row is the selected row, or it is a read-zero
  alias before the choice slot whose first eight slots and full tiles do not depend on the
  written bit (`Tile.Construction.Select.PrefixGeometry.preSA_symbolic`).
-/
set_option autoImplicit false
namespace Tile.Construction.Select.StationSite
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.ParentPresent
open Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn)
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB
    effectPath_of_outputPath)
open Tile.Construction.Select.StationSamePath
open Tile.Construction.Select.ContinuationConsistent (fullRow selectedRows)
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
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-! ## 1. The actual TAKE path -/

section Selection
variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

theorem sel_encodes (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
  ⟨sel.hp, sel.dig, Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length,
    Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
    Tile.Construction.Transport.SenderPrime.framed_seed sel.dig,
        Tile.Construction.Transport.SenderPrime.seedCB_widths code.tiles.length,
    sel.input⟩

theorem take_wp_eq (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    sel.role.trace.writtenPrefix = sel.exit.output.take sel.role.column.val := by
  have hp := congrArg (List.take sel.role.column.val)
      (Tile.Construction.Select.Tail.take_prefix sel)
  have hlen := Tile.Construction.Select.Trace.writtenPrefix_length sel.role
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.take_take, Nat.min_eq_left (by omega)] at hp
  exact hp

theorem take_events_false (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x
    u) :
    ∃ E, EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB 3
      (sel.role.word.bits.take sel.role.column.val) sel.role.trace.writtenPrefix E
      sel.role.trace.state ∧ ∀ e ∈ E, e = false := by
  obtain ⟨d, hd⟩ : ∃ d : Fin 4, Tile.Construction.Seed.MacroSeedLane.sideIdx d = sel.role.side :=
    (Finite.surjective_of_injective
        Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective) sel.role.side
  exact Tile.Construction.Select.NoTakeOutput.take_trace_events_false sel.role sel.even sel.is_take
      d hd.symm
    _ sel.p sel.s (sel_encodes sel)

/-- **The canonical path before the TAKE column is event-free.** Its prefix up to a column
`j` before the TAKE writes the exit output, and the next row is keyed, plain and writes
the exit output's bit `j`. -/
theorem canonical_prefix (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (j : Nat) (hj : j < sel.role.column.val) :
    ∃ (e₀ : List Bool) (t : Nat) (ρ : Tile.Construction.Select.Select.Row),
      EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB 3 (sel.role.word.bits.take j)
        (sel.exit.output.take j) e₀ t ∧ (∀ e ∈ e₀, e = false) ∧
      ρ ∈ (cbpData sel.role.side sel.role.odd).rows ∧ ρ.s = t ∧
      sel.role.word.bits[j]? = some ρ.b ∧ 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf t ∧
      sel.exit.output[j]? = some ρ.bp ∧ namedTakeB t ρ.b ρ.bp ρ.t = false := by
  obtain ⟨E, hE, hz⟩ := take_events_false sel
  have hk := sel.role.column.isLt
  rw [Tile.Construction.Select.Tail.take_split _ j _ hj (le_of_lt hk)] at hE
  obtain ⟨t, o₁, o₂, e₁, e₂, ho, he, Q₁, Q₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hE
  cases Q₂ with
  | cons _ _ _ out2 ev2 _ ρ hρ hs hb hkey _ =>
    have hl₁ := Q₁.lengths.1
    rw [List.length_take, Nat.min_eq_left (by omega)] at hl₁
    have hwp := take_wp_eq sel
    have ho₁ : o₁ = sel.exit.output.take j := by
      have h1 : (o₁ ++ ρ.bp :: out2).take j = o₁ := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have h2 : sel.role.trace.writtenPrefix.take j = sel.exit.output.take j := by
        rw [hwp, List.take_take, Nat.min_eq_left (by omega)]
      rw [← h1, ← ho, h2]
    have hbp : sel.exit.output[j]? = some ρ.bp := by
      have h1 : sel.role.trace.writtenPrefix[j]? = some ρ.bp := by
        rw [ho, List.getElem?_append_right (by omega), hl₁, Nat.sub_self]; rfl
      rw [hwp, List.getElem?_take_of_lt hj] at h1
      exact h1
    refine ⟨e₁, t, ρ, by rw [← ho₁]; exact Q₁,
      fun e he' => hz e (by rw [he]; exact List.mem_append_left _ he'), hρ, hs, ?_, hkey, hbp, ?_⟩
    · rw [hb]; exact List.getElem?_eq_getElem _
    · have h := hz _ (by rw [he]; exact List.mem_append_right _ List.mem_cons_self)
      rw [hb]; exact h

/-- **A plain row before the TAKE column is the selected row.** -/
theorem eventfree_row (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (col : Fin sel.role.word.bits.length) (hj : col.val < sel.role.column.val)
    (tr : Tile.Construction.Prefix.Source.SelectColumn sel.role.side sel.role.odd sel.role.word.bits
        col)
    (hwp : tr.writtenPrefix = sel.exit.output.take col.val)
    (hev : namedTakeB tr.row.s tr.row.b tr.row.bp tr.row.t = false) :
    tr.row = (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row := by
  have hW := Tile.Construction.Select.Tail.sel_wf sel
  have hD := Tile.Construction.Return.Take.cbpData_even (side := sel.role.side) sel.even
  obtain ⟨e₀, t, ρ, Q₁, hz, hρ, hs, hb, hkey, hbp, hρev⟩ := canonical_prefix sel col.val hj
  obtain ⟨e, h₁⟩ := effectPath_of_outputPath namedTakeB tr.path
  rw [hwp] at h₁
  obtain ⟨he, hst⟩ := Tile.Construction.Select.NoTakeOutput.effectPath_unique hW namedTakeB h₁ Q₁
      rfl
  have hbv : ρ.b = sel.role.word.bits[col.val]'col.isLt := by
    rw [List.getElem?_eq_getElem col.isLt] at hb
    exact (Option.some.inj hb).symm
  have hk₁ : 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf tr.state := by rw [hst]; exact hkey
  have s₁ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB tr.state
      [sel.role.word.bits[col.val]'col.isLt] [tr.row.bp]
      [namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt) tr.row.bp tr.row.t] tr.row.t :=
    .cons _ _ [] [] [] _ tr.row tr.row_mem tr.source_eq tr.read_eq hk₁ (.nil _)
  have s₂ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB t
      [sel.role.word.bits[col.val]'col.isLt] [ρ.bp]
      [namedTakeB t (sel.role.word.bits[col.val]'col.isLt) ρ.bp ρ.t] ρ.t :=
    .cons _ _ [] [] [] _ ρ hρ hs hbv hkey (.nil _)
  have g₁ := h₁.append s₁
  have g₂ := Q₁.append s₂
  rw [← List.take_succ_eq_append_getElem col.isLt, hD] at g₁ g₂
  have hev₁ : namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt) tr.row.bp tr.row.t =
      false := by
    rw [← tr.source_eq, ← tr.read_eq]; exact hev
  have hev₂ : namedTakeB t (sel.role.word.bits[col.val]'col.isLt) ρ.bp ρ.t = false := by
    rw [← hbv]; exact hρev
  have z₁ : ∀ y ∈ e ++ [namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt)
      tr.row.bp tr.row.t], y = false := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rw [he] at hy; exact hz y hy
    · rw [List.mem_singleton.mp hy]; exact hev₁
  have z₂ : ∀ y ∈ e₀ ++ [namedTakeB t (sel.role.word.bits[col.val]'col.isLt) ρ.bp ρ.t],
      y = false := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hz y hy
    · rw [List.mem_singleton.mp hy]; exact hev₂
  obtain ⟨hout, -⟩ := Tile.Construction.Select.NoTakeOutput.even_eventfree_output_unique hcode
      sel.role.side _
    _ sel.p sel.s (sel_encodes sel) (List.take_prefix _ _) g₁ g₂ z₁ z₂
  have hbpe : tr.row.bp = ρ.bp := List.singleton_inj.mp (List.append_cancel_left hout)
  have hct_st : (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).state = t :=
    Tile.Construction.Return.Take.outputPath_unique hW
        (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).path
      Q₁.output (Tile.Construction.Select.Tail.colTrace_prefix sel.exit col.val col.isLt)
  have hct_bp : (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row.bp =
      ρ.bp := by
    have h := Tile.Construction.Select.Tail.colTrace_bp sel.exit col.val col.isLt
    rw [List.getElem?_eq_getElem (by rw [Tile.Construction.Select.Tail.output_length]; exact
                                        col.isLt)] at hbp
    rw [h]; exact Option.some.inj hbp
  exact Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop
    (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row tr.row
    (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row_mem tr.row_mem
    (by rw [tr.source_eq, (Tile.Construction.Select.Tail.colTrace sel.exit col.val
        col.isLt).source_eq,
      hct_st, hst])
    (by rw [tr.read_eq, (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).read_eq])
    (hbpe.trans hct_bp.symm)

/-- The same statement for a station of the TAKE's word, side and parity. -/
theorem eventfree_station (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (r : SelectStationRole) (hw : r.word = sel.role.word) (hs : r.side = sel.role.side)
    (hodd : r.odd = false) (hj : r.column.val < sel.role.column.val)
    (hwp : r.trace.writtenPrefix = sel.exit.output.take r.column.val)
    (hev : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false)
    (hcl : r.column.val < sel.role.word.bits.length) :
    r.trace.row = (Tile.Construction.Select.Tail.colTrace sel.exit r.column.val hcl).row := by
  obtain ⟨w, sd, od, col, tr, sl, fr, fe⟩ := r
  simp only at hw hs hodd hj hwp hev hcl ⊢
  subst hw
  subst hs
  have hod : od = sel.role.odd := hodd.trans sel.even.symm
  subst hod
  exact eventfree_row sel col hj tr hwp hev

end Selection

/-! ## 2. TAKE rows only at the TAKE column -/

/-- **A semantic TAKE row at slot `≥ 8` is at the TAKE column.** -/
theorem take_row_column (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) (h8 : 8 ≤ r.slot.val)
    (ht : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = true) :
    r.column.val = sel.role.column.val := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      ht
  obtain ⟨a8, r'', c'', -, hreg8, hcol8, hslot8, hw8, -, ho8, -, -, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace cert.ancestry o r c hreg 8 h8
  have hrow'' : r''.trace.row = r.trace.row := hrow8 hodd hb le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb
  have htake : r''.IsTake := by
    refine ⟨?_, ?_⟩
    · have h := Tile.Construction.Return.Take.slot_eight r''.side r''.odd r''.trace.row.b
        r''.trace.row.bp
        ho'' hb''
      rw [← hslot8] at h
      rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
    · rw [hrow'']; exact ht
  have hsender'' : r''.word.sender = x := by rw [hw8]; exact hsender
  obtain ⟨hr, -⟩ := Tile.Construction.Select.TakeUnique.take_role_eq cert sel hreg8 htake ho''
      hsender''
  subst hr
  exact hcol8.symm

/-! ## 3. Written prefixes before the TAKE -/

/-- **Every station up to the TAKE column writes the selected exit output.** -/
theorem pre_wp (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∀ (j : Nat), j ≤ sel.role.column.val →
    ∀ {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef},
    (cert.ancestry.registration o).source = .selectStation r c → r.word.sender = x →
    r.column.val = j → r.trace.writtenPrefix = sel.exit.output.take j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj o r c hreg hsender hcol
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hlen : r.trace.writtenPrefix.length = j := by
    rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol]
  have hout_len : j < sel.exit.output.length := by
    rw [Tile.Construction.Select.Tail.output_length]; have := sel.role.column.isLt; omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < j
  · obtain ⟨anc, r', c', -, hreg', hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
      Tile.Construction.Select.Trace.column_ancestor_trace cert.ancestry o r c hreg i (by omega)
    have hsender' : r'.word.sender = x := by rw [hw']; exact hsender
    have hwp' := ih i (by omega) (by omega) hreg' hsender' hcol'
    have hentry := Tile.Construction.Select.Trace.written_of_column_ancestor hpre'
    rw [hcol'] at hentry
    rw [hentry, List.getElem?_take_of_lt hi]
    have hev : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t = false := by
      cases ht : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _
            _ _ ht
        have h8 : 8 ≤ r'.slot.val := by
          have hget := Tile.Construction.Return.Take.slot_eight r'.side r'.odd r'.trace.row.b
              r'.trace.row.bp
            (ho'.trans hodd) hb
          have := (List.getElem?_eq_some_iff.mp hget).1
          omega
        have := take_row_column cert sel hreg' hsender' h8 ht
        omega
    have hcl' : r'.column.val < sel.role.word.bits.length := by
      have := sel.role.column.isLt; omega
    have hrow := eventfree_station sel r' (hw'.trans hw) (hs'.trans hs) (ho'.trans hodd)
      (by omega) (by rw [hcol']; exact hwp') hev hcl'
    rw [hrow, Tile.Construction.Select.Tail.colTrace_bp]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [hcol']
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-! ## 4. Old stations before the TAKE -/

/-- An alias row before the choice slot of a read-zero row: same position and full tile as the
entry of the same slot in any row of the same source state. -/
theorem alias_mem (r : SelectStationRole) (hodd : r.odd = false)
    (R : Tile.Construction.Select.Select.Row)
    (hb : R.b = r.trace.row.b) (hs : r.trace.row.s = R.s)
    (hb0 : r.trace.row.b = false) (h8 : r.slot.val < 8) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.placed r.frame
      (Tile.Construction.Intake.DeliveryMoves.stationRaw r.side r.odd r.word.bits.length
          r.column.val R) := by
  have hD : cbpData r.side r.odd = Tile.Construction.Family.Select.evenData r.side :=
    Tile.Construction.Return.Take.cbpData_even hodd
  have hRb : R.b = false := hb.trans hb0
  have hlen : 8 < ((cbpData r.side r.odd).slots R.b R.bp).length :=
    (List.getElem?_eq_some_iff.mp (Tile.Construction.Return.Take.slot_eight r.side r.odd R.b R.bp
        hodd hRb)).1
  have hx : ((Tile.Construction.Family.Select.evenData r.side).slots false
      r.trace.row.bp)[r.slot.val]? =
      some r.station.sourceSlot := by
    have h : ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]? =
        some r.station.sourceSlot := List.getElem?_eq_getElem r.slot.isLt
    simpa only [hD, hb0] using h
  have hlen' : 8 < ((Tile.Construction.Family.Select.evenData r.side).slots false R.bp).length := by
    simpa only [hD, hRb] using hlen
  obtain ⟨x', hx'⟩ : ∃ x', ((Tile.Construction.Family.Select.evenData r.side).slots false
      R.bp)[r.slot.val]? = some x' :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨hxx, htile⟩ := Tile.Construction.Select.PrefixGeometry.preSA_symbolic r.side r.trace.row R
      hs
    r.slot.val h8 _ _ hx hx'
  have hmem : x' ∈ (cbpData r.side r.odd).slots R.b R.bp := by
    rw [hD, hRb]; exact List.mem_of_getElem? hx'
  unfold Tile.Construction.Intake.DeliveryMoves.placed
      Tile.Construction.Intake.DeliveryMoves.stationRaw
  refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x', hmem, rfl⟩, ?_⟩
  apply Prod.ext
  · show r.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd
            r.word.bits.length r.column.val)
        x'.1) =
      r.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd
            r.word.bits.length r.column.val)
        r.station.sourceSlot.1)
    rw [hxx]
  · show Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      r.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.side (r.odd,l))
          ((cbpData r.side r.odd).tile
            x'.2.1 R)) =
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex r.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.side (r.odd,l))
          ((cbpData r.side r.odd).tile r.station.sourceSlot.2.1 r.trace.row))
    rw [hD, htile]

/-- **An old station before the TAKE is a move of the original full SELECT row.** -/
theorem pre_take_station_mem (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hpre : r.column.val < sel.role.column.val ∨
      (r.column.val = sel.role.column.val ∧ r.slot.val ≤ 8)) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
      (fullRow (selectedRows sel) sel.exit) := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hW := Tile.Construction.Select.Tail.sel_wf sel
  have hod : r.odd = sel.role.odd := hodd.trans sel.even.symm
  have hlenw : r.word.bits.length = sel.role.word.bits.length := by rw [hw]
  have hle : r.column.val ≤ sel.role.column.val := by omega
  have hwp := pre_wp cert sel r.column.val hle hreg hsender rfl
  have hcl : r.column.val < sel.role.word.bits.length := by rw [← hlenw]; exact r.column.isLt
  let C : Fin sel.role.word.bits.length := ⟨r.column.val, hcl⟩
  -- the actual path in the TAKE's table and word
  have hI : r.word.bits.take r.column.val = sel.role.word.bits.take r.column.val := by
    have e := hw
    generalize r.column.val = n
    rw [e]
  have p₁ : OutputPath (cbpData sel.role.side sel.role.odd) 3
      (sel.role.word.bits.take r.column.val) (sel.exit.output.take r.column.val)
      r.trace.state := by
    have hDD : cbpData r.side r.odd = cbpData sel.role.side sel.role.odd := by rw [hs, hod]
    have h := r.trace.path
    rw [hI, hwp, hDD] at h
    exact h
  have hstate : r.trace.row.s = (selectedRows sel C).s := by
    rw [r.trace.source_eq]
    unfold selectedRows
    split_ifs with hk
    · rw [sel.role.trace.source_eq]
      have p₂ := sel.role.trace.path
      rw [take_wp_eq sel, ← hk] at p₂
      exact Tile.Construction.Return.Take.outputPath_unique hW p₁ p₂ rfl
    · rw [(Tile.Construction.Select.Tail.colTrace sel.exit C.val C.isLt).source_eq]
      exact Tile.Construction.Return.Take.outputPath_unique hW p₁
        (Tile.Construction.Select.Tail.colTrace sel.exit C.val C.isLt).path
        (Tile.Construction.Select.Tail.colTrace_prefix sel.exit C.val C.isLt).symm
  have hbr : (selectedRows sel C).b = r.trace.row.b := by
    rw [Tile.Construction.Select.ContinuationConsistent.selectedRows_b]
    have h := Tile.Construction.Select.Trace.read_at (r := r) (congrArg WordVersion.bits hw) rfl
    rw [List.getElem?_eq_getElem hcl] at h
    exact Option.some.inj h
  have hcases : r.trace.row = selectedRows sel C ∨
      (r.trace.row.b = false ∧ r.slot.val < 8) := by
    by_cases h8 : 8 ≤ r.slot.val
    · left
      by_cases hk : r.column.val = sel.role.column.val
      · obtain ⟨hrow, -⟩ := take_column_row cert sel hreg hsender hk h8
        simp only [selectedRows, C, if_pos hk]
        exact hrow
      · have hlt : r.column.val < sel.role.column.val := by omega
        have hev : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false := by
          cases ht : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t with
          | false => rfl
          | true => exact absurd (take_row_column cert sel hreg hsender h8 ht) hk
        simp only [selectedRows, C, if_neg hk]
        exact eventfree_station sel r hw hs hodd hlt hwp hev hcl
    · by_cases hb : r.trace.row.b = false
      · exact Or.inr ⟨hb, by omega⟩
      · left
        have hev : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false := by
          cases ht : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t with
          | false => rfl
          | true =>
            obtain ⟨-, -, -, -, hb', -, -⟩ :=
                Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _ ht
            exact absurd hb' hb
        by_cases hk : r.column.val = sel.role.column.val
        · exfalso
          exact hb ((Tile.Construction.Select.Trace.read_eq_of hw hk).trans (take_read_zero sel))
        · have hlt : r.column.val < sel.role.column.val := by omega
          simp only [selectedRows, C, if_neg hk]
          exact eventfree_station sel r hw hs hodd hlt hwp hev hcl
  have hst : (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
      (Tile.Construction.Intake.DeliveryMoves.stationRaw sel.role.side sel.role.odd
          sel.role.word.bits.length
        r.column.val (selectedRows sel C)) := by
    have e : Tile.Construction.Intake.DeliveryMoves.stationRaw sel.role.side sel.role.odd
        r.word.bits.length
        r.column.val (selectedRows sel C) = Tile.Construction.Intake.DeliveryMoves.stationRaw
            sel.role.side
        sel.role.odd sel.role.word.bits.length r.column.val (selectedRows sel C) :=
      congrArg (fun L => Tile.Construction.Intake.DeliveryMoves.stationRaw sel.role.side
          sel.role.odd L
        r.column.val (selectedRows sel C)) hlenw
    rcases hcases with h | ⟨hb0, h8⟩
    · have hm := mem_placed_station r 0 (Nat.zero_le _)
      rw [List.drop_zero, h, hf, hs, hod, e] at hm
      exact hm
    · have hm := alias_mem r hodd (selectedRows sel C) hbr hstate hb0 h8
      rw [hf, hs, hod, e] at hm
      exact hm
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp hst
  exact List.mem_map.mpr ⟨a, List.mem_append_left _
    (List.mem_flatMap.mpr ⟨C, List.mem_finRange C, ha⟩), heq⟩

/-! ## 5. The original row chain -/

/-- Lane A's position-distinct original row chain toward `bay`. -/
def chain {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
      ((List.finRange (sel.root.content.n+12)).flatMap
    (Tile.Construction.Select.TrunkConsistent.deliveryLevelMoves sel bay))

theorem fullRow_mem_chain {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {m : Tile.Construction.Intake.DeliveryLinks.Move}
    (hm : m ∈ Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
        (fullRow (selectedRows sel) sel.exit)) :
    m ∈ chain sel bay := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have h0 : (0 : Nat) < sel.root.content.n + 11 := by omega
  have h0' : (0 : Nat) < sel.root.content.n + 2 := by omega
  have hq' : (Position.translate (Tile.Construction.Select.Select.pos 0 (17 * ((0 : Nat) : Int))
        (7 * (((0 : Nat) - (sel.root.content.n + 2) : Nat) : Int))) q.1, q.2) ∈
      Tile.Construction.Select.TrunkConsistent.deliveryLevelMoves sel bay ⟨0, by omega⟩ := by
    simp only [Tile.Construction.Select.TrunkConsistent.deliveryLevelMoves, dif_pos h0,
      Tile.Construction.Select.TrunkConsistent.allLevelMoves,
          Tile.Construction.Select.TrunkConsistent.allRows, dif_pos h0',
      Tile.Construction.Select.TrunkConsistent.rowMoves]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  have ht : Position.translate (Tile.Construction.Select.Select.pos 0 (17 * ((0 : Nat) : Int))
      (7 * (((0 : Nat) - (sel.root.content.n + 2) : Nat) : Int))) q.1 = q.1 := by
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos]
  unfold chain Tile.Construction.Intake.DeliveryMoves.placed
  refine List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, hq'⟩, ?_⟩
  simp only [ht]

/-- **Every registered owner-`x` SELECT station is a move of the original row chain.** -/
theorem station_chain_mem (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) :
    (r.position, r.tile) ∈ chain sel bay := by
  by_cases hpost : sel.role.column.val < r.column.val ∨
      (r.column.val = sel.role.column.val ∧ sel.role.slot.val < r.slot.val)
  · exact fullRow_mem_chain sel bay
      (Tile.Construction.Select.ContinuationConsistent.continuation_subset sel _
        (post_take_mem_continuation cert sel hreg hsender hpost))
  · have h8 := Tile.Construction.Take.Decode.take_slot sel.role sel.even sel.is_take
    exact fullRow_mem_chain sel bay (pre_take_station_mem cert sel hreg hsender (by omega))

/-- **Same-site identity on the SELECT/dispatch delivery.** An old owner-`x` SELECT station at
the site of a move of `delivery sel bay` is that move. -/
theorem station_delivery_site (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryMoves.delivery sel bay, r.position = a.1 →
        (r.position, r.tile) = a := by
  intro a ha hpos
  exact List.inj_on_of_nodup_map
      (Tile.Construction.Select.TrunkConsistent.delivery_full_positions_nodup sel bay)
    (station_chain_mem cert sel bay hreg hsender)
        (Tile.Construction.Select.TrunkConsistent.delivery_subset sel bay a ha)
    hpos

/-- The same in membership form for the delivery prefix. -/
theorem station_mem_pre_of_delivery (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) (a : Tile.Construction.Intake.DeliveryLinks.Move)
    (ha : a ∈ Tile.Construction.Intake.DeliveryMoves.delivery sel bay) (hpos : r.position = a.1) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  rw [station_delivery_site cert sel bay hreg hsender a ha hpos]
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre
  exact List.mem_append_left _ ha

end
end Tile.Construction.Select.StationSite

#print axioms Tile.Construction.Select.StationSite.canonical_prefix
#print axioms Tile.Construction.Select.StationSite.eventfree_row
#print axioms Tile.Construction.Select.StationSite.take_row_column
#print axioms Tile.Construction.Select.StationSite.pre_wp
#print axioms Tile.Construction.Select.StationSite.alias_mem
#print axioms Tile.Construction.Select.StationSite.pre_take_station_mem
#print axioms Tile.Construction.Select.StationSite.fullRow_mem_chain
#print axioms Tile.Construction.Select.StationSite.station_chain_mem
#print axioms Tile.Construction.Select.StationSite.station_delivery_site
#print axioms Tile.Construction.Select.StationSite.station_mem_pre_of_delivery
