/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseEntrySf
import Tile.Construction.Select.NoTakeOutput
import Tile.Construction.Select.PrefixPlain
import Tile.Construction.Select.PrefixGeometry
import Tile.Construction.Select.OwnClearance
import Tile.Construction.Select.Cube
import Tile.Construction.Passes.Out.OutgoingEnvelope

/-! # Agreement of actual SELECT material with the final-binder script

Only completed columns of an actual occurrence enter the event-free comparison.
A current speculative TAKE row is handled before its choice slot by full-tile
geometry. At the forced final binder, all installed options take; earlier plain
options are identified by comparing their observed next output bit.
-/
set_option autoImplicit false
namespace Tile.Construction.Progress.CaseEntrySfClosed
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseEntrySf
open Tile.Construction.Select.PrefixEffect Tile.Construction.Select.NoTakeOutput
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A prefix output path with the retained emitted bits inherits a plain annotation. -/
theorem plain_of_output_prefix {D : Tile.Construction.Select.Select.Data} (hW : D.WF)
    {input out events : List Bool} {t : Nat}
    (whole : EffectPath D namedTakeB 3 input out events t)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j ≤ input.length)
    {u : Nat} (part : OutputPath D 3 (input.take j) (out.take j) u) :
    ∃ ev, EffectPath D namedTakeB 3 (input.take j) (out.take j) ev u ∧
      ∀ e ∈ ev, e = false := by
  have hsplit := whole
  rw [← List.take_append_drop j input] at hsplit
  obtain ⟨s,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hsplit
  have hlen : o₁.length = j := by
    rw [h₁.lengths.1, List.length_take, Nat.min_eq_left hj]
  have hout : o₁ = out.take j := by rw [ho, ← hlen, List.take_left]
  have hstate := Tile.Construction.Return.Take.outputPath_unique hW h₁.output part hout
  refine ⟨e₁, ?_, ?_⟩
  · rw [← hout, ← hstate]
    exact h₁
  · intro e hem
    apply plain e
    rw [he]
    exact List.mem_append_left _ hem

/-- Any annotation of that same prefix output path is plain. -/
theorem annotation_plain_of_output_prefix {D : Tile.Construction.Select.Select.Data} (hW : D.WF)
    {input out events : List Bool} {t : Nat}
    (whole : EffectPath D namedTakeB 3 input out events t)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j ≤ input.length)
    {u : Nat} {ev : List Bool}
    (part : EffectPath D namedTakeB 3 (input.take j) (out.take j) ev u) :
    ∀ e ∈ ev, e = false := by
  obtain ⟨ev',hp,hz⟩ := plain_of_output_prefix hW whole plain j hj part.output
  have he := (effectPath_unique hW namedTakeB part hp rfl).1
  simpa only [he] using hz

/-- An earlier chosen column keeps the TAKE path's complete emitted prefix. -/
theorem prefixColumn_events_false (take : SelectStationRole) (hodd : take.odd = false)
    {events : List Bool}
    (whole : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB 3
      (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.state)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j < take.column.val) :
    ∃ ev, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB 3
      (take.word.bits.take j) (prefixColumn take j hj).writtenPrefix ev
      (prefixColumn take j hj).state ∧ ∀ e ∈ ev, e = false := by
  have hW : (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).WF := by
    rw [hodd]; exact Tile.Construction.Select.ExitTake.evenData_wf take.side
  have hjlen : j ≤ (take.word.bits.take take.column.val).length := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact Nat.le_of_lt hj
  have part : OutputPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd) 3
      ((take.word.bits.take take.column.val).take j) (take.trace.writtenPrefix.take j)
      (prefixColumn take j hj).state := by
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj),
      prefixColumn_writtenPrefix] using (prefixColumn take j hj).path
  obtain ⟨ev,hp,hz⟩ := plain_of_output_prefix hW whole plain j hjlen part
  refine ⟨ev,?_,hz⟩
  simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj),
    prefixColumn_writtenPrefix] using hp

/-- Every prescribed role uses an event-free complete-column path. -/
theorem planned_role_events_false {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c)
    (r : SelectStationRole) (hr : r ∈ rolesThroughTake P.take) :
    ∃ ev, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd) namedTakeB 3
      (r.word.bits.take r.column.val) r.trace.writtenPrefix ev r.trace.state ∧
      ∀ e ∈ ev, e = false := by
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      P.take.word.bits P.p P.s := by
    rw [P.take_role.1]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ c.original.bits P.p P.s P.hEnc
  obtain ⟨events,whole,plain⟩ := take_trace_events_false P.take P.take_role.2.2.1
    P.take_isTake (2+c.side) (by rw [P.take_role.2.1]; rfl)
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 P.p P.s hEnc
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    simpa only [prefixStation] using
      prefixColumn_events_false P.take P.take_role.2.2.1 whole plain j.val j.isLt
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact ⟨events,whole,plain⟩

/-- Both anchored roles read the same bit when their columns agree. -/
theorem anchored_read_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (hcol : a.column.val = b.column.val) : a.trace.row.b = b.trace.row.b := by
  have hwords : a.word.bits = b.word.bits :=
    congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits (ha.1.trans hb.1.symm)
  have hget : a.word.bits[a.column.val]? = b.word.bits[b.column.val]? :=
    (congrArg (fun w : List Bool => w[a.column.val]?) hwords).trans
      (congrArg (fun i : Nat => b.word.bits[i]?) hcol)
  rw [List.getElem?_eq_getElem a.column.isLt, List.getElem?_eq_getElem b.column.isLt] at hget
  exact a.trace.read_eq.trans ((Option.some.inj hget).trans b.trace.read_eq.symm)

/-- Event-free anchored complete prefixes have the same output and reached control. -/
theorem anchored_plain_controls (c : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.selectWord.bits p s)
    (a b : SelectStationRole) (ha : ScriptRole hcode hseed c a)
    (hb : ScriptRole hcode hseed c b) (hcol : a.column.val = b.column.val)
    {ea eb : List Bool}
    (pa : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd) namedTakeB 3
      (a.word.bits.take a.column.val) a.trace.writtenPrefix ea a.trace.state)
    (pb : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd) namedTakeB 3
      (b.word.bits.take b.column.val) b.trace.writtenPrefix eb b.trace.state)
    (za : ∀ e ∈ ea, e = false) (zb : ∀ e ∈ eb, e = false) :
    a.trace.writtenPrefix = b.trace.writtenPrefix ∧ a.trace.state = b.trace.state := by
  have pa' : EffectPath (Tile.Construction.Family.Select.evenData c.selectSide) namedTakeB 3
      (c.selectWord.bits.take a.column.val) a.trace.writtenPrefix ea a.trace.state := by
    simpa only [ha.1,ha.2.1,ha.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false] using pa
  have pb' : EffectPath (Tile.Construction.Family.Select.evenData c.selectSide) namedTakeB 3
      (c.selectWord.bits.take a.column.val) b.trace.writtenPrefix eb b.trace.state := by
    simpa only [hb.1,hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,hcol] using pb
  exact even_eventfree_output_unique hcode c.selectSide
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
    c.selectWord.bits p s hEnc ⟨c.selectWord.bits.drop a.column.val,List.take_append_drop _ _⟩ pa'
        pb' za zb

/-- At an observed plain current option, output uniqueness identifies the whole numeric row. -/
theorem anchored_plain_rows_eq (c : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.selectWord.bits p s)
    (a b : SelectStationRole) (ha : ScriptRole hcode hseed c a)
    (hb : ScriptRole hcode hseed c b) (hcol : a.column.val = b.column.val)
    {ea eb : List Bool}
    (pa : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd) namedTakeB 3
      (a.word.bits.take a.column.val) a.trace.writtenPrefix ea a.trace.state)
    (pb : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd) namedTakeB 3
      (b.word.bits.take b.column.val) b.trace.writtenPrefix eb b.trace.state)
    (za : ∀ e ∈ ea, e = false) (zb : ∀ e ∈ eb, e = false)
    (hkey : 4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).keyOf
        b.trace.state)
    (hna : namedTakeB a.trace.row.s a.trace.row.b a.trace.row.bp a.trace.row.t = false)
    (hnb : namedTakeB b.trace.row.s b.trace.row.b b.trace.row.bp b.trace.row.t = false) :
    a.trace.row = b.trace.row := by
  obtain ⟨hout,hstate⟩ := anchored_plain_controls c hEnc a b ha hb hcol pa pb za zb
  let D := Tile.Construction.Family.Select.evenData c.selectSide
  have hw : D.WF := Tile.Construction.Select.ExitTake.evenData_wf _
  have hamem : a.trace.row ∈ D.rows := by
    simpa only [ha.2.1,ha.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using a.trace.row_mem
  have hbmem : b.trace.row ∈ D.rows := by
    simpa only [hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using b.trace.row_mem
  have hkeyb : 4 ≤ D.keyOf b.trace.state := by
    simpa only [hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using hkey
  have hkeya : 4 ≤ D.keyOf a.trace.state := by rw [hstate]; exact hkeyb
  have pa' : EffectPath D namedTakeB 3 (c.selectWord.bits.take a.column.val)
      a.trace.writtenPrefix ea a.trace.state := by
    simpa only [ha.1,ha.2.1,ha.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using pa
  have pb' : EffectPath D namedTakeB 3 (c.selectWord.bits.take a.column.val)
      b.trace.writtenPrefix eb b.trace.state := by
    simpa only [hb.1,hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D,hcol] using pb
  have onea : EffectPath D namedTakeB a.trace.state [a.trace.row.b] [a.trace.row.bp]
      [namedTakeB a.trace.state a.trace.row.b a.trace.row.bp a.trace.row.t] a.trace.row.t :=
    .cons _ _ [] [] [] _ a.trace.row hamem a.trace.source_eq rfl hkeya (.nil _)
  have oneb : EffectPath D namedTakeB b.trace.state [b.trace.row.b] [b.trace.row.bp]
      [namedTakeB b.trace.state b.trace.row.b b.trace.row.bp b.trace.row.t] b.trace.row.t :=
    .cons _ _ [] [] [] _ b.trace.row hbmem b.trace.source_eq rfl hkeyb (.nil _)
  have araw : a.word.bits[a.column.val]? = some a.trace.row.b := by
    rw [List.getElem?_eq_getElem a.column.isLt,a.trace.read_eq]
  have braw : b.word.bits[b.column.val]? = some b.trace.row.b := by
    rw [List.getElem?_eq_getElem b.column.isLt,b.trace.read_eq]
  have abit : c.selectWord.bits[a.column.val]? = some a.trace.row.b :=
    (congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
        w.bits[a.column.val]?) ha.1).symm.trans araw
  have bbit : c.selectWord.bits[a.column.val]? = some b.trace.row.b :=
    (congrArg (fun i : Nat => c.selectWord.bits[i]?) hcol).trans
      ((congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
          w.bits[b.column.val]?) hb.1).symm.trans braw)
  have hia : c.selectWord.bits.take a.column.val ++ [a.trace.row.b] =
      c.selectWord.bits.take (a.column.val+1) := by
    rw [List.take_add_one,abit]; rfl
  have hib : c.selectWord.bits.take a.column.val ++ [b.trace.row.b] =
      c.selectWord.bits.take (a.column.val+1) := by
    rw [List.take_add_one,bbit]; rfl
  have paa := pa'.append onea
  have pbb := pb'.append oneb
  rw [hia,← a.trace.source_eq,hna] at paa
  rw [hib,← b.trace.source_eq,hnb] at pbb
  have zaa : ∀ e ∈ ea ++ [false], e = false := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact za e he
    · simpa only [List.mem_singleton] using he
  have zbb : ∀ e ∈ eb ++ [false], e = false := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact zb e he
    · simpa only [List.mem_singleton] using he
  have he := (even_eventfree_output_unique hcode c.selectSide
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 c.selectWord.bits p s hEnc
    ⟨c.selectWord.bits.drop (a.column.val+1),List.take_append_drop _ _⟩ paa pbb zaa zbb).1
  have hbp : a.trace.row.bp = b.trace.row.bp :=
    (List.cons.inj (List.append_inj' he rfl).2).1
  exact Tile.Construction.Select.Select.Data.row_eq_of_opts D hw.optsFun_prop b.trace.row
      a.trace.row
    hbmem hamem (a.trace.source_eq.trans (hstate.trans b.trace.source_eq.symm))
    (anchored_read_eq c a b ha hb hcol) hbp

/-- Every completed earlier chosen column has a plain current annotation. -/
theorem prefixColumn_named_false (take : SelectStationRole) (hodd : take.odd = false)
    {events : List Bool}
    (whole : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB 3
      (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.state)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j < take.column.val) :
    namedTakeB (prefixColumn take j hj).row.s (prefixColumn take j hj).row.b
      (prefixColumn take j hj).row.bp (prefixColumn take j hj).row.t = false := by
  let tr := prefixColumn take j hj
  let D := Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd
  have hW : D.WF := by
    dsimp only [D]
    rw [hodd]
    exact Tile.Construction.Select.ExitTake.evenData_wf _
  obtain ⟨ev,pref,zpref⟩ := prefixColumn_events_false take hodd whole plain j hj
  have one : EffectPath D namedTakeB tr.state [tr.row.b] [tr.row.bp]
      [namedTakeB tr.state tr.row.b tr.row.bp tr.row.t] tr.row.t :=
    .cons _ _ [] [] [] _ tr.row tr.row_mem tr.source_eq rfl
      (prefixColumn_key_live take j hj) (.nil _)
  have ext := pref.append one
  have hbit : take.word.bits[j]? = some tr.row.b := by
    rw [List.getElem?_eq_getElem (lt_trans hj take.column.isLt), tr.read_eq]
  have hinput : (take.word.bits.take take.column.val).take (j+1) =
      take.word.bits.take j ++ [tr.row.b] := by
    rw [List.take_take, Nat.min_eq_left (Nat.succ_le_iff.mpr hj), List.take_add_one,hbit]
    rfl
  have hjout : j < take.trace.writtenPrefix.length := by
    rw [take.trace.path.length,List.length_take,Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact hj
  have hbp := prefixColumn_bp take j hj
  rw [List.getElem?_eq_getElem hjout] at hbp
  have houtput : take.trace.writtenPrefix.take (j+1) = tr.writtenPrefix ++ [tr.row.bp] := by
    rw [List.take_succ_eq_append_getElem hjout, Option.some.inj hbp,
      ← prefixColumn_writtenPrefix take j hj]
  have ext' : EffectPath D namedTakeB 3
      ((take.word.bits.take take.column.val).take (j+1))
      (take.trace.writtenPrefix.take (j+1))
      (ev ++ [namedTakeB tr.state tr.row.b tr.row.bp tr.row.t]) tr.row.t := by
    rw [hinput,houtput]
    exact ext
  have hjlen : j+1 ≤ (take.word.bits.take take.column.val).length := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact Nat.succ_le_iff.mpr hj
  have hz := annotation_plain_of_output_prefix hW whole plain (j+1) hjlen ext'
  have he := hz (namedTakeB tr.state tr.row.b tr.row.bp tr.row.t)
    (List.mem_append_right _ (List.mem_singleton_self _))
  change namedTakeB tr.row.s tr.row.b tr.row.bp tr.row.t = false
  rw [tr.source_eq]
  exact he

/-- The TAKE plan's own complete prefix is event-free. -/
theorem plan_events_false {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∃ events, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData P.take.side
        P.take.odd) namedTakeB 3
      (P.take.word.bits.take P.take.column.val) P.take.trace.writtenPrefix events
      P.take.trace.state ∧ ∀ e ∈ events, e = false := by
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      P.take.word.bits P.p P.s := by
    rw [P.take_role.1]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ c.original.bits P.p P.s P.hEnc
  exact take_trace_events_false P.take P.take_role.2.2.1 P.take_isTake (2+c.side)
    (by rw [P.take_role.2.1]; rfl) (Tile.Construction.Model.Scale.widths code.tiles.length).1 P.p
        P.s hEnc

/-- Each planned role is in an earlier plain column or in the TAKE column itself;
its current table key is live in either case. -/
theorem planned_role_facts {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c)
    (r : SelectStationRole) (hr : r ∈ rolesThroughTake P.take) :
    r.column.val ≤ P.take.column.val ∧
    (r.column.val < P.take.column.val →
      namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false) ∧
    (r.column.val = P.take.column.val → r.trace.row = P.take.trace.row) ∧
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).keyOf r.trace.state := by
  obtain ⟨ev,whole,plain⟩ := plan_events_false P
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    refine ⟨Nat.le_of_lt j.isLt, ?_, ?_, prefixColumn_key_live P.take j.val j.isLt⟩
    · intro _
      exact prefixColumn_named_false P.take P.take_role.2.2.1 whole plain j.val j.isLt
    · intro he
      exact (Nat.ne_of_lt j.isLt he).elim
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    refine ⟨le_rfl, ?_, fun _ => rfl, ?_⟩
    · intro he
      exact (Nat.lt_irrefl _ he).elim
    · have hk := Tile.Construction.Invariant.StationTake.take_source_keyed P.take.side P.take.odd
        P.take.trace.row.s P.take.trace.row.b P.take.trace.row.bp P.take.trace.row.t
        P.take_isTake.2
      change 4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData P.take.side P.take.odd).keyOf
          P.take.trace.state
      simpa only [P.take.trace.source_eq] using hk

/-- Actual SELECT material in an undecoded receiver agrees with its prescribed final-binder list. -/
theorem prefixAgreement_sf : PrefixAgreement code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
    occurrence actual choice hreg hactual hnotTake prescribed hprescribed hpos
  have hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) :=
    sfPlanExists st placements run raw ancestry materials child c hclaim hsel hund
  let P := Classical.choice hp
  have hr : prescribed ∈ rolesThroughTake P.take := by
    simpa only [S_f,dif_pos hp] using hprescribed
  have hplanned := rolesThroughTake_scriptRole P prescribed hr
  have hcol := (Tile.Construction.Select.PrefixGeometry.anchored_position_eq c actual prescribed
    hactual hplanned hpos).1
  obtain ⟨ea,pa,za⟩ := Tile.Construction.Select.PrefixPlain.station_prefix_events_false
    ancestry materials c hund occurrence actual choice hreg hactual
  obtain ⟨eb,pb,zb⟩ := planned_role_events_false P prescribed hr
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.selectWord.bits P.p P.s :=
    Tile.Construction.Prefix.q6Run_head_encodes code hcode _ c.original.bits P.p P.s P.hEnc
  have hstate := (anchored_plain_controls c hEnc actual prescribed hactual hplanned
    hcol pa pb za zb).2
  have hsource : actual.trace.row.s = prescribed.trace.row.s :=
    actual.trace.source_eq.trans (hstate.trans prescribed.trace.source_eq.symm)
  by_cases hnamed : namedTakeB actual.trace.row.s actual.trace.row.b
      actual.trace.row.bp actual.trace.row.t = true
  · obtain ⟨-, -, -, -, hb0, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _
      _ hnamed
    have hslot := Tile.Construction.Select.PrefixPlain.station_named_preSA ancestry materials c hund
      occurrence actual choice hreg hactual hnamed
    exact Tile.Construction.Select.PrefixGeometry.preSA_tile_eq c actual prescribed hactual hplanned
      hpos hsource hb0 hslot
  · have hfalse : namedTakeB actual.trace.row.s actual.trace.row.b
        actual.trace.row.bp actual.trace.row.t = false := Bool.eq_false_iff.mpr hnamed
    obtain ⟨hle,hprior,hcurrent,hkey⟩ := planned_role_facts P prescribed hr
    by_cases hbefore : prescribed.column.val < P.take.column.val
    · have hrow := anchored_plain_rows_eq c hEnc actual prescribed hactual hplanned hcol
        pa pb za zb hkey hfalse (hprior hbefore)
      exact Tile.Construction.Select.PrefixGeometry.sameRow_tile_eq c actual prescribed hactual
          hplanned hpos hrow
    · have heq : prescribed.column.val = P.take.column.val :=
        le_antisymm hle (Nat.le_of_not_gt hbefore)
      have hrow := hcurrent heq
      have hsourceTake : actual.trace.row.s = P.take.trace.state :=
        hsource.trans ((congrArg Tile.Construction.Select.Select.Row.s hrow).trans
            P.take.trace.source_eq)
      obtain ⟨-, -, -, -, hread, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _
          _ _ _ P.take_isTake.2
      have hreadActual : actual.trace.row.b = false :=
        (anchored_read_eq c actual prescribed hactual hplanned hcol).trans
          ((congrArg Tile.Construction.Select.Select.Row.b hrow).trans hread)
      have hside : actual.side = P.take.side := hactual.2.1.trans P.take_role.2.1.symm
      have hodd : actual.odd = P.take.odd := hactual.2.2.1.trans P.take_role.2.2.1.symm
      have hmem : actual.trace.row ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          P.take.side P.take.odd).rows := by
        have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData actual.side actual.odd =
            Tile.Construction.Passes.Out.OutgoingSource.cbpData P.take.side P.take.odd := by
                rw [hside,hodd]
        exact Eq.mp (congrArg (fun D : Tile.Construction.Select.Select.Data => actual.trace.row ∈
            D.rows) hD)
          actual.trace.row_mem
      have hforced := P.take_all_named actual.trace.row hmem hsourceTake hreadActual
      exact (hnamed hforced).elim

/-- The six prospective-script residuals yield the CaseEntry producer for the intended system. -/
theorem caseEntry (h1 : code.temperature = 1) : Tile.Construction.Progress.FiniteEnvelope.CaseEntry
    code hcode hseed := by
  let enc := Tile.Construction.Transport.SenderPrime.cdInputEncoded
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
  have envelope := Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
  exact Tile.Construction.Progress.CaseEntry.caseEntry_of h1 envelope
      Tile.Construction.Select.Cube.selectCube
    (Tile.Construction.Return.Take.noPostSelectBeforeDecode_of_encoded enc)
    (Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded code hcode enc)
    (S_f (hcode := hcode) (hseed := hseed)) entryScript_sf scriptForcesDecode_sf
    entryRootPresent_sf (Tile.Construction.Select.OwnClearance.ownReceiverClear _ S_f_scriptRole)
    losingIntakeSelectClear_sf prefixAgreement_sf

#print axioms prefixAgreement_sf
#print axioms caseEntry

end
end Tile.Construction.Progress.CaseEntrySfClosed
