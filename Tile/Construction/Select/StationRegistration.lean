/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.PrefixEffect
import Tile.Construction.Head.EvenOutRegistration
import Tile.Construction.Select.GuideOccupied
import Tile.Construction.Select.TraceProved
import Tile.Construction.Tower.SelectInput
import Tile.Construction.Select.EdgeRebase

/-! Original SELECT station-parent registration, including pending choice aliases,
next columns and the actual final keyed head. Activity comes from the original
encoded word in the strict-past Tower; no future completion is assumed. -/
set_option autoImplicit false

namespace Tile.Construction.Select.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.WordTrace Tile.Construction.Select.PrefixEffect
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.Ancestry

/-- Every proper prefix of an encoded SELECT word ends in an active
state of the original even table. The output list is arbitrary and retained. -/
private theorem even_output_prefix_active (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (side : Fin 4)
    {W : Nat} {v out : List Bool} {p k t : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    (hpath : OutputPath (Tile.Construction.Family.Select.evenData side) 3 (v.take k) out t)
    (hk : k < v.length) :
    4 ≤ (Tile.Construction.Family.Select.evenData side).keyOf t := by
  obtain ⟨_, dig, cb, probe, hfr, _, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p, s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  obtain ⟨hph, _⟩ := render_phRun cc hfr (selInMarks (p, s)) rfl
  have hT := Tile.Construction.Select.TraceProved.selTraceFact_tab side
  have hop := hpath.erase
  rw [← tab_data side] at hop ⊢
  cases k with
  | zero =>
    simp only [List.take_zero] at hop
    have ht := optPath_nil_eq hop
    rw [ht, ← tab_start side]
    exact hT.start
  | succ k =>
    by_contra hn
    have hlive : (Tile.Construction.Labels.SelExhaustion.tab side).base.data.keyOf t < 4 := by
      omega
    rw [hv', List.take_succ_cons] at hop
    cases hop with
    | cons _ _ _ _ r hr hs hb hk0 hrest =>
      obtain ⟨x, hx, hx0, hxt⟩ := hT.header r.t
        (OptPath.cons _ _ _ _ r hr (by rw [hs, tab_start side]) hb
          (by rw [tab_start side]; exact hk0) (OptPath.nil _))
      have hpre : ((body ++ [Sym.E]).flatMap encF).take k <+:
          (body ++ [Sym.E]).flatMap encF := List.take_prefix _ _
      have heq := trace_body hT body x hx (rowF_sel cc (p, s))
        (by rw [hx0]; exact hph) _ t hpre
        (by rw [hxt]; exact hrest) hlive
      have hlen := congrArg List.length heq
      rw [List.length_take] at hlen
      rw [hv', List.length_cons] at hk
      omega

/-- The exact original prospective row extends the path at every column.
Its target is active whenever the extended input is still a proper prefix. -/
private theorem cbp_column_prefix_active
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (side : Fin 4)
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {odd : Bool} {column : Fin v.length}
    (tr : CbpColumn side odd 3 v column) (heven : odd = false) :
    4 ≤ (cbpData side odd).keyOf tr.state ∧
      OutputPath (cbpData side odd) 3 (v.take (column.val + 1))
        (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t ∧
      (column.val + 1 < v.length →
        4 ≤ (cbpData side odd).keyOf tr.row.t) := by
  subst odd
  have hcurrent : 4 ≤ (cbpData side false).keyOf tr.state :=
    even_output_prefix_active code hcode side hEnc tr.path column.isLt
  have hstep :
      OutputPath (cbpData side false) tr.state
        [tr.row.b] [tr.row.bp] tr.row.t :=
    .cons tr.state tr.row.b [] [] tr.row.t tr.row
      tr.row_mem tr.source_eq rfl hcurrent (.nil tr.row.t)
  have hext :
      OutputPath (cbpData side false) 3 (v.take (column.val + 1))
        (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t := by
    rw [List.take_add_one, List.getElem?_eq_getElem column.isLt,
      Option.toList_some, ← tr.read_eq]
    exact tr.path.append hstep
  exact ⟨hcurrent, hext, fun hnext =>
    even_output_prefix_active code hcode side hEnc hext hnext⟩

section Tower

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Original registered SELECT data below the Tower height.
Both encoding and parity are discharged from that genuine finite prefix. -/
private theorem tower_select_station_prefix_active
    (raw : RawSkeleton history) (n : Nat) (T : Tower raw n)
    (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hs : (T.1 p hp).source = .selectStation role choice) :
    role.odd = false ∧
      4 ≤ (cbpData role.side role.odd).keyOf role.trace.state ∧
      OutputPath (cbpData role.side role.odd) 3
        (role.word.bits.take (role.column.val + 1))
        (role.trace.writtenPrefix ++ [role.trace.row.bp])
        role.trace.row.t ∧
      (role.column.val + 1 < role.word.bits.length →
        4 ≤ (cbpData role.side role.odd).keyOf role.trace.row.t) := by
  have hreg :
      ((ancT raw n T).registration ((K raw n).occ p hp)).source =
        .selectStation role choice := by
    rw [ancT_source,
      reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  obtain ⟨src, context, index, hlt, hsrc,
      hw, hside, heven, hframe⟩ :=
    Tile.Construction.Select.Input.select_station_input (ancT raw n T)
      ((K raw n).occ p hp) role choice hreg
  obtain ⟨a, s, hEnc⟩ :=
    Tile.Construction.Tower.SelectInput.select_station_encodes
      raw n T p hp role choice hs
  exact ⟨heven,
    cbp_column_prefix_active code hcode role.side hEnc role.trace heven⟩

/-- The same producer in the original SourceRegistration consumer's
prevOf context. No encoding or parity premise is added. -/
private theorem raw_select_station_prefix_active
    (raw : RawSkeleton history) (n : Nat) (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hs :
      (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
        .selectStation role choice) :
    role.odd = false ∧
      4 ≤ (cbpData role.side role.odd).keyOf role.trace.state ∧
      OutputPath (cbpData role.side role.odd) 3
        (role.word.bits.take (role.column.val + 1))
        (role.trace.writtenPrefix ++ [role.trace.row.bp])
        role.trace.row.t ∧
      (role.column.val + 1 < role.word.bits.length →
        4 ≤ (cbpData role.side role.odd).keyOf role.trace.row.t) := by
  exact tower_select_station_prefix_active
    raw n T p (hc ▸ hp) role choice hs

end Tower


open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Choice
open Tile.Construction.Select.Select.Data (occList readGuard exitGuard)
open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Head.EvenCbpRegistration (even_data station frame_nbr frame_direction
    contact_numeric)
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- This is the first choice ordinal, not a property of all plain slots. -/
private def cut (b : Bool) : Nat := if b then 5 else 8

/-- Only the original short pre-choice prefixes are compared. -/
private theorem prefix_shapes (side : Fin 4) (b bp bp' : Bool) :
    ((tab side).base.data.slots b bp).take (cut b) =
      ((tab side).base.data.slots b bp').take (cut b) := by
  fin_cases side <;> cases b <;> cases bp <;> cases bp' <;> rfl

private theorem prefix_closed (side : Fin 4) (b bp : Bool) :
    (((tab side).base.data.slots b bp).take (cut b)).all
      (fun x => Data.closedB x.2.1 [Sel.s] && decide (x.2.2 = Mode.plain)) = true := by
  fin_cases side <;> cases b <;> cases bp <;> rfl

private theorem choice_at (side : Fin 4) (b bp : Bool) :
    (((tab side).base.data.slots b bp)[cut b]?).map (fun x => x.2.2) = some Mode.choice := by
  fin_cases side <;> cases b <;> cases bp <;> rfl

private theorem choice_cut (side : Fin 4) (b bp : Bool) (i : Nat) :
    ((((tab side).base.data.slots b bp).take (i+1)).any Tile.Construction.Tower.ChoiceCut.isChoice =
        true) ↔
      cut b ≤ i := by
  constructor
  · intro hit
    by_contra hn
    have hi : i+1 ≤ cut b := by omega
    obtain ⟨x,hx,hchoice⟩ := List.any_eq_true.mp hit
    have mem : x ∈ (((tab side).base.data.slots b bp).take (cut b)) :=
      List.mem_of_mem_take (by
        rw [List.take_take,Nat.min_eq_left hi]
        exact hx)
    have h := List.all_eq_true.mp (prefix_closed side b bp) x mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have bad : Mode.plain=Mode.choice := h.2 ▸ (of_decide_eq_true hchoice : x.2.2=Mode.choice)
    cases bad
  · intro hi
    obtain ⟨x,hx,hmode⟩ : ∃ x,
        ((tab side).base.data.slots b bp)[cut b]? = some x ∧ x.2.2 = Mode.choice := by
      have h := choice_at side b bp
      cases eq : ((tab side).base.data.slots b bp)[cut b]? with
      | none => simp only [eq,Option.map_none] at h; cases h
      | some x => exact ⟨x,rfl,Option.some.inj (by simpa [eq] using h)⟩
    apply List.any_eq_true.mpr
    refine ⟨x,List.mem_of_getElem? (i := cut b) ?_,?_⟩
    · rw [List.getElem?_take_of_lt (by omega)]
      exact hx
    · simp only [Tile.Construction.Tower.ChoiceCut.isChoice,hmode,decide_true]

private theorem prefix_tiles (side : Fin 4) (r r' : Row) (read : r.b = r'.b)
    (source : r.s = r'.s) (i : Nat) (hi : i ≤ cut r.b) :
    ((station (tab side).base.data r).take i) =
      ((station (tab side).base.data r').take i) := by
  let D := (tab side).base.data
  have shapes : (D.slots r.b r.bp).take i = (D.slots r'.b r'.bp).take i := by
    have h := congrArg (List.take i) (prefix_shapes side r.b r.bp r'.bp)
    simp only [List.take_take,Nat.min_eq_left hi] at h
    simpa only [read] using h
  simp only [station,← List.map_take]
  rw [← shapes]
  apply List.map_congr_left
  intro x hx
  have hx' : x ∈ (D.slots r.b r.bp).take (cut r.b) := by
    apply List.mem_of_mem_take
    rw [List.take_take,Nat.min_eq_left hi]
    exact hx
  have hc := List.all_eq_true.mp (prefix_closed side r.b r.bp) x hx'
  simp only [Bool.and_eq_true] at hc
  have closed := hc.1
  apply congrArg (fun t : PTile => (x.1,t))
  symm
  apply D.closedB_sound x.2.1 [Sel.s] closed r r'
  simp only [List.map_cons,List.map_nil,evalSel,source]

/-- The general declared-alternative route, without singleton options. -/
private def entries (side : Fin 4) (r : Row) (a : Bool) : List (Entry 3 Label) :=
  let D := (tab side).base.data
  (D.slots r.b r.bp).map (D.slotEntry r (D.altOf r.s r.b a)) ++
    [(D.exitMove false (pos 31 1 0) r,none)]

private theorem entries_route (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows) (a : Bool)
    (ha : (tab side).base.data.rowOf r.s r.b a = r) :
    RouteOKC (srcSys (tab side)) (selIndex (srcSys (tab side)))
      (occList r.b false).toFinset (entries side r a) := by
  let s : Fin (tab side).base.data.n := ⟨r.s,(((tab side).base.data.mem_rows r).mp hr).1⟩
  have h := (srcSys_obligations (tab side)).route s (r.b,a) false (by simp)
  dsimp only [s] at h
  have bp := congrArg Row.bp ha
  change ((tab side).base.data.pick r.s r.b a).1 = r.bp at bp
  simpa only [Data.driver,ha,bp,entries,Data.carried_union_parent] using h

private theorem entries_get (side : Fin 4) (r : Row) (a : Bool) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots r.b r.bp)[j]?=some x) :
    (entries side r a)[j]?=some ((tab side).base.data.slotEntry r
      ((tab side).base.data.altOf r.s r.b a) x) := by
  have bound := (List.getElem?_eq_some_iff.mp hx).1
  dsimp only [entries]
  rw [List.getElem?_append_left (by simpa only [List.length_map] using bound),List.getElem?_map,hx]
  rfl

private theorem entries_end (side : Fin 4) (r : Row) (a : Bool) :
    (entries side r a)[((tab side).base.data.slots r.b r.bp).length]?=
      some ((tab side).base.data.exitMove false (pos 31 1 0) r,none) := by
  dsimp only [entries]
  rw [List.getElem?_append_right (by simp only [List.length_map]; omega)]
  simp only [List.length_map,Nat.sub_self,List.getElem?_cons_zero]

private theorem entries_at {S : System 3 Label} {ix : PortIndex 3 Label}
    (l : List (Entry 3 Label)) (occ : Finset (Position 3))
    (h : RouteOKC S ix occ l) (i : Nat) (hi : i+1 < l.length) :
    ∃ out, LocalStepC S ix (occ ∪ ((l.take i).map (fun x => x.1.1)).toFinset)
      (l[i]'(by omega)).1 out (l[i+1]'hi) := by
  induction l generalizing occ i with
  | nil => simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => simp at hi
    | cons y ys =>
      obtain ⟨step,rest⟩ := h
      cases i with
      | zero => simpa using step
      | succ i =>
        have ht : i+1 < (y::ys).length := by simp only [List.length_cons] at hi ⊢; omega
        obtain ⟨out,ho⟩ := ih (insert x.1.1 occ) rest i ht
        refine ⟨out,?_⟩
        have eq : insert x.1.1 occ ∪ (((y::ys).take i).map (fun a => a.1.1)).toFinset =
            occ ∪ (((x::y::ys).take (i+1)).map (fun a => a.1.1)).toFinset := by
          ext p
          simp [List.take_succ_cons,or_assoc,or_left_comm,or_comm]
        simpa only [List.getElem_cons_succ,eq] using ho

private def placed (r : SelectStationRole) (m : PhysicalMove 3 Label) :
    PhysicalMove 3 String :=
  (r.frame.place (Position.translate
    (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) m.1),
    renderSelect r.side r.odd m.2)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

private theorem strip_mem (r : SelectStationRole) (ch : Option EntryRef) (need : Need)
    (mem : need ∈ strip r.word r.frame) :
    need.position ∈ (AuthSource.selectStation r ch : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage,Option.elim_some,needs]
  exact List.mem_map.mpr ⟨need,mem,rfl⟩

private theorem station_last (r : SelectStationRole)
    (last : r.slot.val+1 = ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length) :
    r.localPosition = Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos 31 1 0) := by
  have hl := Tile.Construction.Tower.PredCell.cbp_last_slot r.side r.odd r.trace.row.b
      r.trace.row.bp
  have hx := Tile.Construction.Tower.PredCell.cell_of_last hl r.slot.val last
  simp only [SelectStationRole.localPosition,SelectStationRole.station,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,List.get_eq_getElem,
        hx]
  rfl

private theorem producer_occupied (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c) (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source = .selectStation r ch)
    (free : (history.placement c).position ∉ (AuthSource.selectStation r ch :
        AuthSource code hcode hseed).Blk)
    (atCell : (history.placement c).position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos (-1) 1 0))) : False := by
  by_cases first : r.column.val = 0
  · apply free
    have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) r ch
      ⟨.parent,r.frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ (by simp [strip])
    rw [first,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero] at atCell
    rw [atCell]
    simpa only [Position.translate,zero_add,Tile.Construction.Passes.Cbp.StationLinks.tpos] using hm
  · obtain ⟨last,choice,reg,word,side,odd,frame,column,hlast⟩ :=
      Tile.Construction.Select.GuideOccupied.station_anc T (history.rank p) p (hc ▸ hp) rfl r ch
        registered (r.column.val-1) (by omega)
    obtain ⟨g,hg,hsrc⟩ := reg
    have node := (T.1 g hg).node_eq
    rw [hsrc] at node
    have lastpos : last.position = last.frame.place (Position.translate
        (cbpStationOrigin last.side last.odd last.word.bits.length last.column.val)
            (pos 31 1 0)) := by
      change last.frame.place last.localPosition = _
      rw [station_last last hlast]
    apply Tile.Construction.Select.ReturnRegistration.not_earlier_cell c g (by omega)
    have hpos : (history.placement g).position=last.position := (congrArg Prod.fst node).symm
    rw [lastpos] at hpos
    simp only [word,side,odd,frame,column,atCell] at hpos
    have step := Tile.Construction.Tower.PredCell.cbp_next_column_cell r.side r.odd
        r.word.bits.length
      (r.column.val-1) (by have := r.column.isLt; omega)
    have geometry : r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length (r.column.val-1)) (pos 31 1 0)) =
        r.frame.place (Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos (-1) 1 0)) := by
      apply congrArg r.frame.place
      simpa only [show r.column.val-1+1 = r.column.val from by omega,
        Tile.Construction.Passes.Cbp.StationLinks.tpos] using step
    exact hpos.trans (geometry.trans atCell.symm)


private theorem read_occupied (r : SelectStationRole) (ch : Option EntryRef) :
    r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (readGuard r.trace.row.b)) ∈
      (AuthSource.selectStation r ch : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.read r.column.val (r.word.bits.get r.column),r.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          r.word.bits.length r.column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (r.word.bits.get r.column)))⟩ : Need) ∈
            strip r.word r.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨r.column,List.mem_finRange r.column,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed) r ch _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,r.trace.read_eq]
  rfl

private theorem exit_occupied (r : SelectStationRole) (ch : Option EntryRef) :
    r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (exitGuard (decide (r.column.val+1=r.word.bits.length)))) ∈
      (AuthSource.selectStation r ch : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.exit r.column.val (decide (r.column.val+1=r.word.bits.length)),r.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          r.word.bits.length r.column.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (r.column.val+1=r.word.bits.length))))⟩ : Need) ∈ strip r.word r.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨r.column,List.mem_finRange r.column,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed) r ch _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  rfl

private theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source = .selectStation r ch) (even : r.odd = false)
    (free : (history.placement c).position ∉ (AuthSource.selectStation r ch :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (notReset : q ≠ pos 31 2 0)
    (occupied : q ∈ (occList r.trace.row.b false).toFinset ∪
      (((station (tab r.side).base.data r.trace.row).take r.slot.val).map Prod.fst).toFinset)
    (atCell : (history.placement c).position = r.frame.place
      (Position.translate (cbpStationOrigin r.side false r.word.bits.length r.column.val) q)) :
          False := by
  rcases Finset.mem_union.mp occupied with hcut | hprior
  · simp only [occList,exitGuard,ite_false,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
      or_false] at hcut
    rcases hcut with rfl | rfl | eq
    · exact producer_occupied T c hc p hp r ch registered free (by simpa only [even] using atCell)
    · apply free
      rw [atCell]
      simpa only [even] using read_occupied (code := code) (hcode := hcode) (hseed := hseed) r ch
    · exact notReset eq
  · apply free
    rw [atCell]
    unfold AuthSource.Blk
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    change _ ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst
    rw [Tile.Construction.Tower.BlockedOccupied.station_prior]
    simpa only [Tile.Construction.Tower.BlockedOccupied.selPre,station,← List.map_take,List.map_map,
      even,even_data,Function.comp_def] using
      List.mem_map.mpr (show ∃ m ∈ (station (tab r.side).base.data r.trace.row).take r.slot.val,
        r.frame.place (Position.translate (cbpStationOrigin r.side false r.word.bits.length
            r.column.val) m.1) =
          r.frame.place (Position.translate (cbpStationOrigin r.side false r.word.bits.length
              r.column.val) q) from
        let ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp hprior)
        ⟨m,hm,by rw [hq]⟩)

private theorem next_bound (r : SelectStationRole) (even : r.odd = false) (a : Bool) :
    r.slot.val+1 < (entries r.side r.trace.row a).length := by
  have bound := r.slot.isLt
  simp only [even,even_data] at bound
  simp only [entries,List.length_append,List.length_map,List.length_singleton]
  omega

private def nextEntry (r : SelectStationRole) (even : r.odd = false) (a : Bool) : Entry 3 Label :=
  (entries r.side r.trace.row a)[r.slot.val+1]'(next_bound r even a)

private theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source = .selectStation r ch) (even : r.odd = false) :
    (∃ key : Tile.Construction.Family.SelectKeyedRoute.Key,
      r.column.val+1=r.word.bits.length ∧
      r.slot.val+1=((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length ∧
      (cbpData r.side r.odd).keyOf
          r.trace.row.t=Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId key ∧
      (history.placement c).position=r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos 31 2 0)) ∧
      (history.placement c).tile=renderSelect r.side r.odd
        ((cbpData r.side r.odd).head (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId
            key))) ∨
    (∃ a : Bool, (tab r.side).base.data.rowOf r.trace.row.s r.trace.row.b a=r.trace.row ∧
      ∃ (out : Direction 3) (v : PTile), v ∈ (nextEntry r even a).tiles ∧
      (history.placement c).position=(placed r (nextEntry r even a).1).1 ∧
      (history.placement c).tile=renderSelect r.side r.odd v) := by
  let D := (tab r.side).base.data
  let xs := D.slots r.trace.row.b r.trace.row.bp
  let O := cbpStationOrigin r.side false r.word.bits.length r.column.val
  have bound : r.slot.val < xs.length := by simpa only [even,even_data] using r.slot.isLt
  let x := xs[r.slot.val]'bound
  have hx : xs[r.slot.val]?=some x := List.getElem?_eq_getElem bound
  have current : (r.position,r.tile) = placed r (x.1,D.tile x.2.1 r.trace.row) := by
    simp only [SelectStationRole.position,SelectStationRole.localPosition,SelectStationRole.tile,
      SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
      Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,List.get_eq_getElem,
          placed,even,even_data]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr r.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile _ _
      at bond
  have hr : r.trace.row ∈ D.rows := by simpa only [even,even_data] using r.trace.row_mem
  rw [show r.tile=renderSelect r.side false (D.tile x.2.1 r.trace.row) from
    (congrArg Prod.snd current).trans (by simp only [placed,even])] at bond
  obtain ⟨e,he,recv⟩ := contact_numeric r.side r.trace.row hr r.slot.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : r.frame.direction e=(raw.parent c).direction.opposite := by
    rw [frame_direction r.side r.frame r.frame_eq]
    exact he.symm
  have native : (history.placement c).position=r.frame.place
      (Position.translate O (nbr x.1 e)) := by
    have cp : r.position=r.frame.place (Position.translate O x.1) :=
      (congrArg Prod.fst current).trans (by simp only [placed,even]; rfl)
    rw [position,cp,← dir,frame_nbr]
  rcases recv with ⟨first,rfl⟩ | ⟨v,hv,other⟩
  · have head := (tab r.side).base.wf.head r.trace.row.b r.trace.row.bp
    rw [List.head?_eq_getElem?] at head
    rw [first] at hx
    have eq : x=(pos (-1) 1 1,D.luKind,Mode.plain) :=
      (Option.some.inj (head.symm.trans hx)).symm
    have prod : nbr x.1 zm=pos (-1) 1 0 := by
      rw [eq]
      change nbr (pos (-1) 1 1) zm=pos (-1) 1 0
      decide
    exact (producer_occupied T c hc p hp r ch registered free
      (by simpa only [prod,O,even] using native)).elim
  · by_cases reset : nbr x.1 e=pos 31 2 0
    · left
      obtain ⟨_,face,_⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
      rw [he,render_face] at face
      obtain ⟨l,hl,_⟩ := Option.map_eq_some_iff.mp face
      obtain ⟨last,ed,key,keyEq,whole⟩ := Tile.Construction.Head.EvenOutRegistration.reset_receiver
        r.side r.trace.row hr r.slot.val x hx e l hl v hv reset
      have colLast : r.column.val+1=r.word.bits.length := by
        by_contra hn
        apply free
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed) r ch
        simpa only [even,native,reset,O,exitGuard,hn,decide_false,Bool.false_eq_true,ite_false]
            using block
      refine ⟨key,colLast,?_,?_,?_,?_⟩
      · simpa only [even,even_data] using last
      · cases key <;> simpa only
                          [even,even_data,
          Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId,
          Tile.Construction.Orientation.SelectExtras.keyCode] using keyEq
      · simpa only [even,O,reset] using native
      · rw [other,whole,even,even_data]
        congr 1
        have hh : ∀ side : Fin 4, ∀ k : Tile.Construction.Family.SelectKeyedRoute.Key,
            Tile.Construction.Orientation.SelectExtras.sourceHead k=(tab side).base.data.head
              (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId k) := by
          intro side k
          fin_cases side <;> cases k <;> rfl
        exact hh r.side key
    · right
      obtain ⟨a,ha⟩ := Tile.Construction.Orientation.SelectOccurrence.rowOf_exists D
          (tab r.side).base.wf r.trace.row hr
      have cert := entries_route r.side r.trace.row hr a ha
      obtain ⟨out,step⟩ := entries_at (entries r.side r.trace.row a) _ cert r.slot.val
          (next_bound r even a)
      have cur : ((entries r.side r.trace.row a)[r.slot.val]'(by
          have := next_bound r even a; omega)).1 =
          (x.1,D.tile x.2.1 r.trace.row) := by
        have opt := entries_get r.side r.trace.row a r.slot.val x hx
        have boundE : r.slot.val<(entries r.side r.trace.row a).length := by
          have := next_bound r even a
          omega
        have eq := Option.some.inj ((List.getElem?_eq_getElem boundE).symm.trans opt)
        exact congrArg Prod.fst eq
      rw [cur] at step
      have incoming : v ∈ indexedIncoming (srcSys (tab r.side)) (selIndex (srcSys (tab r.side)))
          (D.tile x.2.1 r.trace.row) e := by
        rw [exactAt_selIndex (srcSys (tab r.side)) rfl _ e]
        exact hv
      have forced : e=out := by
        by_contra neq
        rcases step.other e neq with occupied | empty
        · apply occupied_excluded T c hc p hp r ch registered even free (nbr x.1 e) reset _ native
          have eq : ((entries r.side r.trace.row a).take r.slot.val).map (fun x => x.1.1) =
              ((station D r.trace.row).take r.slot.val).map Prod.fst := by
            unfold entries
            rw [List.take_append_of_le_length (by simpa only [List.length_map] using Nat.le_of_lt
                                                    bound)]
            simp only [station,← List.map_take,List.map_map]
            dsimp only [Data.slotEntry,Function.comp_def]
          simpa only [eq] using occupied
        · rw [empty] at incoming
          exact Finset.notMem_empty _ incoming
      subst e
      refine ⟨a,ha,out,v,?_,?_,?_⟩
      · exact step.receivers ▸ incoming
      · simpa only [nextEntry,placed,even,O,Prod.fst,step.position] using native
      · simpa only [even] using other

private theorem choice_index (side : Fin 4) (b bp : Bool) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots b bp)[j]? = some x) (hm : x.2.2=Mode.choice) : j=cut b := by
  have all : (((tab side).base.data.slots b bp).zipIdx).all
      (fun z => !(decide (z.1.2.2=Mode.choice)) || decide (z.2=cut b)) = true := by
    fin_cases side <;> cases b <;> cases bp <;> rfl
  have h := List.all_eq_true.mp all (x,j) (List.mem_zipIdx_iff_getElem?.mpr hx)
  simpa only [hm,decide_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

private def roleAt (r : SelectStationRole) (row : Row)
    (hr : row ∈ (cbpData r.side r.odd).rows) (hs : row.s=r.trace.row.s) (hb : row.b=r.trace.row.b)
    (j : Nat) (hj : j<((cbpData r.side r.odd).slots row.b row.bp).length) : SelectStationRole where
  word := r.word
  side := r.side
  odd := r.odd
  column := r.column
  trace := ⟨r.trace.writtenPrefix,r.trace.state,r.trace.path,row,hr,
    hs.trans r.trace.source_eq,hb.trans r.trace.read_eq⟩
  slot := ⟨j,hj⟩
  frame := r.frame
  frame_eq := r.frame_eq

private theorem roleAt_seen (r : SelectStationRole) (even : r.odd=false) (row : Row)
    (hr : row ∈ (cbpData r.side r.odd).rows) (hs : row.s=r.trace.row.s) (hb : row.b=r.trace.row.b)
    (hj : r.slot.val+1<((cbpData r.side r.odd).slots row.b row.bp).length)
    (observed : r.trace.row=row ∨ r.slot.val+1≤cut r.trace.row.b) :
    r.sourcePrefix = (roleAt r row hr hs hb (r.slot.val+1) hj).sourcePrefix.take
        (r.slot.val+1) := by
  rcases observed with eq | short
  · exact Tile.Construction.Select.EdgeRebase.serial_sourcePrefix r _ rfl rfl rfl rfl rfl eq rfl
  · have h := congrArg (List.map (placed r)) (prefix_tiles r.side r.trace.row row hb.symm hs.symm _
      short)
    simpa only [station,← List.map_take,List.map_map,placed,roleAt,
      SelectStationRole.sourcePrefix,List.take_take,Nat.min_eq_left (Nat.le_succ _),even,even_data,
      Function.comp_def,renderSelect] using h

private theorem station_choice (r : SelectStationRole) (even : r.odd=false) (ch : Option EntryRef)
    (c p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (before : r.ChoiceBinding history p ch) (row : Row)
    (hr : row ∈ (cbpData r.side r.odd).rows) (hs : row.s=r.trace.row.s) (hb : row.b=r.trace.row.b)
    (hj : r.slot.val+1<((cbpData r.side r.odd).slots row.b row.bp).length)
    (fixed : row=r.trace.row ∨ ch=none ∧ r.slot.val+1=cut r.trace.row.b)
    (node : ((roleAt r row hr hs hb (r.slot.val+1) hj).position,
      (roleAt r row hr hs hb (r.slot.val+1) hj).tile)=
      ((history.placement c).position,(history.placement c).tile)) :
    ∃ ch', (roleAt r row hr hs hb (r.slot.val+1) hj).ChoiceBinding history c ch' ∧
      SelectChoiceStep ch ch' (.birth (history.rank c)) false ∧
      SelectStationEdge r (roleAt r row hr hs hb (r.slot.val+1) hj) := by
  let after := roleAt r row hr hs hb (r.slot.val+1) hj
  have seen : r.sourcePrefix=after.sourcePrefix.take (r.slot.val+1) :=
    roleAt_seen r even row hr hs hb hj (by
      rcases fixed with eq | ⟨_,hc⟩
      · exact Or.inl eq.symm
      · exact Or.inr (Nat.le_of_eq hc))
  have edge : SelectStationEdge r after := by
    rcases fixed with eq | ⟨none,hcut⟩
    · exact .serial r after rfl rfl rfl rfl rfl eq.symm rfl rfl rfl
    · apply SelectStationEdge.pending r after
      · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,seen⟩
        exact (by simpa only [none,SelectStationRole.ChoiceBinding] using before)
      · rfl
  cases old : ch with
  | some ref =>
    have eq : row=r.trace.row := by
      rcases fixed with eq | ⟨hn,_⟩
      · exact eq
      · simp [old] at hn
    obtain ⟨i,hi,mode,bind,past⟩ := (by simpa only [old,SelectStationRole.ChoiceBinding] using
                                            before)
    refine ⟨some ref,?_,?_,edge⟩
    · change ∃ i : Fin ((cbpData r.side r.odd).slots row.b row.bp).length, i.val ≤ r.slot.val+1 ∧ _
      subst row
      refine ⟨i,by omega,mode,bind,?_⟩
      rcases past with h | eq
      · cases ref <;> first | exact Or.inl trivial | exact Or.inl (lt_trans h hp)
      · left
        rw [eq]
        exact hp
    · simp [SelectChoiceStep,old]
  | none =>
    have miss : r.choiceReached=false := by
        simpa only [old,SelectStationRole.ChoiceBinding] using before
    by_cases hit : after.choiceReached=true
    · have cutBefore : r.slot.val < cut r.trace.row.b := by
        have not : ¬cut r.trace.row.b≤r.slot.val := by
          intro h
          have hc := (choice_cut r.side r.trace.row.b r.trace.row.bp r.slot.val).mpr h
          change (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).take
            (r.slot.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice=false at miss
          have miss' : (((tab r.side).base.data.slots r.trace.row.b r.trace.row.bp).take
              (r.slot.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice=false := by
            simpa only [even,even_data] using miss
          rw [hc] at miss'
          cases miss'
        omega
      have cutAfter : cut row.b≤r.slot.val+1 := by
        apply (choice_cut r.side row.b row.bp (r.slot.val+1)).mp
        change (((tab r.side).base.data.slots row.b row.bp).take (r.slot.val+1+1)).any
          (fun slot : Slot => decide (slot.2.2=Mode.choice))=true
        simpa only [after,roleAt,SelectStationRole.choiceReached,even,even_data,
            Tile.Construction.Tower.ChoiceCut.isChoice] using hit
      have index : r.slot.val+1=cut row.b := by rw [hb] at cutAfter ⊢; omega
      have mode : (((cbpData r.side r.odd).slots row.b row.bp).get
          ⟨r.slot.val+1,hj⟩).2.2=Mode.choice := by
        have h := choice_at r.side row.b row.bp
        have hj' : r.slot.val+1<((tab r.side).base.data.slots row.b row.bp).length := by
          simpa only [even,even_data] using hj
        have eq := List.getElem?_eq_getElem hj'
        rw [← index,eq,Option.map_some,Option.some.injEq] at h
        simpa only [even,even_data,List.get_eq_getElem] using h
      refine ⟨some (.birth (history.rank c)),?_,?_,edge⟩
      · change ∃ i : Fin ((cbpData r.side r.odd).slots row.b row.bp).length, i.val≤r.slot.val+1 ∧ _
        refine ⟨⟨r.slot.val+1,hj⟩,Nat.le_refl _,mode,?_,Or.inr rfl⟩
        change history.Binds (.birth (history.rank c)) after.position after.tile
        change history.lookup (history.rank c)=some (after.position,after.tile)
        rw [history.lookup_rank,node]
      · simp [SelectChoiceStep,old]
    · have hn : after.choiceReached=false := Bool.eq_false_of_not_eq_true hit
      refine ⟨none,hn,?_,edge⟩
      simp [SelectChoiceStep,old]

private theorem next_station (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c=n) (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (r : SelectStationRole) (ch : Option EntryRef) (even : r.odd=false)
    (before : r.ChoiceBinding history p ch)
    (a : Bool) (ha : (tab r.side).base.data.rowOf r.trace.row.s r.trace.row.b a=r.trace.row)
    (v : PTile) (member : v ∈ (nextEntry r even a).tiles)
    (next : r.slot.val+1<((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length)
    (position : (history.placement c).position=(placed r (nextEntry r even a).1).1)
    (tile : (history.placement c).tile=renderSelect r.side r.odd v) :
    ∃ after ch', SelectStationEdge r after ∧
      SelectChoiceStep ch ch' (.birth (history.rank c)) false ∧
      after.ChoiceBinding history c ch' ∧
      (after.position,after.tile)=((history.placement c).position,(history.placement c).tile) := by
  let D := (tab r.side).base.data
  have next' : r.slot.val+1<(D.slots r.trace.row.b r.trace.row.bp).length := by
    simpa only [even,even_data] using next
  let x := (D.slots r.trace.row.b r.trace.row.bp)[r.slot.val+1]'next'
  have hx : (D.slots r.trace.row.b r.trace.row.bp)[r.slot.val+1]?=some x :=
      List.getElem?_eq_getElem next'
  have entry : nextEntry r even a=D.slotEntry r.trace.row (D.altOf r.trace.row.s r.trace.row.b a)
      x := by
    have opt := entries_get r.side r.trace.row a (r.slot.val+1) x hx
    exact Option.some.inj ((List.getElem?_eq_getElem (next_bound r even a)).symm.trans opt)
  rw [entry] at position member
  have choices : v=D.tile x.2.1 r.trace.row ∨
      (x.2.2=Mode.choice ∧ ∃ alt, D.altOf r.trace.row.s r.trace.row.b a=some alt ∧ v=alt) := by
    simp only [Data.slotEntry,Entry.tiles] at member
    split_ifs at member with mode
    · cases eq : D.altOf r.trace.row.s r.trace.row.b a with
      | none => simp only [eq,Finset.mem_singleton] at member; exact Or.inl member
      | some alt =>
        simp only [eq,Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with eqv | eqv
        · exact Or.inl eqv
        · exact Or.inr ⟨mode,alt,rfl,eqv⟩
    · exact Or.inl (Finset.mem_singleton.mp member)
  rcases choices with eqv | ⟨mode,alt,altEq,eqv⟩
  · let after := roleAt r r.trace.row r.trace.row_mem rfl rfl (r.slot.val+1) next
    have node : (after.position,after.tile)=((history.placement c).position,
        (history.placement c).tile) := by
      apply Prod.ext
      · simpa only [after,roleAt,SelectStationRole.position,SelectStationRole.localPosition,
          SelectStationRole.station,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
          List.get_eq_getElem,even,even_data,placed,Data.slotEntry] using position.symm
      · rw [tile,eqv]
        simp only [after,roleAt,SelectStationRole.tile,SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
              List.get_eq_getElem,even,even_data]
        rfl
    obtain ⟨ch',bound,step,edge⟩ := station_choice r even ch c p hp before r.trace.row
        r.trace.row_mem
      rfl rfl next (Or.inl rfl) node
    exact ⟨after,ch',edge,step,bound,node⟩
  · let row := D.rowOf r.trace.row.s r.trace.row.b (!a)
    have rowMem : row ∈ D.rows := (tab r.side).base.wf.rowOf_mem r.trace.row.s
      ((D.mem_rows r.trace.row).mp (by simpa only [even,even_data] using r.trace.row_mem)).1
          r.trace.row.b (!a)
    have altTile : alt=D.tile (D.choiceKind r.trace.row.b row.bp) row := by
      dsimp only [Data.altOf] at altEq
      split_ifs at altEq with len
      · exact (Option.some.inj altEq).symm
    have idx : r.slot.val+1=cut r.trace.row.b := choice_index r.side _ _ _ x hx mode
    have rowIndex : cut r.trace.row.b < (D.slots row.b row.bp).length := by
      have h := choice_at r.side row.b row.bp
      cases eq : (D.slots row.b row.bp)[cut row.b]? with
      | none =>
          change Option.map (fun x : Slot => x.2.2) ((D.slots row.b row.bp)[cut row.b]?) = _ at h
          rw [eq] at h
          cases h
      | some y => exact (List.getElem?_eq_some_iff.mp eq).1
    have nb : r.slot.val+1<((cbpData r.side r.odd).slots row.b row.bp).length := by
      simpa only [even,even_data,idx,Data.rowOf,row] using rowIndex
    let after := roleAt r row (by simpa only [even,even_data] using rowMem) rfl rfl (r.slot.val+1)
        nb
    have firstChoice : ch=none := by
      cases old : ch with
      | none => rfl
      | some ref =>
        obtain ⟨i,hi,hm,-⟩ := (by simpa only [old,SelectStationRole.ChoiceBinding] using before)
        have hxi := List.getElem?_eq_getElem i.isLt
        have atChoice := choice_index r.side r.trace.row.b r.trace.row.bp i.val
          (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).get i)
          (by simpa only [even,even_data,List.get_eq_getElem] using hxi) hm
        omega
    have node : (after.position,after.tile)=((history.placement c).position,
        (history.placement c).tile) := by
      have yhead := (tab r.side).base.wf.choice row.b row.bp
      let y := (D.slots row.b row.bp)[r.slot.val+1]'(by simpa only [even,even_data] using nb)
      have hy : (D.slots row.b row.bp)[r.slot.val+1]?=some y :=
        List.getElem?_eq_getElem (by simpa only [even,even_data] using nb)
      have yMode : y.2.2=Mode.choice := by
        have h := choice_at r.side row.b row.bp
        have eqcut : cut row.b=r.slot.val+1 := idx.symm
        change Option.map (fun x : Slot => x.2.2) ((D.slots row.b row.bp)[cut row.b]?)=some
            Mode.choice at h
        rw [eqcut,hy,Option.map_some] at h
        exact Option.some.inj h
      have yKind : y.2.1=D.choiceKind row.b row.bp := by
        have h := List.all_eq_true.mp yhead y (List.mem_of_getElem? hy)
        simpa only [yMode,decide_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h
      have xy : x.1=y.1 := by
        have generic : ∀ (side : Fin 4) (b bp bp' : Bool),
            (((tab side).base.data.slots b bp)[cut b]?).map Prod.fst =
              (((tab side).base.data.slots b bp')[cut b]?).map Prod.fst := by
          intro side b bp bp'
          fin_cases side <;> cases b <;> cases bp <;> cases bp' <;> rfl
        have eq := generic r.side r.trace.row.b r.trace.row.bp row.bp
        change (((D.slots r.trace.row.b r.trace.row.bp)[cut r.trace.row.b]?).map Prod.fst)=
            (((D.slots row.b row.bp)[cut row.b]?).map Prod.fst) at eq
        rw [← idx,hx,show cut row.b=r.slot.val+1 from idx.symm,hy] at eq
        exact Option.some.inj eq
      apply Prod.ext
      · simpa only [after,roleAt,SelectStationRole.position,SelectStationRole.localPosition,
          SelectStationRole.station,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
          List.get_eq_getElem,even,even_data,placed,Data.slotEntry,xy] using position.symm
      · rw [tile,eqv,altTile]
        simp only [after,roleAt,SelectStationRole.tile,SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
              List.get_eq_getElem,even,even_data]
        rw [show (D.slots row.b row.bp)[r.slot.val+1]'_=y from rfl,yKind]
        rfl
    obtain ⟨ch',bound,step,edge⟩ := station_choice r even ch c p hp before row
      (by simpa only [even,even_data] using rowMem) rfl rfl nb (Or.inr ⟨firstChoice,idx⟩) node
    exact ⟨after,ch',edge,step,bound,node⟩

/-- Complete node producer for an original SELECT station parent. The old
record stays fixed; only an unbound pending alias may acquire its actual
choice row, with every previously observed full tile retained. -/
theorem select_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c=n) (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (hpar : (raw.parent c).atom.ref=.birth (history.rank p))
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source=.selectStation r ch) :
    ∃ s : AuthSource code hcode hseed,
      s.move=((history.placement c).position,(history.placement c).tile) ∧
      s.ChoiceBound history c ∧ AuthSourceEdge (.birth (history.rank c)) (.selectStation r ch)
          s := by
  obtain ⟨even,active,extended,nextActive⟩ := raw_select_station_prefix_active raw n T c hc p hp r
      ch registered
  have before : r.ChoiceBinding history p ch := by
    simpa only [registered,AuthSource.ChoiceBound] using (prevOf T c hc p hp).choice_bound
  obtain reset | ⟨a,ha,out,v,member,position,tile⟩ :=
                  actual_next T c hc p hp hpar r ch registered even
  · obtain ⟨key,colLast,last,keyEq,position,tile⟩ := reset
    let ex : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit r.word r.side r.odd 3 :=
      ⟨r.column,colLast,r.trace,key,keyEq⟩
    let after : SelectReturnRole := ⟨r.word,r.side,r.odd,r.frame,r.frame_eq,ex,true,
      ⟨0,by simp only
              [if_true,Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
              List.length_singleton]; omega⟩⟩
    obtain ⟨ref,choiceEq⟩ := Tile.Construction.Tower.ChoiceCut.select_last_choice_some r history p
        ch last before
    have boundOld : r.ChoiceBinding history p (some ref) := choiceEq ▸ before
    obtain ⟨i,hi,mode,bind,past⟩ := boundOld
    have boundNew : (AuthSource.selectReturn after ref : AuthSource code hcode hseed).ChoiceBound
        history c := by
      constructor
      · change ex.choiceBinding r.frame ref (simulator code hcode hseed).seed history.lookup
        refine ⟨i,by change i.val≤((cbpData r.side r.odd).slots r.trace.row.b
                        r.trace.row.bp).length; have := r.slot.isLt; omega,mode,?_⟩
        exact bind
      · rcases past with h | eq
        · cases ref <;> first | trivial | exact lt_trans h hp
        · rw [eq]
          exact hp
    have node : (after.position,after.tile)=((history.placement c).position,
        (history.placement c).tile) := by
      apply Prod.ext
      · change r.frame.place (Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
          (Tile.Checker.TreeStock.pos 31 2 0))=(history.placement c).position
        exact position.symm
      · change renderSelect r.side r.odd
          ((cbpData r.side r.odd).head ((cbpData r.side r.odd).keyOf r.trace.row.t))=
            (history.placement c).tile
        rw [keyEq]
        exact tile.symm
    refine ⟨.selectReturn after ref,node,boundNew,?_⟩
    rw [choiceEq]
    exact AuthSourceEdge.selectReset r after ref ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,last,rfl,rfl⟩
  · by_cases next : r.slot.val+1<((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length
    · obtain ⟨after,ch',edge,step,bound,node⟩ := next_station T c hc p hp r ch even before a ha
        v member next position tile
      refine ⟨.selectStation after ch',node,bound,?_⟩
      apply AuthSourceEdge.selectStation r after ch ch' edge
      have column : r.column.val=after.column.val := by
        cases edge with
        | serial _ _ _ _ col _ _ _ _ => exact col
        | pending ref _ => exact ref.2.2.2.2.1
        | nextColumn _ _ _ _ _ _ col _ _ => omega
      simpa only [column,ne_eq,not_true_eq_false,decide_false] using step
    · let D := (tab r.side).base.data
      have last : r.slot.val+1=((cbpData r.side r.odd).slots r.trace.row.b
          r.trace.row.bp).length := by
        have := r.slot.isLt
        omega
      have lastD : r.slot.val+1=(D.slots r.trace.row.b r.trace.row.bp).length := by
        simpa only [even,even_data] using last
      have entry : nextEntry r even a=(D.exitMove false (pos 31 1 0) r.trace.row,none) := by
        have opt := entries_end r.side r.trace.row a
        change (entries r.side r.trace.row a)[(D.slots r.trace.row.b r.trace.row.bp).length]?=_
            at opt
        rw [← lastD] at opt
        exact Option.some.inj ((List.getElem?_eq_getElem (next_bound r even a)).symm.trans opt)
      have receiver : v=D.luTile r.trace.row.t := by
        rw [entry] at member
        change v ∈ ({D.luTile r.trace.row.t} : Finset PTile) at member
        exact Finset.mem_singleton.mp member
      have launchPos : (history.placement c).position=r.frame.place (Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos 31 1 1)) := by
        rw [entry] at position
        have cell : nbr (pos 31 1 0) zp=pos 31 1 1 := by decide
        simpa only [placed,Data.exitMove,Bool.false_eq_true,ite_false,cell] using position
      have notLast : r.column.val+1<r.word.bits.length := by
        by_contra hn
        have colLast : r.column.val+1=r.word.bits.length := by have := r.column.isLt; omega
        obtain ⟨_,_,_,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
        rw [registered] at free
        apply free
        rw [launchPos]
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed) r ch
        simpa only [colLast,decide_true,exitGuard,ite_true] using block
      let col : Fin r.word.bits.length := ⟨r.column.val+1,notLast⟩
      let bit := r.word.bits[col.val]'col.isLt
      have targetBound : r.trace.row.t<D.n := by
        have mem := (D.mem_rows r.trace.row).mp (by simpa only [even,even_data] using
                                                        r.trace.row_mem)
        exact ((tab r.side).base.wf.opts_prop r.trace.row.s mem.1 r.trace.row.b).2.2 _ mem.2
      let row := D.rowOf r.trace.row.t bit false
      have rowMem : row ∈ (cbpData r.side r.odd).rows := by
        rw [even,even_data]
        exact (tab r.side).base.wf.rowOf_mem r.trace.row.t targetBound bit false
      let tr : SelectColumn r.side r.odd r.word.bits col :=
        ⟨r.trace.writtenPrefix++[r.trace.row.bp],r.trace.row.t,extended,row,rowMem,rfl,rfl⟩
      have firstPos : 0<((cbpData r.side r.odd).slots row.b row.bp).length := by
        have h := (tab r.side).base.wf.head row.b row.bp
        rw [even,even_data]
        exact List.length_pos_of_mem (List.mem_of_mem_head? h)
      let after : SelectStationRole := ⟨r.word,r.side,r.odd,col,tr,⟨0,firstPos⟩,r.frame,r.frame_eq⟩
      have headAt : ((cbpData r.side r.odd).slots row.b row.bp)[0]?=
          some (pos (-1) 1 1,(cbpData r.side r.odd).luKind,Mode.plain) := by
        rw [even,even_data]
        simpa only [List.head?_eq_getElem?] using (tab r.side).base.wf.head row.b row.bp
      have hlocal : after.localPosition=Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length col.val) (pos (-1) 1 1) := by
        simp only [after,SelectStationRole.localPosition,SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
              List.get_eq_getElem]
        rw [show ((cbpData r.side r.odd).slots row.b row.bp)[0]'_=
          (pos (-1) 1 1,(cbpData r.side r.odd).luKind,Mode.plain) from
            Option.some.inj ((List.getElem?_eq_getElem firstPos).symm.trans headAt)]
      have tiles : after.tile=renderSelect r.side r.odd (D.luTile r.trace.row.t) := by
        have htile := (tab r.side).base.wf.tile_lu row
        simp only [after,SelectStationRole.tile,SelectStationRole.station,
            Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
            Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
            Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,List.get_eq_getElem]
        rw [show ((cbpData r.side r.odd).slots row.b row.bp)[0]'_=
          (pos (-1) 1 1,(cbpData r.side r.odd).luKind,Mode.plain) from
            Option.some.inj ((List.getElem?_eq_getElem firstPos).symm.trans headAt)]
        change renderSelect r.side r.odd ((cbpData r.side r.odd).tile
          (cbpData r.side r.odd).luKind row)=_
        simp only [even,even_data,htile]
        rfl
      have point : Position.translate (cbpStationOrigin r.side r.odd r.word.bits.length col.val)
          (pos (-1) 1 1)=
          Position.translate (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
              (pos 31 1 1) := by
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val r.side r.odd _ col.val col.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val r.side r.odd _ r.column.val
              r.column.isLt]
        funext axis
        fin_cases axis <;> simp [col,Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have node : (after.position,after.tile)=((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change r.frame.place after.localPosition = _
          rw [hlocal,point,launchPos]
        · rw [tiles,tile,receiver]
      have bound : after.ChoiceBinding history c none := by
        change (((cbpData r.side r.odd).slots row.b row.bp).take 1).any
          (fun slot => decide (slot.2.2=Mode.choice))=false
        cases eq : (cbpData r.side r.odd).slots row.b row.bp with
        | nil => simp [eq]
        | cons x xs =>
          simp only [eq,List.getElem?_cons_zero,Option.some.injEq] at headAt
          simp only [eq,List.take_succ_cons,List.take_zero,List.any_cons,List.any_nil,headAt]
          rfl
      refine ⟨.selectStation after none,node,bound,?_⟩
      apply AuthSourceEdge.selectStation r after ch none
      · exact .nextColumn r after rfl rfl rfl rfl last rfl rfl rfl rfl
      · have neq : r.column.val≠after.column.val := by change r.column.val≠col.val; dsimp
                                                          [col]; omega
        unfold SelectChoiceStep
        rw [if_pos (decide_eq_true_eq.mpr neq)]

/-- Every actual raw birth whose registered parent is an original SELECT
station is admitted, over all columns, ordinals and original choice rows.
Encoding, parity, activity, guard occupancy and live reset data are all
produced internally from the given strict-past Tower and positive contact. -/
theorem raw_select_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c=n)
    (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (hpar : (raw.parent c).atom.ref=.birth (history.rank p))
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source=.selectStation r ch) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨s,node,bound,edge⟩ := select_station_node T c hc p hp hpar r ch registered
  refine admit_birth raw c p hp (prevOf T c hc) hpar s node bound ?_ ?_ ?_ ?_
  · cases edge <;> trivial
  · cases edge <;> trivial
  · simpa only [registered] using edge
  · intro d hd
    rw [hd] at edge
    cases edge

end
#check @select_station_node
#check @raw_select_station_admitted
#print axioms select_station_node
#print axioms raw_select_station_admitted
end Tile.Construction.Select.StationRegistration
