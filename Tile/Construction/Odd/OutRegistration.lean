/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Odd.CbpRegistration
import Tile.Construction.Head.EvenOutRegistration

/-!
# Original odd OUT station source and choice joins

The installed odd station is the original elbowed source. Its active word
is recovered from strict-past Tower ancestry; numeric route validity comes
from the source-preserving elbow transport. All row states, actual frames,
words, prefixes and choice references are retained. The internal node join
consumes an exact directed next-move tuple. Whole-U* receiver fibres and
the final raw admission endpoint remain separate obligations.
-/
set_option autoImplicit false
namespace Tile.Construction.Odd.OutRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Passes.Choice
open Tile.Construction.Select.Select.Data (readGuard exitGuard occList)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)
open Tile.Construction.Passes.Out.OutgoingSource
  (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef
    cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Head.EvenCbpRegistration (station route route_at frame_nbr frame_direction)
open Tile.Construction.Head.EvenOutRegistration (successor_of_node take_choice_mono serial_child)
open Tile.Construction.Passes.Out.ReturnRegistration (prior_mem_Blk reg_cell)
open Tile.Construction.Odd.CbpRegistration.Elbow (odd_data)

noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The elbow preserves exactly the original state/key/option machine;
no route or stock property of an unelbowed fixture is assumed. -/
private theorem source_machine (side : Fin 4) :
    Tile.Construction.Passes.Out.PrefixEffect.SameMachine (cbpData side true)
        (Tile.Construction.Family.Select.oddData side) := by
  exact ⟨rfl,rfl,rfl⟩

private theorem rowOf_mem (side : Fin 4) (s : Nat)
    (hs : s < (cbpData side true).n) (b a : Bool) :
    (cbpData side true).rowOf s b a ∈ (cbpData side true).rows := by
  let M := source_machine side
  rw [M.rows_eq]
  have row : (cbpData side true).rowOf s b a = (Tile.Construction.Family.Select.oddData side).rowOf
      s b a := by
    simp only [Data.rowOf,M.pick_eq]
  rw [row]
  exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).rowOf_mem s (M.n_eq ▸ hs) b a


/-- The far-right part of each original symbolic shape consists only of
its high guide and the y=1,z=0 return. No state or stock is evaluated. -/
private theorem source_right_slab (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
        (right : 30 ≤ x.1 0) :
    6 ≤ x.1 2 ∨ (x.1 1 = 1 ∧ x.1 2 = 0) := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots] at hx
  cases read <;> cases write
  all_goals simp only [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals norm_num [pos] at right
  all_goals norm_num [pos]

private theorem positions_transport (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).map Prod.fst =
      (((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).map Prod.fst).map
        (Tile.Construction.Odd.CbpRegistration.Elbow.cellMap r.b) := by
  have h := congrArg (fun l => l.map Prod.fst)
    (Tile.Construction.Odd.CbpRegistration.Elbow.map_station side r hr)
  simp only [station,List.map_map,Function.comp_def] at h ⊢
  exact h.symm

/-- Freshness of the original source gives Nodup after spatial surgery.
Injectivity is needed only on actual source cells, where replacement is absent. -/
private theorem positions_nodup (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    (((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).map Prod.fst).Nodup := by
  rw [positions_transport side r hr]
  have old := (List.nodup_append.mp ((Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).nodup
      r.b r.bp false)).1
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := old)
  intro a b ha hb ne eq
  apply ne
  exact Tile.Construction.Odd.CbpRegistration.Elbow.cellMap_injective r.b a b
    (fun h => Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent side r.b r.bp (h ▸ ha))
    (fun h => Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent side r.b r.bp (h ▸ hb))
        eq

private theorem post_right_slab (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
        (right : 30 ≤ x.1 0) :
    6 ≤ x.1 2 ∨ (x.1 1 = 1 ∧ x.1 2 = 0) := by
  have hp : x.1 ∈ (((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).map
      Prod.fst) :=
    List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [positions_transport side r hr] at hp
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  have fixed : Tile.Construction.Odd.CbpRegistration.Elbow.cellMap r.b y.1 = y.1 := by
    unfold Tile.Construction.Odd.CbpRegistration.Elbow.cellMap
    split_ifs with moved
    · have posEq := he
      rw [Tile.Construction.Odd.CbpRegistration.Elbow.cellMap,if_pos moved] at posEq
      have x0 := congrArg (fun p : Position 3 => p 0) posEq
      have bad : x.1 0 = 0 := by
        simpa [Tile.Construction.Odd.CbpRegistration.Elbow.anchor,pos] using x0.symm
      omega
    · rfl
  rw [fixed] at he
  have slab := source_right_slab side r.b r.bp y hy (by simpa only [he] using right)
  simpa only [he] using slab

/-- A reset-cell neighbour in the installed shape is exactly the actual
fork's yp contact. The western elbow cannot create a right-boundary neighbour. -/
private theorem reset_position (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (hit : nbr x.1 e = pos 31 2 0) :
    x.1 = pos 31 1 0 ∧ e = yp := by
  have coords := congrArg (fun q : Position 3 => (q 0,q 1,q 2)) hit
  have right : 30 ≤ x.1 0 := by
    rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
      AxisSign.coefficient,Pi.single_apply] at coords
    all_goals omega
  have slab := post_right_slab side r hr x hx right
  have dir : e = yp := by
    rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try rfl
    all_goals simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
      AxisSign.coefficient,Pi.single_apply] at coords
    all_goals rcases slab with high | ⟨y,z⟩ <;> omega
  refine ⟨?_,dir⟩
  rw [dir] at hit
  funext axis
  have c := congrFun hit axis
  fin_cases axis <;> simp [nbr,Position.translate,Direction.step,pos,yp,
    AxisSign.coefficient,Pi.single_apply] at c ⊢ <;> omega

/-- Original complete site evidence excludes every shape tile on the
reset input. This uses the existing exitHeadB sites clause, not orientation. -/
private theorem old_reset_extra (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) (key : Nat)
    (hf : u ym = some ((Tile.Construction.Family.Select.oddData side).resetClass,[key])) :
    u ∈ (Tile.Construction.Family.Select.oddData side).extras := by
  rcases ((Tile.Construction.Family.Select.oddData side).mem_stock u).mp hu with
      ⟨r,hr,x,hx,rfl⟩ | extra
  · obtain ⟨last,_,_,_,checked⟩ :=
      Tile.Construction.Passes.Cbp.StationLinks.wf_exits
          (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side) false false
    simp only [Data.exitHeadB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at checked
    obtain ⟨⟨⟨_,_⟩,sites⟩,_⟩ := checked
    obtain ⟨⟨cls,selectors⟩,rawFace,val⟩ := Option.map_eq_some_iff.mp hf
    have same : cls = (Tile.Construction.Family.Select.oddData side).resetClass :=
        congrArg Prod.fst val
    have classAt : x.2.1.classAt ym = some (Tile.Construction.Family.Select.oddData
        side).resetClass := by
      simp only [Kind.classAt,rawFace,Option.map_some]
      exact congrArg some same
    have complete := (Tile.Construction.Family.Select.oddData side).complete_of_completeB
      (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).complete
    have site := (complete.slots r.b r.bp x hx ym _ classAt).2
    exact False.elim (sites _ site rfl)
  · exact extra

/-- The five original extras determine both the live key and the complete
head tile; no arbitrary reset state or one-face representative is chosen. -/
private theorem extra_reset_head (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).extras) (key : Nat)
    (hf : u ym = some ((Tile.Construction.Family.Select.oddData side).resetClass,[key])) :
    key < 4 ∧ u = (Tile.Construction.Family.Select.oddData side).head key := by
  have extras : (Tile.Construction.Family.Select.oddData side).extras = BF0o.extras := by
      fin_cases side <;> rfl
  have reset : (Tile.Construction.Family.Select.oddData side).resetClass = 42 := by
      fin_cases side <;> rfl
  rw [extras] at hu
  rw [reset] at hf
  change u ∈ [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
    mk,ym,xm,xp,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst key
  all_goals constructor
  all_goals first | omega | (fin_cases side <;> rfl)

/-- Pure numeric reset classification on the installed elbow stock. The
whole-U* inverse must supply the numeric witness before this is consumed. -/
theorem numeric_reset_receiver (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (e : Direction 3) (label : Label)
    (face : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r e = some label)
    (v : PTile) (stock : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (recv : v e.opposite = some label) (atReset : nbr x.1 e = pos 31 2 0) :
    j+1 = ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).length ∧ e = yp ∧
      (Tile.Construction.Family.Select.oddData side).elbow.keyOf r.t < 4 ∧
      v = (Tile.Construction.Family.Select.oddData side).elbow.head
          ((Tile.Construction.Family.Select.oddData side).elbow.keyOf r.t) := by
  obtain ⟨posEq,rfl⟩ := reset_position side r hr x (List.mem_of_getElem? hx) e atReset
  let xs := (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp
  change xs[j]? = some x at hx
  have bound : j < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have lastpos := Tile.Construction.Tower.PredCell.cbp_last_slot side true r.b r.bp
  rw [odd_data] at lastpos
  change (xs.getLast?).map Prod.fst = some (pos 31 1 0) at lastpos
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at lastpos
  have nd : (xs.map Prod.fst).Nodup := positions_nodup side r hr
  have current : (xs[j]'bound).1 = pos 31 1 0 := by
    exact (congrArg (fun z : Slot => z.1)
      (Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans hx))).trans posEq
  have idx : j = xs.length-1 := by
    apply (List.Nodup.getElem_inj_iff nd
      (hi := by simpa only [List.length_map] using bound)
      (hj := by simp only [List.length_map]; omega)).mp
    simpa only [List.getElem_map] using current.trans (Option.some.inj lastpos).symm
  have last : j+1 = xs.length := by omega
  obtain ⟨fork,forkAt,_,_,forkFace⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side
      true).last r.b r.bp
  rw [odd_data] at forkAt forkFace
  change xs.getLast? = some fork at forkAt
  have xeq : x = fork := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at forkAt
    rw [idx,List.getElem?_eq_getElem (by omega)] at hx
    exact Option.some.inj (hx.symm.trans forkAt)
  have actual : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r yp =
      some ((Tile.Construction.Family.Select.oddData side).elbow.resetClass,
        [(Tile.Construction.Family.Select.oddData side).elbow.keyOf r.t]) := by
    rw [xeq,Data.tile_apply,forkFace]
    rfl
  have labelEq := Option.some.inj (face.symm.trans actual)
  rw [labelEq] at recv
  change v ym = some ((Tile.Construction.Family.Select.oddData side).resetClass,
      [(Tile.Construction.Family.Select.oddData side).keyOf r.t]) at recv
  obtain ⟨u,hu,transport⟩ := Tile.Construction.Odd.CbpRegistration.Elbow.stock_preimage side v stock
  have untouched : Tile.Construction.Odd.CbpRegistration.Elbow.faceFor
      ((Tile.Construction.Family.Select.oddData side).resetClass,
          [(Tile.Construction.Family.Select.oddData side).keyOf r.t]) ym = ym := by
    unfold Tile.Construction.Odd.CbpRegistration.Elbow.faceFor
    split_ifs <;> rfl
  have oldFace := (transport ym _).mp recv
  rw [untouched] at oldFace
  have extra := old_reset_extra side u hu _ oldFace
  have identity := Tile.Construction.Odd.CbpRegistration.Elbow.extras_transport side u extra
  have whole : v = u := transport.unique identity
  obtain ⟨low,head⟩ := extra_reset_head side u extra _ oldFace
  exact ⟨last,rfl,low,whole.trans head⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- Only the original carried word is extracted from strict-past Tower
ancestry; no productive completion of its OUT bay is asserted. -/
private theorem tower_word (T : Tower raw n) (p : history.NonseedOccurrence)
    (hp : history.rank p < n) (d : Occurrence) (registered : (T.1 p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    ∃ (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3),
      word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay := by
  obtain ⟨root,bay,_,_,s,_,idx,i,hAt⟩ :=
    Tile.Construction.Tower.Outputs.outgoingEnvelopeB raw n T p hp d registered
  have kind : d.source.context.kind = .out side true := by rw [piece]; rfl
  obtain ⟨_,_,_,bits⟩ := Tile.Construction.Passes.Out.OutgoingSamePath.at_out_kind hAt kind
  refine ⟨root,bay,?_⟩
  simpa only [piece,SourcePiece.context] using bits

private theorem active_of_word (word : WordVersion) (side : Fin 4)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3)
    (bits : word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay) :
    Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits := by
  rw [bits]
  exact Tile.Construction.Passes.Out.Word.word_active side true
      (Tile.Construction.Passes.Out.OutgoingEnvelope.cK root bay)
    (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) _
    (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ root.chosen.isLt)

/-- The prefix's real active endpoint determines every option at its
current read. No option list or source state table is evaluated. -/
private theorem trace_opts (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits) :
    (cbpData side true).opts tr.row.s tr.row.b = [(tr.row.bp,tr.row.t)] := by
  let B := Tile.Construction.Passes.Out.Word.outTable side true
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side true).path_scan
  have rd := (Tile.Construction.Passes.Out.Word.outTable_fact side true).row_det
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps rd
  have path := M.outputPath tr.path
  have scan := ps _ _ _ path
  have split : word.bits = word.bits.take col.val ++
      (word.bits[col.val]'col.isLt :: word.bits.drop (col.val+1)) := by
    rw [← List.drop_eq_getElem_cons col.isLt,List.take_append_drop]
  have act := active
  rw [split,Tile.Construction.Passes.Out.PrefixEffect.activeRun_append,scan] at act
  have det (r : Row) (hr : r ∈ (cbpData side true).rows) (hs : r.s = tr.state) :
      (r.bp,r.t) = (cbpData side true).pick tr.state r.b false := by
    rw [M.pick_eq]
    exact rd _ _ _ path act.2.1 r (M.rows_eq ▸ hr) hs
  have row := det tr.row tr.row_mem tr.source_eq
  let D := cbpData side true
  have wf := Tile.Construction.Passes.Cbp.StationLinks.odd_wf side
  have M0 := source_machine side
  have bound : tr.row.s < D.n := ((D.mem_rows tr.row).mp tr.row_mem).1
  have casesOpts := wf.opts_cases tr.row.s (M0.n_eq ▸ bound) tr.row.b
  rw [← M0.opts_eq] at casesOpts
  rcases casesOpts with ⟨a,ha⟩ | ⟨a,b,hab⟩
  · have mem := ((D.mem_rows tr.row).mp tr.row_mem).2
    have eq : (tr.row.bp,tr.row.t) = a := by simpa only [D,ha,List.mem_singleton] using mem
    rw [eq,ha]
  · have all (o : Bool × Nat) (ho : o ∈ D.opts tr.row.s tr.row.b) :
        o = (tr.row.bp,tr.row.t) := by
      let r : Row := ⟨tr.row.s,tr.row.b,o.1,o.2⟩
      have hr : r ∈ D.rows := (D.mem_rows r).mpr ⟨bound,ho⟩
      have eq := det r hr tr.source_eq
      change o = D.pick tr.state tr.row.b false at eq
      exact eq.trans row.symm
    have ab : a = b := (all a (by simp only [D,hab,List.mem_cons,List.mem_singleton]; tauto)).trans
      (all b (by simp only [D,hab,List.mem_cons,List.mem_singleton]; tauto)).symm
    have nd := wf.optsFun_prop tr.row.s tr.row.b
    rw [← M0.opts_eq,hab,ab] at nd
    simp at nd

/-- Final scan equation for the actual trace, without packaging a live
OutExit in order to use a theorem about completed exits. -/
private theorem terminal_scan (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits)
    (last : col.val+1 = word.bits.length) :
    (Tile.Construction.Passes.Out.Word.outTable side true).base.data.tableScan 1
        (Tile.Construction.Passes.Out.PrefixEffect.lift word.bits) =
      (tr.row.t,tr.writtenPrefix ++ [tr.row.bp]) := by
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side true).path_scan
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps
  have scan := ps _ _ _ (M.outputPath tr.path)
  have opts := trace_opts word side col tr active
  have pick := Tile.Construction.Passes.Out.PrefixEffect.pick_of_single opts
  rw [tr.source_eq] at pick
  rw [M.pick_eq] at pick
  have split := Tile.Construction.Passes.Out.Word.split_last word.bits col.val last
  have bits : Tile.Construction.Passes.Out.PrefixEffect.lift word.bits =
      Tile.Construction.Passes.Out.PrefixEffect.lift (word.bits.take col.val) ++
      Tile.Construction.Passes.Out.PrefixEffect.lift [word.bits[col.val]'col.isLt] := by
    rw [← Tile.Construction.Passes.Out.PrefixEffect.lift_append]
    exact congrArg Tile.Construction.Passes.Out.PrefixEffect.lift split
  rw [bits,Data.tableScan_append,scan]
  simp only [Tile.Construction.Passes.Out.PrefixEffect.lift_cons,
      Tile.Construction.Passes.Out.PrefixEffect.lift_nil,Data.tableScan,
    ← tr.read_eq,pick]

/-- An actually receiving live reset key on a last OUT column must be
BTERM. The HALT alternative is eliminated by the contact's live-key fact. -/
private theorem last_bterm_key (word : WordVersion) (side : Fin 4)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3)
    (bits : word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (last : col.val+1 = word.bits.length)
    (low : (cbpData side true).keyOf tr.row.t < 4) :
    (cbpData side true).keyOf tr.row.t = 3 := by
  have active := active_of_word word side root bay bits
  have scan := terminal_scan word side col tr active last
  let C := Tile.Construction.Passes.Out.OutgoingEnvelope.cK root bay
  let marks := Tile.Construction.Passes.Out.CarriedWord.stage root.live root.chosen.val
      root.content.n (root.content.n+1)
  have dag := Tile.Construction.Transport.BayWord.stage_fan_bdag root.live root.chosen.val
      root.content.n root.chosen.isLt
  have range := (Tile.Construction.Transport.BayWord.chosen_range root).2
  have checked := (Tile.Construction.Passes.Out.Word.word_table side true C
    (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) marks
    (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ root.chosen.isLt)).2
  have originalBits : word.bits = true :: Tile.Construction.Select.SiteIndex.bits
      (Tile.Construction.Passes.Out.CarriedWord.render C marks) := bits
  rw [← originalBits,scan,Tile.Construction.Passes.Out.CarriedWord.out_pass C side marks
      (root.chosen.val+1)
    (Nat.succ_pos _) range dag] at checked
  have live : (cbpData side true).keyOf tr.row.t ∈ (cbpData side true).liveKeys := by
    rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have keys : (Tile.Construction.Passes.Out.Word.outTable side true).base.data.liveKeys =
      [0,1,2,3] := by
    fin_cases side <;> rfl
  split_ifs at checked
  · simpa only [Data.keyOK,kidOut,beq_iff_eq,← M.keyOf_eq] using checked
  · simp only [Data.keyOK,kidOut,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at checked
    apply False.elim
    apply checked
    rw [keys,← M.keyOf_eq]
    simpa only [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys] using live

private def physicalMove (side : Fin 4) (f : NativeFrame) (offset : Position 3)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (f.place (Position.translate offset m.1),renderSelect side true m.2)

private theorem station_view (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    ((d.source.moves d.frame.turn).map fun m => (d.frame.place m.1,m.2)) =
      (station (Tile.Construction.Family.Select.oddData side).elbow tr.row).map
        (physicalMove side d.frame (cbpStationOrigin side true word.bits.length col.val)) := by
  simp only [piece,SourcePiece.moves,odd_data,station,List.map_map,physicalMove]
  rfl

private theorem view_at (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    (d.position,d.tile) = physicalMove side d.frame
      (cbpStationOrigin side true word.bits.length col.val)
      ((station (Tile.Construction.Family.Select.oddData side).elbow tr.row)[d.index.val]'(by
        have h := d.index.isLt
        simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using
            h)) := by
  have h := congrArg (fun l => l[d.index.val]?) (station_view d word side col tr piece)
  simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,Option.map_some] at h
  have bound : d.index.val < (station (Tile.Construction.Family.Select.oddData side).elbow
      tr.row).length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using hi
  rw [List.getElem?_eq_getElem bound,Option.map_some] at h
  exact Option.some.inj h

private theorem strip_mem (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
        (need : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need)
    (member : need ∈ Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame) :
    need.position ∈ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stage : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage
      (AuthSource.outgoing d : AuthSource code hcode hseed) =
      some (.outgoing ⟨word,.out side true⟩ d.frame) := by
    simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage,piece,SourcePiece.context]
  rw [stage]
  exact List.mem_map.mpr ⟨need,(by
    simpa only [Option.elim_some,Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs] using
        member),rfl⟩

private theorem station_last_position (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
    (last : d.index.val+1 = (d.source.moves d.frame.turn).length) :
    d.localMove.1 = Position.translate
      (cbpStationOrigin side true word.bits.length col.val) (pos 31 1 0) := by
  have hl := Tile.Construction.Tower.PredCell.cbp_last_slot side true tr.row.b tr.row.bp
  have hi : d.index.val+1 = ((cbpData side true).slots tr.row.b tr.row.bp).length := by
    simpa only [piece,SourcePiece.moves,List.length_map] using last
  have hx := Tile.Construction.Tower.PredCell.cell_of_last hl d.index.val hi
  simp only [Occurrence.localMove,piece,SourcePiece.moves,List.getElem_map,hx]
  rfl

/-- A previous station fork is actually registered in the strict Tower
past. It is not presumed to lie in the current source's local prefix. -/
private theorem producer_occupied (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
    (free : (history.placement c).position ∉ (AuthSource.outgoing d :
        AuthSource code hcode hseed).Blk)
    (atCell : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos (-1) 1 0))) :
          False := by
  by_cases first : col.val = 0
  · have mem := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
      d word side col tr piece ⟨.parent,d.frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩
      (by simp [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip])
    apply free
    rw [first,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero] at atCell
    rw [atCell]
    simpa only [Position.translate,zero_add,Tile.Construction.Passes.Cbp.StationLinks.tpos] using
        mem
  · have hpn : history.rank p < n := hc ▸ hp
    obtain ⟨a,ha,d0,col0,tr0,reg0,src0,zero,fr0,idx0,_⟩ :=
      Tile.Construction.Passes.Out.StripWriters.out_station_zero T word side true (history.rank p) p
          hpn rfl
        d registered col tr piece
    obtain ⟨b,hb,prev,col1,tr1,reg1,src1,last,fr1,idx1,_⟩ :=
      Tile.Construction.Passes.Out.StripWriters.out_station_prev T word side true a
        (lt_of_le_of_lt ha hpn) d0 reg0 col0 tr0 src0 zero (by omega)
    apply reg_cell T c hc prev ⟨b,lt_trans hb (lt_of_le_of_lt ha hpn),reg1⟩
    have posPrev := station_last_position prev word side col1 tr1 src1 last
    change prev.frame.place prev.localMove.1 = _
    rw [posPrev,fr1,fr0,atCell]
    congr 1
    have step := Tile.Construction.Tower.PredCell.cbp_next_column_cell side true word.bits.length
        col1.val
      (by have := col.isLt; omega)
    simpa only [show col1.val+1=col.val by omega,Tile.Construction.Passes.Cbp.StationLinks.tpos]
        using step

private theorem read_occupied (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    d.frame.place (Position.translate (cbpStationOrigin side true word.bits.length col.val)
      (readGuard tr.row.b)) ∈ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.read col.val (word.bits.get col),d.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin word.bits.length
          col.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get col)))⟩ :
            Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need) ∈
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange col,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
    d word side col tr piece _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,tr.read_eq]
  rfl

private theorem exit_occupied (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    d.frame.place (Position.translate (cbpStationOrigin side true word.bits.length col.val)
      (exitGuard (decide (col.val+1=word.bits.length)))) ∈
      (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.exit col.val (decide (col.val+1=word.bits.length)),d.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin word.bits.length
          col.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (col.val+1=word.bits.length))))⟩ :
            Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need) ∈
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange col,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
    d word side col tr piece _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  rfl

/-- The nonfinal certificate's reset cell is excluded by the actual
position split, not by an invented occupancy fact at a final column. -/
private theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col tr)
    (free : (history.placement c).position ∉ (AuthSource.outgoing d :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (notReset : q ≠ pos 31 2 0)
    (occupied : q ∈ (occList tr.row.b false).toFinset ∪
      (((station (Tile.Construction.Family.Select.oddData side).elbow tr.row).take d.index.val).map
          Prod.fst).toFinset)
    (atCell : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side true word.bits.length col.val) q)) : False := by
  rcases Finset.mem_union.mp occupied with cut | prior
  · simp only [occList,exitGuard,ite_false,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
      or_false] at cut
    rcases cut with rfl | rfl | eq
    · exact producer_occupied T c hc p hp d registered word side col tr piece free atCell
    · apply free
      rw [atCell]
      exact read_occupied d word side col tr piece
    · exact notReset eq
  · apply free
    rw [atCell]
    apply prior_mem_Blk
    obtain ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp prior)
    have taken := congrArg (fun l => (l.take d.index.val).map Prod.fst)
      (station_view d word side col tr piece)
    simp only [← List.map_take,List.map_map] at taken
    change _ ∈ (((d.source.moves d.frame.turn).take d.index.val).map
      (Prod.fst ∘ fun m => (d.frame.place m.1,m.2)))
    rw [taken]
    refine List.mem_map.mpr ⟨m,hm,?_⟩
    simp only [Function.comp_apply,physicalMove,Prod.fst,hq]

/-- An actual reset-position contact with its exact numeric receiving
witness yields the full original BTERM tuple. The numeric witness is the
remaining whole-U* inverse interface, not an assumed final raw conclusion. -/
private theorem reset_of_numeric (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col tr)
    (x : Slot) (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots tr.row.b
        tr.row.bp)[d.index.val]? = some x)
    (e : Direction 3) (v : PTile)
    (numeric : v ∈ incomingTiles (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side)
      ((Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 tr.row) e)
    (native : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side true word.bits.length col.val) (nbr x.1 e)))
    (other : (history.placement c).tile = renderSelect side true v)
    (direction : (raw.parent c).direction.opposite = d.frame.direction e)
    (atReset : nbr x.1 e = pos 31 2 0) :
    col.val+1=word.bits.length ∧ d.index.val+1=(d.source.moves d.frame.turn).length ∧
      (cbpData side true).keyOf tr.row.t=3 ∧
      (history.placement c).position = d.frame.place
        (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos 31 2 0)) ∧
      (history.placement c).tile = renderSelect side true
          ((Tile.Construction.Family.Select.oddData side).elbow.head 3) ∧
      (raw.parent c).direction.opposite = d.frame.direction yp := by
  have hr := tr.row_mem
  rw [odd_data,Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at hr
  obtain ⟨stock,positive⟩ := mem_incomingTiles.mp numeric
  change v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock at stock
  change 0 < physics.bond (v e.opposite) ((Tile.Construction.Family.Select.oddData side).elbow.tile
      x.2.1 tr.row e) at positive
  obtain ⟨label,recv,face,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp positive
  obtain ⟨last,dir,low,whole⟩ := numeric_reset_receiver side tr.row hr d.index.val x hx
    e label face v stock recv atReset
  have colLast : col.val+1 = word.bits.length := by
    by_contra bad
    obtain ⟨_,_,_,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
    rw [registered] at free
    apply free
    have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed)
      d word side col tr piece
    rw [native,atReset]
    simpa only [exitGuard,bad,decide_false,Bool.false_eq_true,ite_false] using block
  obtain ⟨root,bay,bits⟩ := tower_word T p (hc ▸ hp) d registered word side col tr piece
  have live : (cbpData side true).keyOf tr.row.t = 3 :=
    last_bterm_key word side root bay bits col tr colLast (by simpa only [odd_data] using low)
  have head : v = (Tile.Construction.Family.Select.oddData side).elbow.head 3 := by
    have key : (Tile.Construction.Family.Select.oddData side).elbow.keyOf tr.row.t = 3 := by
      simpa only [odd_data] using live
    simpa only [key] using whole
  refine ⟨colLast,?_,live,?_,?_,?_⟩
  · simpa only [piece,SourcePiece.moves,List.length_map,odd_data] using last
  · simpa only [atReset] using native
  · exact other.trans (congrArg (renderSelect side true) head)
  · simpa only [dir] using direction

private theorem serial_bound (d a : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
    (same : a.source = d.source) (frame : a.frame = d.frame) (next : a.index.val = d.index.val+1)
    (step : Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep d a)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p)
    (node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile)) :
    (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,oldbind,oldpast⟩ := before
  refine ⟨href,?_,?_⟩
  · cases old : d.choice with
    | some ref =>
      have keep : a.choice = some ref := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step
      simp only [Occurrence.ChoiceBinding,piece,old] at oldbind
      simp only [Occurrence.ChoiceBinding,same,piece,keep]
      obtain ⟨i,hi,hm,hbind⟩ := oldbind
      refine ⟨i,by omega,hm,?_⟩
      simpa only [frame] using hbind
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using
                  step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · simp only [Occurrence.ChoiceBinding,none,same,piece]
      · have hit := a.choice_eq
        simp only [fresh,Option.isSome_some,same,piece] at hit
        have miss := d.choice_eq
        simp only [old,Option.isSome_none,piece] at miss
        let xs := (cbpData side true).slots tr.row.b tr.row.bp
        have bound : d.index.val+1 < xs.length := by
          have h := a.index.isLt
          simpa only [same,piece,SourcePiece.moves,List.length_map,next] using h
        have mode : (xs[d.index.val+1]'bound).2.2 = Mode.choice := by
          change true = (xs.take (a.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice
              at hit
          change false = (xs.take (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice
              at miss
          rw [next,List.take_succ_eq_append_getElem bound,List.any_append,
            List.any_cons,List.any_nil,Bool.or_false,← miss,Bool.false_or] at hit
          exact of_decide_eq_true hit.symm
        simp only [Occurrence.ChoiceBinding,fresh,same,piece]
        refine ⟨⟨d.index.val+1,bound⟩,Nat.le_of_eq next.symm,mode,?_⟩
        rw [href]
        change history.lookup (history.rank c) = some _
        rw [history.lookup_rank]
        apply congrArg some
        apply node.symm.trans
        simp only [Occurrence.position,Occurrence.tile,Occurrence.localMove,same,piece,
          SourcePiece.moves,frame,next,List.getElem_map]
  · intro ref hr
    cases old : d.choice with
    | some r =>
      have keep : a.choice = some r := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step
      have eq : ref = r := Option.some.inj (hr.symm.trans keep)
      subst ref
      left
      rcases oldpast r old with past | self
      · cases r <;> first | trivial | exact lt_trans past hp
      · rw [self,oldref]
        exact hp
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using
                  step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · rw [none] at hr; cases hr
      · exact Or.inr (Option.some.inj (hr.symm.trans fresh))

private theorem inherited_bound (d a : Occurrence) (word : WordVersion) (side : Fin 4)
    (ex : OutExit word side true) (piece : d.source = .outStation word side true ex.column ex.trace)
    (child : a.source = .outExtra word side true ex) (frame : a.frame = d.frame)
    (keep : a.choice = d.choice) (c p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c) (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p) :
    (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,bind,past⟩ := before
  refine ⟨href,?_,?_⟩
  · simp only [Occurrence.ChoiceBinding,child,keep]
    cases ch : d.choice with
    | none => trivial
    | some ref =>
      simp only [Occurrence.ChoiceBinding,piece,ch] at bind
      obtain ⟨i,hi,mode,hist⟩ := bind
      refine ⟨i,by have := d.index.isLt; simp only [piece,SourcePiece.moves,List.length_map]
                      at this; omega,mode,?_⟩
      simpa only [frame] using hist
  · intro ref hr
    rw [keep] at hr
    left
    rcases past ref hr with old | self
    · cases ref <;> first | trivial | exact lt_trans old hp
    · rw [self,oldref]
      exact hp

private theorem next_trace (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits)
    (next : col.val+1 < word.bits.length) :
    ∃ (tr' : OutColumn side true word.bits ⟨col.val+1,next⟩),
      tr'.state = tr.row.t ∧ tr'.writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
  let D := cbpData side true
  have wf := Tile.Construction.Passes.Cbp.StationLinks.odd_wf side
  have M0 := source_machine side
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side true).path_scan
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps
  have scan := ps _ _ _ (M.outputPath tr.path)
  have split : word.bits = word.bits.take col.val ++
      (word.bits[col.val]'col.isLt :: word.bits.drop (col.val+1)) := by
    rw [← List.drop_eq_getElem_cons col.isLt,List.take_append_drop]
  have act := active
  rw [split,Tile.Construction.Passes.Out.PrefixEffect.activeRun_append,scan] at act
  have key : 4 ≤ D.keyOf tr.state := by rw [M.keyOf_eq]; exact act.2.1
  have rowBound : tr.row.s < D.n := ((D.mem_rows tr.row).mp tr.row_mem).1
  have mem : (tr.row.bp,tr.row.t) ∈ D.opts tr.row.s tr.row.b :=
      ((D.mem_rows tr.row).mp tr.row_mem).2
  have targetBound : tr.row.t < D.n := by
    rw [M0.n_eq]
    exact (wf.opts_prop tr.row.s (M0.n_eq ▸ rowBound) tr.row.b).2.2 _
      ((M0.opts_eq tr.row.s tr.row.b) ▸ mem)
  let bit := word.bits[col.val+1]'next
  let row := D.rowOf tr.row.t bit false
  let path := tr.path.append (.cons tr.state _ [] [] tr.row.t tr.row tr.row_mem
    tr.source_eq tr.read_eq key (.nil _))
  have path' : Tile.Construction.Select.PrefixEffect.OutputPath D 1 (word.bits.take (col.val+1))
      (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t := by
    rw [List.take_succ_eq_append_getElem]
    exact path
  let tr' : OutColumn side true word.bits ⟨col.val+1,next⟩ :=
    ⟨tr.writtenPrefix ++ [tr.row.bp],tr.row.t,path',row,
      rowOf_mem side tr.row.t targetBound bit false,rfl,rfl⟩
  exact ⟨tr',rfl,rfl⟩


/-- Every original odd OUT trace has its source certificate at the actual
word, without assuming a completed OutExit or a future state. -/
theorem actual_numeric_route (T : Tower raw n) (p : history.NonseedOccurrence)
    (hp : history.rank p < n) (d : Occurrence) (registered : (T.1 p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col
        tr) :
    RouteOKC (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side)
      (selIndex (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side))
      (occList tr.row.b false).toFinset
      ((route (Tile.Construction.Family.Select.oddData side).elbow tr.row false).map fun m =>
          (m,none)) := by
  obtain ⟨root,bay,bits⟩ := tower_word T p hp d registered word side col tr piece
  have ho := trace_opts word side col tr (active_of_word word side root bay bits)
  have hr := tr.row_mem
  rw [odd_data,Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at hr
  have options : (Tile.Construction.Family.Select.oddData side).opts tr.row.s tr.row.b =
      [(tr.row.bp,tr.row.t)] := by
    rw [← (source_machine side).opts_eq]
    exact ho
  exact Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route side tr.row hr options false
      (by simp)

private theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col
        tr) :
    (∃ out : Direction 3,
      let next := (route (Tile.Construction.Family.Select.oddData side).elbow tr.row
          false)[d.index.val+1]'(by
        have hi := d.index.isLt
        simp only [piece,SourcePiece.moves,List.length_map,odd_data] at hi
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega)
      (history.placement c).position = (physicalMove side d.frame
        (cbpStationOrigin side true word.bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin side true word.bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out) ∨
    (col.val+1=word.bits.length ∧ d.index.val+1=(d.source.moves d.frame.turn).length ∧
      (cbpData side true).keyOf tr.row.t=3 ∧
      (history.placement c).position = d.frame.place
        (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos 31 2 0)) ∧
      (history.placement c).tile = renderSelect side true
          ((Tile.Construction.Family.Select.oddData side).elbow.head 3) ∧
      (raw.parent c).direction.opposite = d.frame.direction yp) := by
  dsimp only
  let D := (Tile.Construction.Family.Select.oddData side).elbow
  let slots := D.slots tr.row.b tr.row.bp
  let O := cbpStationOrigin side true word.bits.length col.val
  have bound : d.index.val < slots.length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd_data] using hi
  let x := slots[d.index.val]'bound
  have hx : slots[d.index.val]? = some x := List.getElem?_eq_getElem bound
  have current : (d.position,d.tile) = physicalMove side d.frame O (x.1,D.tile x.2.1 tr.row) := by
    have h := congrArg (fun l => l[d.index.val]?) (station_view d word side col tr piece)
    have hx' : ((Tile.Construction.Family.Select.oddData side).elbow.slots tr.row.b
        tr.row.bp)[d.index.val]? = some x := hx
    simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,
      station,List.getElem?_map,hx',Option.map_some] at h
    exact Option.some.inj h
  have turn : d.frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    have h := d.frame_eq
    simpa only [piece,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hlocal : d.localMove.1 = Position.translate O x.1 := by
    simp only [Occurrence.localMove,piece,SourcePiece.moves,odd_data,List.getElem_map]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr d.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at bond
  have tileCurrent : d.tile = renderSelect side true (D.tile x.2.1 tr.row) :=
      congrArg Prod.snd current
  rw [tileCurrent] at bond
  have hr : tr.row ∈ D.rows := by simpa only [odd_data] using tr.row_mem
  obtain ⟨e,he,recv⟩ := Tile.Construction.Odd.CbpRegistration.contact_numeric side tr.row hr
      d.index.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : d.frame.direction e = (raw.parent c).direction.opposite := by
    rw [frame_direction side d.frame turn]
    exact he.symm
  have native : (history.placement c).position = d.frame.place
      (Position.translate O (nbr x.1 e)) := by
    have curPos : d.position = d.frame.place (Position.translate O x.1) := congrArg Prod.fst current
    rw [position,curPos,← dir,frame_nbr]
  rcases recv with ⟨first,rfl⟩ | ⟨v,hv,other⟩
  · have head := Tile.Construction.Odd.CbpRegistration.Elbow.head side tr.row.b tr.row.bp
    rw [first] at hx
    rw [List.head?_eq_getElem?] at head
    have xhead : x = (pos (-1) 1 1,D.luKind,Mode.plain) :=
      (Option.some.inj (head.symm.trans hx)).symm
    have producer : nbr x.1 zm = pos (-1) 1 0 := by
      rw [xhead]
      change nbr (pos (-1) 1 1) zm = pos (-1) 1 0
      decide
    exact (producer_occupied T c hc p hp d registered word side col tr piece free
      (by simpa only [producer] using native)).elim
  · by_cases reset : nbr x.1 e = pos 31 2 0
    · right
      exact reset_of_numeric T c hc p hp hpar d registered word side col tr piece
        x hx e v hv native other dir.symm reset
    · left
      have cert := actual_numeric_route T p (hc ▸ hp) d registered word side col tr piece
      have hi : d.index.val+1 < (route D tr.row false).length := by
        change d.index.val < (D.slots tr.row.b tr.row.bp).length at bound
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega
      obtain ⟨out,step⟩ := route_at (route D tr.row false) _ cert d.index.val hi
      have cur : (route D tr.row false)[d.index.val]'(by omega) = (x.1,D.tile x.2.1 tr.row) := by
        have opt : (route D tr.row false)[d.index.val]? = some (x.1,D.tile x.2.1 tr.row) := by
          unfold route
          rw [List.getElem?_append_left (by simpa only [station,List.length_map] using bound)]
          simp only [station,List.getElem?_map]
          have hx' : (D.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
          rw [hx']
          rfl
        rw [List.getElem?_eq_getElem (by omega)] at opt
        exact Option.some.inj opt
      rw [cur] at step
      have incoming : v ∈
          indexedIncoming (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side)
          (selIndex (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side))
          (D.tile x.2.1 tr.row) e := by
        rw [exactAt_selIndex (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side) rfl _
            e]
        exact hv
      have forced : e = out := by
        by_contra neq
        rcases step.other e neq with occupied | empty
        · apply occupied_excluded T c hc p hp d registered word side col tr piece free
            (nbr x.1 e) reset _ native
          change _ ∈ (occList tr.row.b false).toFinset ∪
            (((station D tr.row ++ [D.exitMove false (pos 31 1 0) tr.row]).take d.index.val).map
                Prod.fst).toFinset at occupied
          rw [List.take_append_of_le_length (by simpa only [station,List.length_map] using
                                                  Nat.le_of_lt bound)] at occupied
          exact occupied
        · rw [empty] at incoming
          exact Finset.notMem_empty _ incoming
      subst e
      have target : v = ((route D tr.row false)[d.index.val+1]'hi).2 := by
        rw [step.receivers,Entry.tiles] at incoming
        exact Finset.mem_singleton.mp incoming
      refine ⟨out,?_,?_,?_,dir.symm⟩
      · simpa only [physicalMove,Prod.fst,step.position] using native
      · rw [other,target]
      · rw [hlocal]
        have h := congrArg (Position.translate O) step.position
        simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using h

/-- Internal join assembly; the actual receiver theorem must discharge
the exact next tuple before any final raw admission claim. -/
private theorem node_of_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col tr)
    (nextStep : (∃ out : Direction 3,
      let next := (route (Tile.Construction.Family.Select.oddData side).elbow tr.row
          false)[d.index.val+1]'(by
        have hi := d.index.isLt
        simp only [piece,SourcePiece.moves,List.length_map,odd_data] at hi
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega)
      (history.placement c).position = (physicalMove side d.frame
        (cbpStationOrigin side true word.bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin side true word.bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out) ∨
    (col.val+1=word.bits.length ∧ d.index.val+1=(d.source.moves d.frame.turn).length ∧
      (cbpData side true).keyOf tr.row.t=3 ∧
      (history.placement c).position = d.frame.place
        (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos 31 2 0)) ∧
      (history.placement c).tile = renderSelect side true
          ((Tile.Construction.Family.Select.oddData side).elbow.head 3) ∧
      (raw.parent c).direction.opposite = d.frame.direction yp)) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  let D := (Tile.Construction.Family.Select.oddData side).elbow
  let O := cbpStationOrigin side true word.bits.length col.val
  have turn : d.frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    have h := d.frame_eq
    simpa only [piece,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have nonempty : word.bits ≠ [] := by simpa only [piece,SourcePiece.context] using d.nonemptyWord
  have before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p := by
    simpa only [registered] using (prevOf T c hc p hp).choice_bound
  obtain ⟨_,_,originalBond,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp
      hpar
  rw [registered] at originalBond
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at originalBond
  rcases nextStep with normal | reset
  · obtain ⟨out,hpos,htile,hadj,hdir⟩ := normal
    rw [hdir] at originalBond
    have bound : d.index.val < (station D tr.row).length := by
      have h := d.index.isLt
      simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using h
    by_cases next : d.index.val+1 < (d.source.moves d.frame.turn).length
    · obtain ⟨a,href,hparent,same,frame,index,chstep⟩ := serial_child d (.birth (history.rank c)) next (by
        intro hit
        simp only [piece,SourcePiece.choiceReached] at hit ⊢
        exact take_choice_mono _ _ _ (by omega) hit)
      have view := view_at a word side col tr (same.trans piece)
      have hnext : d.index.val+1 < (station D tr.row).length := by
        simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using
            next
      have eqNext : (route D tr.row false)[d.index.val+1]'(by
          simp only [route,List.length_append,List.length_singleton]; omega) =
          (station D tr.row)[d.index.val+1]'hnext := List.getElem_append_left hnext
      rw [eqNext] at hpos htile hadj
      have av : (a.position,a.tile) = physicalMove side d.frame O
          ((station D tr.row)[d.index.val+1]'hnext) := by simpa only [index,frame] using view
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) :=
        av.trans (Prod.ext hpos.symm htile.symm)
      have localA : a.localMove.1 = Position.translate O
          ((station D tr.row)[d.index.val+1]'hnext).1 := by
        simp only [Occurrence.localMove,same,piece,SourcePiece.moves,odd_data,frame,index,
          station,List.getElem_map]
        rfl
      have pred : a.predecessorLocal = d.localMove.1 := by
        simp only [Occurrence.predecessorLocal,index,show d.index.val+1 ≠ 0 from by omega,
          same,frame,Nat.add_sub_cancel,Occurrence.localMove]
        rfl
      have succ := successor_of_node d a (.serial d a same.symm frame.symm index chstep)
        hparent frame pred out (localA ▸ hadj) (by
          have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
          rw [eq]
          exact originalBond)
      exact ⟨a,succ,href,hparent,serial_bound d a word side col tr piece same frame index chstep
        c p hp href before node,node⟩
    · have last : d.index.val+1 = (d.source.moves d.frame.turn).length := by have := d.index.isLt; omega
      have lastS : d.index.val+1 = (station D tr.row).length := by
        simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using
            last
      have exitNext : (route D tr.row false)[d.index.val+1]'(by
          simp only [route,List.length_append,List.length_singleton]; omega) =
          D.exitMove false (pos 31 1 0) tr.row := by
        simp only [route,lastS,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,
            List.getElem_cons_zero]
      rw [exitNext] at hpos htile hadj
      have fork := station_last_position d word side col tr piece last
      have notLast : col.val+1 ≠ word.bits.length := by
        intro colLast
        obtain ⟨_,_,_,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
        rw [registered] at free
        apply free
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed)
          d word side col tr piece
        rw [hpos]
        simpa only [physicalMove,Data.exitMove,Bool.false_eq_true,ite_false,exitGuard,colLast,
            decide_true,ite_true,
          show nbr (pos 31 1 0) zp = pos 31 1 1 from by decide] using block
      have nextCol : col.val+1 < word.bits.length := by have := col.isLt; omega
      let col' : Fin word.bits.length := ⟨col.val+1,nextCol⟩
      obtain ⟨root,bay,bits⟩ := tower_word T p (hc ▸ hp) d registered word side col tr piece
      obtain ⟨tr',control,written⟩ := next_trace word side col tr
        (active_of_word word side root bay bits) nextCol
      let P := SourcePiece.outStation word side true col' tr'
      have head := Tile.Construction.Odd.CbpRegistration.Elbow.head side tr'.row.b tr'.row.bp
      have hlen : 0 < (P.moves d.frame.turn).length := by
        obtain ⟨x,hx,_,_⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side true).head
            tr'.row.b tr'.row.bp
        have := List.length_pos_of_mem (List.mem_of_mem_head? hx)
        simpa only [P,SourcePiece.moves,List.length_map] using this
      have choice : (none : Option EntryRef).isSome = P.choiceReached 0 := by
        change false = (((cbpData side true).slots tr'.row.b tr'.row.bp).take 1).any _
        have hh : ((cbpData side true).slots tr'.row.b tr'.row.bp).head? =
            some (pos (-1) 1 1,(cbpData side true).luKind,Mode.plain) := by
          simpa only [odd_data] using head
        cases hx : (cbpData side true).slots tr'.row.b tr'.row.bp with
        | nil => simp [hx] at hh
        | cons x xs =>
          simp only [hx,List.head?_cons,Option.some.injEq] at hh
          rw [hh]
          rfl
      let a : Occurrence :=
        {ref:=.birth (history.rank c),parent:=d.ref,source:=P,frame:=d.frame,
         frame_eq:=turn,nonemptyWord:=nonempty,index:=⟨0,hlen⟩,choice:=none,choice_eq:=choice}
      rw [List.head?_eq_getElem?] at head
      have alocal : a.localMove = (Position.translate
          (cbpStationOrigin side true word.bits.length col'.val) (pos (-1) 1 1),
          renderSelect side true (D.luTile tr.row.t)) := by
        have tstate : tr'.row.s = tr.row.t := tr'.source_eq.trans control
        simp only [a,P,Occurrence.localMove,SourcePiece.moves,odd_data,List.getElem_map]
        have hx : (D.slots tr'.row.b tr'.row.bp)[0]'(by
            have := a.index.isLt
            simpa only [a,P,SourcePiece.moves,List.length_map,odd_data] using this) =
            (pos (-1) 1 1,D.luKind,Mode.plain) :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans head)
        rw [hx,Tile.Construction.Odd.CbpRegistration.Elbow.tile_lu side tr'.row,tstate]
        rfl
      have launchPos : Position.translate
          (cbpStationOrigin side true word.bits.length col'.val) (pos (-1) 1 1) =
          Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        have cell : (D.exitMove false (pos 31 1 0) tr.row).1 = pos 31 1 1 := by
          change nbr (pos 31 1 0) zp = pos 31 1 1
          decide
        rw [cell]
        dsimp only [O]
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val side true _ col'.val col'.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val side true _ col.val col.isLt]
        funext axis
        fin_cases axis <;> simp [col',Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have localPos : a.localMove.1 = Position.translate O
          (D.exitMove false (pos 31 1 0) tr.row).1 := by
        rw [alocal,launchPos]
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change d.frame.place a.localMove.1 = _
          rw [localPos]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,P,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer]
        exact (Tile.Construction.Tower.PredCell.cbp_next_column_cell side true _ col.val
            nextCol).symm
      have graph : SourceGraph d a := .join d a (by
          rw [piece]; exact .outNext word side true col col' tr tr' rfl control written)
        rfl last rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.JoinChoice,piece,a,
            P])
      have succ := successor_of_node d a graph rfl rfl pred out (localPos ▸ hadj) (by
        have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [eq]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,Tile.Construction.Select.SeamLifts.outgoing_none_bound a c rfl rfl,node⟩
  · obtain ⟨colLast,last,live,hpos,htile,hdir⟩ := reset
    rw [hdir] at originalBond
    let ex : OutExit word side true := ⟨col,colLast,tr,live⟩
    have reached : d.choice.isSome = true :=
      Tile.Construction.Tower.ChoiceCut.outgoing_last_choice d word side true col tr piece last
    let a : Occurrence :=
      {ref:=.birth (history.rank c),parent:=d.ref,source:=.outExtra word side true ex,
       frame:=d.frame,frame_eq:=turn,nonemptyWord:=nonempty,
       index:=⟨0,by simp only [SourcePiece.moves,List.length_singleton]; omega⟩,
       choice:=d.choice,choice_eq:=reached}
    have alocal : a.localMove = (Position.translate O (pos 31 2 0),
        renderSelect side true (D.head 3)) := by
      have colIndex : col.val = word.bits.length-1 := by omega
      have liveD : (Tile.Construction.Family.Select.oddData side).elbow.keyOf tr.row.t = 3 := by
          simpa only [odd_data] using live
      simp only [a,Occurrence.localMove,SourcePiece.moves,List.getElem_cons_zero,ex,
        odd_data,liveD,Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,O,colIndex]
      rfl
    have node : (a.position,a.tile) = ((history.placement c).position,
        (history.placement c).tile) := by
      apply Prod.ext
      · change d.frame.place a.localMove.1 = _
        rw [alocal]
        exact hpos.symm
      · change a.localMove.2 = _
        rw [alocal]
        exact htile.symm
    have fork := station_last_position d word side col tr piece last
    have pred : a.predecessorLocal = d.localMove.1 := by
      rw [fork]
      simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,ex]
      have colIndex : col.val = word.bits.length-1 := by omega
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,colIndex]
      rfl
    have adj : nbr d.localMove.1 yp = a.localMove.1 := by
      rw [fork,alocal]
      have step : nbr (pos 31 1 0) yp = pos 31 2 0 := by decide
      simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using
        congrArg (Position.translate O) step
    have graph : SourceGraph d a := .join d a
      (by rw [piece]; exact .outReset word side true ex) rfl last rfl
          (by simp only [Tile.Construction.Passes.Out.OutgoingSource.JoinChoice,piece,a])
    have succ := successor_of_node d a graph rfl rfl pred yp adj (by
      have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
      rw [eq]
      exact originalBond)
    exact ⟨a,succ,rfl,rfl,inherited_bound d a word side ex piece rfl rfl rfl c p hp rfl before,node⟩



/-- Complete original odd OUT station successor with its actual source and choice. -/
theorem odd_out_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col
        tr) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  exact node_of_next T c hc p hp hpar d registered word side col tr piece
    (actual_next T c hc p hp hpar d registered word side col tr piece)

theorem raw_odd_out_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (col : Fin word.bits.length)
    (tr : OutColumn side odd word.bits col) (piece : d.source = .outStation word side odd col tr)
    (isOdd : odd = true) : Admitted raw c (prevOf T c hc) := by
  subst odd
  obtain ⟨a,succ,self,parent,bound,node⟩ := odd_out_station_node T c hc p hp hpar
    d registered word side col tr piece
  have oldref := (prevOf T c hc p hp).choice_bound
  rw [registered] at oldref
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.outgoing a) node bound trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact parent.trans oldref.1
  · rw [registered]
    exact AuthSourceEdge.outgoing d a succ
  · intro d h
    cases h


/-- Both original OUT station parities, with no receiver or activity premise. -/
theorem raw_out_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (col : Fin word.bits.length)
    (tr : OutColumn side odd word.bits col) (piece : d.source = .outStation word side odd col tr) :
        Admitted raw c (prevOf T c hc) := by
  cases odd with
  | false =>
    exact Tile.Construction.Head.EvenOutRegistration.raw_even_out_station_admitted raw T c hc p hp
        hpar
      d registered word side false col tr piece rfl
  | true =>
    exact raw_odd_out_station_admitted raw T c hc p hp hpar
      d registered word side true col tr piece rfl

end
end Tile.Construction.Odd.OutRegistration

#check @Tile.Construction.Odd.OutRegistration.actual_numeric_route
#print axioms Tile.Construction.Odd.OutRegistration.actual_numeric_route

#check @Tile.Construction.Odd.OutRegistration.node_of_next
#print axioms Tile.Construction.Odd.OutRegistration.node_of_next

#check @Tile.Construction.Odd.OutRegistration.producer_occupied
#print axioms Tile.Construction.Odd.OutRegistration.producer_occupied

#check @Tile.Construction.Odd.OutRegistration.occupied_excluded
#print axioms Tile.Construction.Odd.OutRegistration.occupied_excluded

#check @Tile.Construction.Odd.OutRegistration.last_bterm_key
#print axioms Tile.Construction.Odd.OutRegistration.last_bterm_key

#check @Tile.Construction.Odd.OutRegistration.next_trace
#print axioms Tile.Construction.Odd.OutRegistration.next_trace

#check @Tile.Construction.Odd.OutRegistration.numeric_reset_receiver
#print axioms Tile.Construction.Odd.OutRegistration.numeric_reset_receiver

#check @Tile.Construction.Odd.OutRegistration.reset_of_numeric
#print axioms Tile.Construction.Odd.OutRegistration.reset_of_numeric

#check @Tile.Construction.Odd.OutRegistration.actual_next
#print axioms Tile.Construction.Odd.OutRegistration.actual_next

#check @Tile.Construction.Odd.OutRegistration.odd_out_station_node
#print axioms Tile.Construction.Odd.OutRegistration.odd_out_station_node

#check @Tile.Construction.Odd.OutRegistration.raw_odd_out_station_admitted
#print axioms Tile.Construction.Odd.OutRegistration.raw_odd_out_station_admitted

#check @Tile.Construction.Odd.OutRegistration.raw_out_station_admitted
#print axioms Tile.Construction.Odd.OutRegistration.raw_out_station_admitted
