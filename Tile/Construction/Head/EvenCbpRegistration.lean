/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Dispatch.ReturnRegistration
import Tile.Construction.Orientation.SelectContact
import Tile.Construction.Tower.ChoiceCut
import Tile.Construction.Passes.Cbp.Keys

/-!
# Actual even CBP station-parent registration

The original even route certificate and its whole-U* receiving fibre are
used at the actual source ordinal. The source trace, word and choice
reference are retained. The three outgoing cases are the next slot, the
next column, and the final extra. The odd station inverse is separate.

The fixed producer in a later column's route cut is its preceding column's
fork. Its occupancy is obtained from the strict Tower ancestry, rather than
being asserted to belong to the current source's `Blk`.
-/
set_option autoImplicit false

namespace Tile.Construction.Head.EvenCbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Passes.Choice
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts (Admitted admit_birth dispatch_none_bound)
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef
    CbpColumn)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch
    (Occurrence SourcePiece Root CbpExit SourceSuccessor)
open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Select.Select.Data (occList driver carried_union_parent)
open Tile.Construction.Dispatch.ReturnRegistration
    (phaseFrame_turn phase_prefix prior_mem_Blk reg_cell)

noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem even_data (side : Fin 4) :
    cbpData side false = (tab side).base.data := by
  exact (Tile.Construction.Orientation.CertSelNativeProved.tab_data side).symm

def station (D : Data) (r : Row) : List (PhysicalMove 3 Label) :=
  (D.slots r.b r.bp).map fun x => (x.1,D.tile x.2.1 r)

def route (D : Data) (r : Row) (final : Bool) : List (PhysicalMove 3 Label) :=
  station D r ++ [D.exitMove final (pos 31 1 0) r]

/-- The installed active closure determines the option at the actual
column, without assuming a completed phase at a proper prefix. -/
theorem trace_opts (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col) :
    (cbpData root.side (root.phaseParity ph.val)).opts tr.row.s tr.row.b =
      [(tr.row.bp,tr.row.t)] := by
  let M := (Tile.Construction.Align.Chain.sideTable root.side (root.phaseParity ph.val)).data
  have hm := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity ph.val)
  obtain ⟨mask,hd,hs⟩ := Tile.Construction.Align.PaceDeterminism.phaseStart_det root ph.val
  obtain ⟨scan,marked⟩ := Tile.Construction.Passes.Out.PrefixEffect.path_scan hd
      (hm.outputPath tr.path) hs
  have run := Tile.Construction.Transport.TrunkTraces.scanRun_drop
      (Tile.Construction.Transport.TrunkTraces.phase_run root ph) col.val
  rw [List.drop_eq_getElem_cons col.isLt,scan] at run
  obtain ⟨_,opts⟩ := Tile.Construction.Passes.Out.PrefixEffect.det_sound hd marked run.2.1
  obtain ⟨o,ho,_⟩ := opts tr.row.b
  have mem := ((cbpData root.side (root.phaseParity ph.val)).mem_rows tr.row).mp tr.row_mem
  rw [hm.opts_eq,tr.source_eq,ho] at mem
  have eq : (tr.row.bp,tr.row.t) = o := by simpa using mem.2
  rw [hm.opts_eq,tr.source_eq,ho,eq]

/-- The original route obligations specialize to singleton entries at an
actual deterministic dispatch row. No new finite certificate is used. -/
theorem numeric_route (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows)
    (ho : (tab side).base.data.opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (tab side).base.data.keyOf r.t ∈ (tab side).base.data.liveKeys) :
    RouteOKC (srcSys (tab side)) (selIndex (srcSys (tab side)))
      (occList r.b final).toFinset
      ((route (tab side).base.data r final).map fun m => (m,none)) := by
  have hs : r.s < (tab side).base.data.n := (((tab side).base.data.mem_rows r).mp hr).1
  have hp : (tab side).base.data.pick r.s r.b false = (r.bp,r.t) :=
      Tile.Construction.Passes.Out.PrefixEffect.pick_of_single ho
  have row : (tab side).base.data.rowOf r.s r.b false = r := by
    cases r
    simp only [Data.rowOf,hp]
  have alt : (tab side).base.data.altOf r.s r.b false = none := by
    simp [Data.altOf,ho]
  have h := (srcSys_obligations (tab side)).route ⟨r.s,hs⟩ (r.b,false) final (by
    intro hf
    simpa only [driver,hp,decide_eq_true_eq] using live hf)
  simp only [driver,hp,row,alt,carried_union_parent] at h
  have entry : (tab side).base.data.slotEntry r none =
      (fun x : Slot => ((x.1,(tab side).base.data.tile x.2.1 r),none)) := by
    funext x
    dsimp only [Data.slotEntry]
    simp only [ite_self]
  rw [entry] at h
  simpa only [route,station,List.map_append,List.map_singleton,List.map_map,
    Function.comp_def] using h

/-- Extract a local step at an arbitrary ordinal, retaining exactly the
initial cut and the earlier entries. -/
theorem route_at {S : System 3 Label} {ix : PortIndex 3 Label}
    (l : List (PhysicalMove 3 Label)) (occ : Finset (Position 3))
    (h : RouteOKC S ix occ (l.map fun m => (m,none)))
    (j : Nat) (hj : j+1 < l.length) :
    ∃ out, LocalStepC S ix
      (occ ∪ ((l.take j).map Prod.fst).toFinset)
      (l[j]'(by omega)) out ((l[j+1]'hj),none) := by
  induction l generalizing occ j with
  | nil => simp at hj
  | cons x xs ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      obtain ⟨step,rest⟩ := h
      cases j with
      | zero => simpa using step
      | succ j =>
        have htail : j+1 < (y::ys).length := by simp only [List.length_cons] at hj ⊢; omega
        obtain ⟨out,ho⟩ := ih (insert x.1 occ) rest j htail
        refine ⟨out,?_⟩
        have cut : insert x.1 occ ∪ (((y::ys).take j).map Prod.fst).toFinset =
            occ ∪ (((x::y::ys).take (j+1)).map Prod.fst).toFinset := by
          ext p
          simp [List.take_succ_cons,or_assoc,or_left_comm,or_comm]
        simpa only [List.getElem_cons_succ,cut] using ho

theorem frame_nbr (f : NativeFrame) (offset p : Position 3) (e : Direction 3) :
    nbr (f.place (Position.translate offset p)) (f.direction e) =
      f.place (Position.translate offset (nbr p e)) := by
  change nbr (f.place (Position.translate offset p))
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
  rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
  congr 1
  funext a
  simp [nbr,Position.translate_apply,add_comm,add_left_comm,add_assoc]

theorem frame_direction (side : Fin 4) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (e : Direction 3) :
    f.direction e = σk side e := by rw [NativeFrame.direction,hf]; rfl

/-- Pull an actual whole-stock contact back into the exact numeric source
fibre. The initial LU input is returned explicitly for vacancy exclusion. -/
theorem contact_numeric (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots r.b r.bp)[j]? = some x)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderSelect side false ((tab side).base.data.tile x.2.1 r)) other e) :
    ∃ d : Direction 3, e = σk side d ∧
      ((j = 0 ∧ d = zm) ∨ ∃ v,
        v ∈ incomingTiles (srcSys (tab side)) ((tab side).base.data.tile x.2.1 r) d ∧
        other = renderSelect side false v) := by
  let perm := Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)
  let d := perm.symm e
  have he : σk side d = e := Equiv.apply_symm_apply perm e
  refine ⟨d,he.symm,?_⟩
  by_cases entry : j = 0 ∧ d = zm
  · exact Or.inl entry
  right
  obtain ⟨label,hface,hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  rw [← he,render_face] at hface
  obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hface
  obtain ⟨a,ha⟩ := Tile.Construction.Orientation.SelectOccurrence.rowOf_exists _ (tab side).base.wf
      r hr
  have hbp : ((tab side).base.data.pick r.s r.b a).1 = r.bp := congrArg Row.bp ha
  have fibre := Tile.Construction.Orientation.SelectFibre.slot_star_fibre side
    ⟨r.s,(((tab side).base.data.mem_rows r).mp hr).1⟩ r.b a j x
    (by simpa only [hbp] using hx) d l (by simpa only [ha] using hl) entry
  have mem : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (σk side d).opposite
      (some (Tile.Construction.Select.Fibres.rlab side l)) := by
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨stock,?_⟩
    simpa only [he,← hlabel,Tile.Construction.Select.Fibres.rlab] using hother
  rw [fibre] at mem
  obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp mem
  exact ⟨v,by simpa only [ha] using hv,hvEq.symm⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem strip_mem (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (need : Need)
    (mem : need ∈ strip (root.phaseWord ph.val) (root.phaseFrame ph.val)) :
    need.position ∈ (AuthSource.dispatch d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have st : stage (AuthSource.dispatch d : AuthSource code hcode hseed) =
      some (.dispatch root (.cbp ph)) := by simp only [stage,piece]
  rw [st]
  exact List.mem_map.mpr ⟨need,(by simpa only [Option.elim_some,needs] using mem),rfl⟩

theorem station_last_position (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (last : d.index.val+1 = d.source.moves.length) :
    d.localMove.1 = Position.translate
      (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length
          col.val)
      (pos 31 1 0) := by
  have hl := Tile.Construction.Tower.PredCell.cbp_last_slot root.side (root.phaseParity ph.val)
      tr.row.b tr.row.bp
  have hi : d.index.val+1 = ((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b
      tr.row.bp).length := by
    simpa only [piece,SourcePiece.moves,List.length_map] using last
  have hx := Tile.Construction.Tower.PredCell.cell_of_last hl d.index.val hi
  simp only [Occurrence.localMove,piece,SourcePiece.moves,List.getElem_map,hx]
  rfl


/-- The initial producer of a later column is an actual earlier fork.
It is not generally an element of the current station's source prior. -/
theorem producer_occupied (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c) (d : Occurrence)
    (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (free : (history.placement c).position ∉
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk)
    (atCell : (history.placement c).position = (root.phaseFrame ph.val).place
      (Position.translate (cbpStationOrigin root.side (root.phaseParity ph.val)
        (root.phaseWord ph.val).bits.length col.val) (pos (-1) 1 0))) : False := by
  by_cases first : col.val = 0
  · have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece
      ⟨.parent,(root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩
      (by simp [strip])
    apply free
    rw [first,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero] at atCell
    rw [atCell]
    simpa only [Position.translate,zero_add,Tile.Construction.Passes.Cbp.StationLinks.tpos] using hm
  · obtain ⟨last,ph',col',tr',reg,ps,hph,hcol,hlast⟩ :=
      Tile.Construction.Dispatch.GuideOccupied.station_anc T (history.rank p) p (hc ▸ hp) rfl d
        registered root ph col tr piece (col.val-1) (by omega)
    apply reg_cell T c hc last reg
    have frame : last.frame = root.phaseFrame ph'.val := by
        simp only [Occurrence.frame,ps,SourcePiece.frame]
    have lastpos : last.position = (root.phaseFrame ph'.val).place
        (Position.translate (cbpStationOrigin root.side (root.phaseParity ph'.val)
          (root.phaseWord ph'.val).bits.length col'.val) (pos 31 1 0)) := by
      change last.frame.place last.localMove.1 = _
      rw [frame,station_last_position last root ph' col' tr' ps hlast]
    rw [lastpos]
    simp only [hph,hcol]
    rw [atCell]
    congr 1
    have step := Tile.Construction.Tower.PredCell.cbp_next_column_cell root.side
        (root.phaseParity ph.val)
      (root.phaseWord ph.val).bits.length (col.val-1) (by omega)
    simpa only [show col.val-1+1=col.val from by omega,
        Tile.Construction.Passes.Cbp.StationLinks.tpos] using step

private def physicalMove (side : Fin 4) (f : NativeFrame) (offset : Position 3)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (f.place (Position.translate offset m.1),renderSelect side false m.2)

private theorem station_view (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (even : root.phaseParity ph.val = false) :
    (d.source.moves.map fun m => (d.frame.place m.1,m.2)) =
      (station (tab root.side).base.data tr.row).map
        (physicalMove root.side (root.phaseFrame ph.val)
          (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val)) := by
  simp only [Occurrence.frame,piece,SourcePiece.frame,SourcePiece.moves,even,even_data,
    station,List.map_map,physicalMove]
  rfl

private theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false)
    (free : (history.placement c).position ∉
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (occupied : q ∈ (occList tr.row.b (decide (col.val+1 =
        (root.phaseWord ph.val).bits.length))).toFinset ∪
      (((station (tab root.side).base.data tr.row).take d.index.val).map Prod.fst).toFinset)
    (atCell : (history.placement c).position = (root.phaseFrame ph.val).place
      (Position.translate (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length
          col.val) q)) : False := by
  rcases Finset.mem_union.mp occupied with hcut | hprior
  · simp only [occList,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hcut
    rcases hcut with rfl | rfl | rfl
    · exact producer_occupied T c hc p hp d registered root ph col tr piece free
        (by simpa only [even] using atCell)
    · apply free
      have mem : (⟨.read col.val ((root.phaseWord ph.val).bits.get col),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord ph.val).bits.get
                col)))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _
          mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,tr.read_eq]
      rfl
    · apply free
      have mem : (⟨.exit col.val (decide (col.val+1 = (root.phaseWord ph.val).bits.length)),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.exitGuard
              (decide (col.val+1 = (root.phaseWord ph.val).bits.length))))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _
          mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
      rfl
  · apply free
    rw [atCell]
    apply prior_mem_Blk
    obtain ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp hprior)
    have view := station_view d root ph col tr piece even
    have taken := congrArg (fun l => (l.take d.index.val).map Prod.fst) view
    simp only [← List.map_take,List.map_map] at taken
    change _ ∈ ((d.source.moves.take d.index.val).map
      (Prod.fst ∘ fun m => (d.frame.place m.1,m.2)))
    rw [taken]
    refine List.mem_map.mpr ⟨m,hm,?_⟩
    simp only [Function.comp_apply,physicalMove,Prod.fst,hq]

theorem last_live (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (last : col.val+1 = (root.phaseWord ph.val).bits.length) :
    (cbpData root.side (root.phaseParity ph.val)).keyOf tr.row.t =
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId (root.phaseKey ph.val) := by
  have same : col = (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).column := by
    apply Fin.ext
    have := (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).final
    omega
  rw [Tile.Construction.Align.PaceDeterminism.column_row root ph col tr,same]
  exact (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).live

private theorem key_live (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (hkey : key = .align ∨ key = .pace ∨ key = .fup) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId key ∈
        (cbpData side odd).liveKeys := by
  rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
  rcases hkey with
      rfl | rfl | rfl <;> simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]

private theorem phase_key (root : Root) (ph : Nat) :
    root.phaseKey ph = .align ∨ root.phaseKey ph = .pace ∨ root.phaseKey ph = .fup := by
  unfold Root.phaseKey
  split_ifs <;> simp

/-- The actual raw child is the complete next move of the original numeric
route, including its correct final/nonfinal exit. -/
private theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    let D := (tab root.side).base.data
    let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
    ∃ out : Direction 3,
      let i := d.index.val
      let next := (route D tr.row final)[i+1]'(by
        have len : d.source.moves.length =
            ((tab root.side).base.data.slots tr.row.b tr.row.bp).length := by
          rw [piece]
          simp only [SourcePiece.moves,List.length_map,even,even_data]
        have hi : d.index.val < ((tab root.side).base.data.slots tr.row.b tr.row.bp).length :=
          lt_of_lt_of_eq d.index.isLt len
        simpa only [D,i,route,station,List.length_append,List.length_map,List.length_singleton]
          using Nat.add_lt_add_right hi 1)
      (history.placement c).position = (physicalMove root.side (root.phaseFrame ph.val)
        (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect root.side false next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out := by
  dsimp only
  let D := (tab root.side).base.data
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  let slots := D.slots tr.row.b tr.row.bp
  let O := cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val
  let F := root.phaseFrame ph.val
  have bound : d.index.val < slots.length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even,even_data] using hi
  let x := slots[d.index.val]'bound
  have hx : slots[d.index.val]? = some x := List.getElem?_eq_getElem bound
  have view := station_view d root ph col tr piece even
  have current : (d.position,d.tile) = physicalMove root.side F O
      (x.1,D.tile x.2.1 tr.row) := by
    have h := congrArg (fun l => l[d.index.val]?) view
    have hx' : ((tab root.side).base.data.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
    simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,
      station,List.getElem?_map,hx',Option.map_some] at h
    exact Option.some.inj h
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have hlocal : d.localMove.1 = Position.translate O x.1 := by
    simp only [Occurrence.localMove,piece,SourcePiece.moves,even,even_data,List.getElem_map]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr d.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at bond
  have tileCurrent : d.tile = renderSelect root.side false (D.tile x.2.1 tr.row) :=
      congrArg Prod.snd current
  rw [tileCurrent] at bond
  have hr : tr.row ∈ D.rows := by simpa only [even,even_data] using tr.row_mem
  obtain ⟨e,he,hrecv⟩ := contact_numeric root.side tr.row hr d.index.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : d.frame.direction e = (raw.parent c).direction.opposite := by
    rw [fr,frame_direction root.side F (phaseFrame_turn root ph.val)]
    exact he.symm
  have native : (history.placement c).position = F.place (Position.translate O (nbr x.1 e)) := by
    have posCurrent : d.position = F.place (Position.translate O x.1) := congrArg Prod.fst current
    rw [position,posCurrent]
    change nbr (F.place (Position.translate O x.1)) _ = _
    rw [← dir,fr,frame_nbr]
  rcases hrecv with ⟨first,rfl⟩ | ⟨v,hv,htile⟩
  · have head := (tab root.side).base.wf.head tr.row.b tr.row.bp
    rw [first] at hx
    rw [List.head?_eq_getElem?] at head
    have xhead : x = (pos (-1) 1 1,D.luKind,Mode.plain) := by
      exact (Option.some.inj (head.symm.trans hx)).symm
    have prod : nbr x.1 zm = pos (-1) 1 0 := by
      rw [xhead]
      change nbr (pos (-1) 1 1) zm = pos (-1) 1 0
      decide
    exact (producer_occupied T c hc p hp d registered root ph col tr piece free
      (by simpa only [prod,even] using native)).elim
  · have opts : D.opts tr.row.s tr.row.b = [(tr.row.bp,tr.row.t)] := by
      simpa only [even,even_data] using trace_opts root ph col tr
    have live : final = true → D.keyOf tr.row.t ∈ D.liveKeys := by
      intro hf
      have last : col.val+1 = (root.phaseWord ph.val).bits.length := of_decide_eq_true hf
      rw [show D.keyOf tr.row.t = Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId
          (root.phaseKey ph.val) by
        simpa only [even,even_data] using last_live root ph col tr last]
      simpa only [even,even_data] using key_live root.side (root.phaseParity ph.val)
        (root.phaseKey ph.val) (phase_key root ph.val)
    have cert := numeric_route root.side tr.row hr opts final live
    have hi : d.index.val+1 < (route D tr.row final).length := by
      change d.index.val < (D.slots tr.row.b tr.row.bp).length at bound
      simp only [route,station,List.length_append,List.length_map,List.length_singleton]
      omega
    obtain ⟨out,step⟩ := route_at (route D tr.row final) _ cert d.index.val hi
    have cur : (route D tr.row final)[d.index.val]'(by omega) = (x.1,D.tile x.2.1 tr.row) := by
      have opt : (route D tr.row final)[d.index.val]? = some (x.1,D.tile x.2.1 tr.row) := by
        unfold route
        rw [List.getElem?_append_left (by simpa only [station,List.length_map] using bound)]
        simp only [station,List.getElem?_map]
        have hx' : (D.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
        rw [hx']
        rfl
      rw [List.getElem?_eq_getElem (by omega)] at opt
      exact Option.some.inj opt
    rw [cur] at step
    have incoming : v ∈ indexedIncoming (srcSys (tab root.side))
        (selIndex (srcSys (tab root.side))) (D.tile x.2.1 tr.row) e := by
      rw [(exactAt_selIndex (srcSys (tab root.side)) rfl _ e)]
      exact hv
    have forced : e = out := by
      by_contra notOut
      rcases step.other e notOut with occupied | empty
      · apply occupied_excluded T c hc p hp d registered root ph col tr piece even free
          (nbr x.1 e) _ native
        change _ ∈ (occList tr.row.b final).toFinset ∪
          (((station D tr.row ++ [D.exitMove final (pos 31 1 0) tr.row]).take d.index.val).map
              Prod.fst).toFinset at occupied
        rw [List.take_append_of_le_length (by simpa only [station,List.length_map] using
                                                Nat.le_of_lt bound)] at occupied
        exact occupied
      · rw [empty] at incoming
        exact Finset.notMem_empty _ incoming
    subst e
    have target : v = ((route D tr.row final)[d.index.val+1]'hi).2 := by
      rw [step.receivers,Entry.tiles] at incoming
      exact Finset.mem_singleton.mp incoming
    refine ⟨out,?_,?_,?_,dir.symm⟩
    · simpa only [physicalMove,Prod.fst,step.position] using native
    · rw [htile,target]
    · rw [hlocal]
      have h := congrArg (Position.translate O) step.position
      simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using h

/-- Source geometry plus the actual positive birth bond gives every field
of the original successor record, including the exact child's input. -/
theorem successor_of_node (before after : Occurrence)
    (graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph before after)
    (parent : after.parent = before.ref) (frame : after.frame = before.frame)
    (pred : after.predecessorLocal = before.localMove.1)
    (out : Direction 3) (adj : nbr before.localMove.1 out = after.localMove.1)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        before.tile after.tile
      (before.frame.direction out)) : SourceSuccessor before after := by
  have reverse : nbr after.localMove.1 out.opposite = before.localMove.1 := by
    rw [← adj]
    exact nbr_nbr_opposite _ _
  have input : after.inputFace = before.frame.direction out.opposite := by
    unfold Occurrence.inputFace
    rw [frame,pred,Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
  have opp : before.frame.direction out.opposite = (before.frame.direction out).opposite :=
    QuarterTurn.rotateDirection_opposite _ out
  obtain ⟨l,hp,hc⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  refine ⟨graph,parent,?_,?_,l,?_,?_⟩
  · simp only [Occurrence.position,Occurrence.predecessorPosition,frame,pred]
  · rw [input,Occurrence.position,frame]
    change nbr (before.frame.place after.localMove.1)
      (Tile.Construction.Family.OwnedFrame.turnJ before.frame.turn out.opposite) =
          before.frame.place before.localMove.1
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,reverse]
  · rw [input,opp]
    exact hc
  · rw [input,opp,Direction.opposite_opposite]
    exact hp
theorem take_choice_mono (xs : List Slot) (i j : Nat) (hij : i ≤ j)
    (h : (xs.take i).any Tile.Construction.Tower.ChoiceCut.isChoice = true) :
    (xs.take j).any Tile.Construction.Tower.ChoiceCut.isChoice = true := by
  apply Tile.Construction.Tower.ChoiceCut.any_of_take (xs.take j) i
  simpa only [List.take_take,Nat.min_eq_left hij] using h

theorem serial_child (d : Occurrence) (ref : EntryRef)
    (next : d.index.val+1 < d.source.moves.length)
    (mono : d.source.choiceReached d.index.val = true →
      d.source.choiceReached (d.index.val+1) = true) :
    ∃ a : Occurrence, a.ref = ref ∧ a.parent = d.ref ∧ a.source = d.source ∧
      a.index.val = d.index.val+1 ∧ Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
          d a := by
  let ch : Option EntryRef := match d.choice with
    | some old => some old
    | none => if d.source.choiceReached (d.index.val+1) then some ref else none
  have eq : ch.isSome = d.source.choiceReached (d.index.val+1) := by
    cases hc : d.choice with
    | none => simp only [ch,hc]; cases d.source.choiceReached (d.index.val+1) <;> rfl
    | some old =>
      have reached : d.source.choiceReached d.index.val = true := by
        simpa only [hc,Option.isSome_some] using d.choice_eq.symm
      simpa only [ch,hc,Option.isSome_some] using (mono reached).symm
  let a : Occurrence := ⟨ref,d.ref,d.source,⟨d.index.val+1,next⟩,ch,eq⟩
  refine ⟨a,rfl,rfl,rfl,rfl,?_⟩
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
  cases hc : d.choice with
  | some old => simp only [hc,a,ch]
  | none =>
    simp only [hc,a,ch]
    cases d.source.choiceReached (d.index.val+1) <;> simp

theorem serial_bound (d a : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (same : a.source = d.source) (next : a.index.val = d.index.val+1)
    (step : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep d a)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p)
    (node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile)) :
    (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,oldbind,oldpast⟩ := before
  refine ⟨href,?_,?_⟩
  · cases old : d.choice with
    | some ref =>
      have keep : a.choice = some ref := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old] using
              step
      simp only [Occurrence.ChoiceBinding,piece,old] at oldbind
      simp only [Occurrence.ChoiceBinding,same,piece,keep]
      obtain ⟨i,hi,hm,hbind⟩ := oldbind
      refine ⟨i,by omega,hm,?_⟩
      simpa only [Occurrence.frame,same,piece,SourcePiece.frame] using hbind
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old]
                  using step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · simp only [Occurrence.ChoiceBinding,none,same,piece]
      · have hit := a.choice_eq
        simp only [fresh,Option.isSome_some,same,piece] at hit
        have miss := d.choice_eq
        simp only [old,Option.isSome_none,piece] at miss
        let xs := (cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp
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
          SourcePiece.moves,Occurrence.frame,SourcePiece.frame,next,List.getElem_map]
  · intro ref hr
    cases old : d.choice with
    | some r =>
      have keep : a.choice = some r := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old] using
              step
      have eq : ref = r := Option.some.inj (hr.symm.trans keep)
      subst ref
      left
      rcases oldpast r old with past | self
      · cases r <;> first | trivial | exact lt_trans past hp
      · rw [self,oldref]
        exact hp
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old]
                  using step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · rw [none] at hr; cases hr
      · exact Or.inr (Option.some.inj (hr.symm.trans fresh))
private theorem view_at (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    (d.position,d.tile) = physicalMove root.side (root.phaseFrame ph.val)
      (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val)
      ((station (tab root.side).base.data tr.row)[d.index.val]'(by
        have h := d.index.isLt
        simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
            using h)) := by
  have h := congrArg (fun l => l[d.index.val]?) (station_view d root ph col tr piece even)
  simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,Option.map_some] at h
  have bound : d.index.val < (station (tab root.side).base.data tr.row).length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
        using hi
  rw [List.getElem?_eq_getElem bound,Option.map_some] at h
  exact Option.some.inj h


theorem inherited_bound (d a : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
        (root.phaseStart ph.val))
    (key : ex.key = root.phaseKey ph.val)
    (piece : d.source = .cbpStation root ph ex.column ex.trace)
    (child : a.source = .cbpExtra root ph ex key) (keep : a.choice = d.choice)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p) :
    (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history c := by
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
      simpa only [Occurrence.frame,piece,child,SourcePiece.frame] using hist
  · intro ref hr
    rw [keep] at hr
    left
    rcases past ref hr with old | self
    · cases ref <;> first | trivial | exact lt_trans old hp
    · rw [self,oldref]
      exact hp

/-- Complete original even CBP station node producer. All local ordinals,
columns and both fork exits are selected from the actual raw birth. -/
theorem even_cbp_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  let D := (tab root.side).base.data
  let F := root.phaseFrame ph.val
  let O := cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p := by
    simpa only [hs] using (prevOf T c hc p hp).choice_bound
  obtain ⟨out,hpos,htile,hadj,hdir⟩ := actual_next T c hc p hp hpar d hs root ph col tr piece even
  obtain ⟨_,_,originalBond,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp
      hpar
  rw [hs] at originalBond
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at originalBond
  rw [hdir] at originalBond
  have bound : d.index.val < (station D tr.row).length := by
    have h := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
        using h
  by_cases next : d.index.val+1 < d.source.moves.length
  · obtain ⟨a,href,hparent,same,index,chstep⟩ := serial_child d (.birth (history.rank c)) next (by
      intro hit
      simp only [piece,SourcePiece.choiceReached] at hit
      change (((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).take
        (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice = true at hit
      change (d.source.choiceReached (d.index.val+1)) = true
      simp only [piece,SourcePiece.choiceReached]
      exact take_choice_mono _ _ _ (by omega) hit)
    have aview := view_at a root ph col tr (same.trans piece) even
    have hnext : d.index.val+1 < (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
          using next
    have eqNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        (station D tr.row)[d.index.val+1]'hnext := List.getElem_append_left hnext
    rw [eqNext] at hpos htile hadj
    have av : (a.position,a.tile) = physicalMove root.side F O
        ((station D tr.row)[d.index.val+1]'hnext) := by simpa only [index] using aview
    have node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) :=
      av.trans (Prod.ext hpos.symm htile.symm)
    have localA : a.localMove.1 = Position.translate O
        ((station D tr.row)[d.index.val+1]'hnext).1 := by
      simp only [Occurrence.localMove,same,piece,SourcePiece.moves,even,even_data,index,
        station,List.getElem_map]
      rfl
    have pred : a.predecessorLocal = d.localMove.1 := by
      simp only [Occurrence.predecessorLocal,index,show d.index.val+1 ≠ 0 from by omega,
        same,Nat.add_sub_cancel,Occurrence.localMove]
      rfl
    have succ := successor_of_node d a (.serial d a same.symm index chstep) hparent
      (by simp only [Occurrence.frame,same]) pred out (localA ▸ hadj)
      (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
    exact ⟨a,succ,href,hparent,serial_bound d a root ph col tr piece same index chstep c p hp
      href before node,node⟩
  · have last : d.index.val+1 = d.source.moves.length := by have := d.index.isLt; omega
    have lastS : d.index.val+1 = (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
          using last
    have exitNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        D.exitMove final (pos 31 1 0) tr.row := by
      simp only [route,lastS,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,
          List.getElem_cons_zero]
    rw [exitNext] at hpos htile hadj
    have fork := station_last_position d root ph col tr piece last
    rw [even] at fork
    by_cases colLast : col.val+1 = (root.phaseWord ph.val).bits.length
    · have fin : final = true := by simp only [final,colLast,decide_true]
      rw [fin] at hpos htile hadj
      let ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
          (root.phaseStart ph.val) :=
        ⟨col,colLast,tr,root.phaseKey ph.val,last_live root ph col tr colLast⟩
      have choice : d.choice.isSome = true := Tile.Construction.Tower.ChoiceCut.dispatch_last_choice
          d root ph col tr piece last
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpExtra root ph ex rfl,
        ⟨0,by simp only [SourcePiece.moves,CbpExit.extraMoves,List.length_singleton]; omega⟩,
        d.choice,choice⟩
      have aframe : a.frame = F := rfl
      have alocal : a.localMove = (Position.translate O (D.exitMove true (pos 31 1 0) tr.row).1,
          renderSelect root.side false (D.exitMove true (pos 31 1 0) tr.row).2) := by
        simp only [a,Occurrence.localMove,SourcePiece.moves,CbpExit.extraMoves,
            List.getElem_cons_zero,
          ex,even,even_data,Data.exitMove,ite_true]
        have cell : nbr (pos 31 1 0) yp = Tile.Checker.TreeStock.pos 31 2 0 := by decide
        rw [cell]
        rfl
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,alocal]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,ex,even]
        rfl
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpReset root ph ex rfl) last rfl (by
          simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (by rw [alocal]; exact hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,inherited_bound d a root ph ex rfl piece rfl rfl c p hp rfl before,node⟩
    · have nextCol : col.val+1 < (root.phaseWord ph.val).bits.length := by have := col.isLt; omega
      let col' : Fin (root.phaseWord ph.val).bits.length := ⟨col.val+1,nextCol⟩
      let tr' := Tile.Construction.Transport.TrunkTraces.phaseTrace root ph col'
      have control : tr'.state = tr.row.t := by
        rw [Tile.Construction.Align.PaceDeterminism.column_row root ph col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).1
      have written : tr'.writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
        rw [phase_prefix root ph col tr,Tile.Construction.Align.PaceDeterminism.column_row root ph
            col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).2
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpStation root ph col' tr',
        ⟨0,by
          have hh := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good root.side
              (root.phaseParity ph.val)).head tr'.row.b tr'.row.bp
          obtain ⟨x,hx,_,_⟩ := hh
          have : 0 < ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).length :=
            List.length_pos_of_mem (List.mem_of_mem_head? hx)
          simpa only [SourcePiece.moves,List.length_map] using this⟩,
        none,by
          change false = (((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).take 1).any _
          have hh : ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).head? =
              some (pos (-1) 1 1,(cbpData root.side (root.phaseParity ph.val)).luKind,
                  Mode.plain) := by
            simpa only [even,even_data] using ((tab root.side).base.wf.head tr'.row.b tr'.row.bp)
          cases hx : (cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b tr'.row.bp with
          | nil => simp [hx] at hh
          | cons x xs =>
            simp only [hx,List.head?_cons,Option.some.injEq] at hh
            rw [hh]
            rfl⟩
      have fin : final = false := by simp only [final,colLast,decide_false]
      rw [fin] at hpos htile hadj
      have aframe : a.frame = F := rfl
      have headAt := (tab root.side).base.wf.head tr'.row.b tr'.row.bp
      rw [List.head?_eq_getElem?] at headAt
      have alocal : a.localMove = (Position.translate
          (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1),
          renderSelect root.side false (D.luTile tr.row.t)) := by
        have tstate : tr'.row.s = tr.row.t := tr'.source_eq.trans control
        simp only [a,Occurrence.localMove,SourcePiece.moves,even,even_data,List.getElem_map]
        have hx : (D.slots tr'.row.b tr'.row.bp)[0]'(by
            have := a.index.isLt
            simpa only [a,SourcePiece.moves,List.length_map,even,even_data] using this) =
            (pos (-1) 1 1,D.luKind,Mode.plain) := by
          exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans headAt)
        rw [hx]
        rw [(tab root.side).base.wf.tile_lu tr'.row,tstate]
        rfl
      have launchPos : Position.translate
          (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1) =
          Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        have cell : (D.exitMove false (pos 31 1 0) tr.row).1 = pos 31 1 1 := by
          change nbr (pos 31 1 0) zp = pos 31 1 1
          decide
        rw [cell]
        dsimp only [O]
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side false _ col'.val
            col'.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side false _ col.val col.isLt]
        funext axis
        fin_cases axis <;> simp [col',Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have localPos : a.localMove.1 = Position.translate O
          (D.exitMove false (pos 31 1 0) tr.row).1 := by
        rw [alocal,launchPos]
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,localPos]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,even]
        exact (Tile.Construction.Tower.PredCell.cbp_next_column_cell root.side false _ col.val
            nextCol).symm
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpNext root ph col col' tr tr' rfl control written) last
            rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,
            piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (localPos ▸ hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,dispatch_none_bound a c rfl rfl,node⟩

/-- Every actual birth with an even dispatch CBP station as its registered
raw parent is admitted. The parity equation is only this original source
constructor's internal branch discriminator. -/
theorem raw_even_cbp_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a,succ,href,parent,bound,node⟩ :=
    even_cbp_station_node T c hc p hp hpar d hs root ph col tr piece even
  have before := (prevOf T c hc p hp).choice_bound
  rw [hs] at before
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node bound trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact parent.trans before.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' eq
    cases eq
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ

end

#check @Tile.Construction.Head.EvenCbpRegistration.even_cbp_station_node
#check @Tile.Construction.Head.EvenCbpRegistration.raw_even_cbp_station_admitted
#print axioms Tile.Construction.Head.EvenCbpRegistration.even_cbp_station_node
#print axioms Tile.Construction.Head.EvenCbpRegistration.raw_even_cbp_station_admitted

end Tile.Construction.Head.EvenCbpRegistration

#check @Tile.Construction.Head.EvenCbpRegistration.successor_of_node
#print axioms Tile.Construction.Head.EvenCbpRegistration.successor_of_node

#check @Tile.Construction.Head.EvenCbpRegistration.take_choice_mono
#print axioms Tile.Construction.Head.EvenCbpRegistration.take_choice_mono

#check @Tile.Construction.Head.EvenCbpRegistration.serial_child
#print axioms Tile.Construction.Head.EvenCbpRegistration.serial_child

#check @Tile.Construction.Head.EvenCbpRegistration.serial_bound
#print axioms Tile.Construction.Head.EvenCbpRegistration.serial_bound

#check @Tile.Construction.Head.EvenCbpRegistration.inherited_bound
#print axioms Tile.Construction.Head.EvenCbpRegistration.inherited_bound
