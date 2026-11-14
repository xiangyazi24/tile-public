/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmRouteRegistration
import Tile.Section4.Round3.R5StarTdnStripWriters
import Tile.Section4.Round3.R5StarS4Registration
import Tile.Section4.Round3.R5StarTdnRouteReceiving

/-! Original TDN route registration. This native layer retains the emitted
source, full handed word and strict earlier Tower geometry. The whole-stock
receiving inverses are separate source theorems, never caller premises. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTdnRouteRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp ym)
open Tile.Section4.U4
open TdnStructuralCore (Pass)
open R5Lift1RouteJ (LR)
open R5TdnRouteJ (spellT)
open R5StarOutgoingSource
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingPassWriters R5StarOutgoingStationChain
open R5StarTdmRouteRegistration (previous body_entry body_map chain_inputs)

abbrev actualE := R5StarTdmRouteRegistration.actualE

/-- The original emitted body uses the same symbolic route blocks as TDM,
with the original TDN spelling and full physical frame. -/
theorem source_moves (word : WordVersion) (j : Pass) (p : Bool) (f : Fin 4) :
    (SourcePiece.tdnRoute word j p).moves f=
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (spellT j p)) word.bits.length).map
        (fun m => (m.1,FrozenFrames.tile f m.2)) := by
  simp only [SourcePiece.moves,plainTile_eq]

/-- All emitted receiving entries inherit the checked recursive source
support of the identical original negative-shear route blocks. -/
theorem source_entry (word : WordVersion) (j : Pass) (p : Bool) (f : Fin 4)
    (move : StringMove) (member : move∈(SourcePiece.tdnRoute word j p).moves f) :
    ∃ en∈actualE,move.2=FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) ∧
      R5SpellFaithful.Shallow (R5TdnRouteJ.inLabR en) ∧
      R5StarLftCopyGrammar.SourceWord.NoLaunch (R5TdnRouteJ.inLabR en) := by
  rw [source_moves] at member
  obtain ⟨native,emitted,rfl⟩ := List.mem_map.mp member
  obtain ⟨en,hen,tile⟩ := body_entry _ _ native emitted
  refine ⟨en,hen,?_,R5StarTdmRouteRegistration.actual_receiving_domain en hen⟩
  rw [tile]
  rfl

theorem body_unique (j : Pass) (p : Bool) (n : Nat) (positive : 1≤n) :
    (R5OutBtermLiftJ.P (R5TdnRouteJ.predR n)::
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (spellT j p)) n).map Prod.fst).Nodup := by
  let M : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellT j p)
  have unique : ((R5TdnRouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [R5TdnRouteJ.routeM_fst]
    exact (R5TdnRouteJ.cellsR_nodup n positive).map R5OutBtermLiftJ.P_injective
  have off : R5OutBtermLiftJ.P (R5TdnRouteJ.predR n) ∉
      (R5TdnRouteJ.routeM M n).map Prod.fst := by
    rw [R5TdnRouteJ.routeM_fst]
    intro member
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp member
    exact ((R5TdnRouteJ.cellsR_off n positive c hc).2)
      (R5OutBtermLiftJ.P_injective equal)
  have all : (R5OutBtermLiftJ.P (R5TdnRouteJ.predR n)::
      (R5TdnRouteJ.routeM M n).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨off,unique⟩
  rw [R5TdnRouteJ.routeM_split,List.map_append] at all
  change ((R5OutBtermLiftJ.P (R5TdnRouteJ.predR n)::
    (R5TdnRouteJ.routeBody M n).map Prod.fst)++_).Nodup at all
  exact (List.nodup_append.mp all).1

theorem body_inputs (j : Pass) (p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (move : G10PaintChain.SMove)
    (current : (R5TdnRouteJ.routeBody (GlueLift.liftTile (spellT j p)) n)[i]?=some move)
    (d : Direction 3) (orientation : R5StarFOrientCore.OrientedBy
      R5StarTdnRouteOrient.RecvTR move.2 d) :
    nbr move.1 d=previous (R5OutBtermLiftJ.P (R5TdnRouteJ.predR n))
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (spellT j p)) n) i := by
  apply chain_inputs R5StarTdnRouteOrient.RecvTR R5StarTdnRouteOrient.recvTR_functional
    _ _ (body_unique j p n positive) _ _ _ i move current d orientation
  · exact R5StarTdmTdnParents.tdn_route_chain j p n positive
  · intro m hm
    obtain ⟨en,hen,tile⟩ := body_entry _ _ m hm
    refine ⟨en.ind,?_⟩
    rw [tile]
    exact R5StarTdnRouteOrient.route_oriented j p en (List.mem_append_left [R5TdnRouteJ.luE] hen)
  · intro m head input oriented
    rw [R5StarTdmTdnParents.routeBody_head] at head
    have eq := Option.some.inj head
    subst m
    have face : GlueLift.liftTile (spellT j p) (R5TdnRouteJ.headE R5TdnRouteJ.eT).t
        ym=some (spellT j p .resetStart) := rfl
    have known : R5StarTdnRouteOrient.RecvTR (spellT j p .resetStart) ym := by
      refine ⟨j,p,R5TdnRouteJ.headE R5TdnRouteJ.eT,
        R5TdnRouteJ.headE_mem R5TdnRouteJ.sub_allE.1,rfl,rfl⟩
    have inputEq : input=ym := by
      by_contra different
      have other := oriented.2 ym _ face (Ne.symm different)
      exact Direction.opposite_ne_self ym
        (R5StarTdnRouteOrient.recvTR_functional _ _ _ other known)
    rw [inputEq,R5OutBtermLiftJ.nbr_P,R5OutBtermLiftJ.mv_add]
    rfl

private theorem previous_nonzero {L : Type} (pred : Position 3)
    (xs : List (PhysicalMove 3 L)) (k : Nat) (nonzero : k ≠ 0) (bound : k-1<xs.length) :
    previous pred xs k=(xs[k-1]'bound).1 := by
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have hk : k<xs.length := by omega
    simp only [previous,Nat.add_sub_cancel,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]

theorem occurrence_entry (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p) :
    ∃ en ∈ actualE,r.tile=FrozenFrames.tile r.frame.turn (R5StarTdnRouteOrient.rTile j p en) ∧
      r.inputFace=r.frame.direction en.ind ∧
      nbr r.position (r.frame.direction en.ind)=r.predecessorPosition := by
  let xs := R5TdnRouteJ.routeBody (GlueLift.liftTile (spellT j p)) word.bits.length
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have moves : r.source.moves r.frame.turn=xs.map
      (fun m => (m.1,FrozenFrames.tile r.frame.turn m.2)) := by
    rw [source]
    exact source_moves word j p r.frame.turn
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have bound : r.index.val<xs.length := lt_of_lt_of_eq r.index.isLt length
  let m := xs[r.index.val]'bound
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=
        ((xs[k]'(lt_of_lt_of_eq hk length)).1,
          FrozenFrames.tile r.frame.turn (xs[k]'(lt_of_lt_of_eq hk length)).2) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  have move : r.localMove=(m.1,FrozenFrames.tile r.frame.turn m.2) := lookup _ _
  obtain ⟨en,hen,tile⟩ := body_entry (GlueLift.liftTile (spellT j p)) word.bits.length m
    (List.getElem_mem bound)
  have pred : r.predecessorLocal=previous (R5OutBtermLiftJ.P (R5TdnRouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero]
      rw [source,SourcePiece.producer]
      simp only [previous]
      rw [R5StarFupLinks.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis
      fin_cases axis <;>
        simp [R5TdnRouteJ.predR,R5TdnRouteJ.sh32,R5OutBtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  have oriented : R5StarFOrientCore.OrientedBy R5StarTdnRouteOrient.RecvTR m.2 en.ind := by
    rw [tile]
    exact R5StarTdnRouteOrient.route_oriented j p en (List.mem_append_left [R5TdnRouteJ.luE] hen)
  have aligned : nbr r.localMove.1 en.ind=r.predecessorLocal := by
    rw [move,pred]
    exact body_inputs j p word.bits.length positive r.index.val m
      (List.getElem?_eq_getElem bound) en.ind oriented
  refine ⟨en,hen,?_,?_,?_⟩
  · change r.localMove.2=_
    rw [move,tile]
    rfl
  · change r.frame.direction (PassDriverSelect.routeDirection r.localMove.1 r.predecessorLocal)=_
    rw [R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ aligned]
  · change nbr (r.frame.place r.localMove.1) (OwnedFrame.turnJ r.frame.turn en.ind)=
      r.frame.place r.predecessorLocal
    rw [R5StarKeyedReturnContact.place_nbr,aligned]



attribute [local irreducible] Inventory.stock Family.stock P5SeamRepair.r5InventorySeam
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.M
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The exact original guide cap remains a station source move under the
TDN source spelling. Only the already-used original ordinal40 is projected. -/
private theorem station_guide_position (word : WordVersion) (j : Pass) (p : Bool)
    (column : Fin word.bits.length) (f : Fin 4) :
    ∃ i : Fin ((SourcePiece.tdnStation word j p column).moves f).length,
      (((SourcePiece.tdnStation word j p column).moves f).get i).1=
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Checker.TreeStock.pos 31 8 6) := by
  let i : Fin 63 := ⟨40,by decide⟩
  have point : FanStructuralGuide.thisPoint i=(31,8,6) := by decide +kernel
  let native := (Tile.Checker.TreeStock.pos 31 8 6,R5Lift1J.guideTileL i)
  have emitted : native∈R5TdnStructJ.stationN p (word.bits[column.val]'column.isLt) := by
    unfold R5TdnStructJ.stationN
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    rw [point]
  let spell := R5TdnStructJ.spellN j p (word.bits[column.val]'column.isLt)
  have actual : R5Lift1J.relabelMove spell native∈
      R5TdnStructJ.srcStation j p (word.bits[column.val]'column.isLt) := by
    rw [R5TdnStructJ.srcStation_eq]
    exact List.mem_map_of_mem emitted
  have member :
      (Position.translate (columnOrigin word.bits.length column.val) native.1,
        plainTile f (R5Lift1J.relabel spell native.2))∈
        (SourcePiece.tdnStation word j p column).moves f := by
    apply List.mem_map.mpr
    refine ⟨_,List.mem_map.mpr ⟨_,actual,rfl⟩,rfl⟩
  obtain ⟨index,eq⟩ := List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst eq⟩

theorem station_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool)
    (source : r.source=.tdnRoute word j p)
    (column : Fin word.bits.length)
    (index : Fin ((SourcePiece.tdnStation word j p column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a)
      (w : Occurrence), (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.tdnStation word j p column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  exact route_station_writer T
    (R5StarTdnStripWriters.tdnFamily (code:=code) (hcode:=hcode) (hseed:=hseed) word j p)
    a ha r registered (by rw [source]; trivial)
    (fun r' same entry => by simp only [R5StarAdm0.SourceMaterial.IsEntry,same,source] at entry)
    (fun before join => by
      rw [source] at join
      cases join with
      | tdnReset _ _ _ c final => exact ⟨c,final,rfl⟩)
    column index

/-- An actual route birth cannot occupy an original guide cap: its full
source station writer is strictly earlier in the same actual Tower. -/
theorem guide_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool)
    (source : r.source=.tdnRoute word j p) (column : Fin word.bits.length)
    (position : r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Checker.TreeStock.pos 31 8 6))=(history.placement c).position) : False := by
  obtain ⟨index,eq⟩ := station_guide_position word j p column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩ := station_writer T a ha r registered word j p source column index
  have placed := R5StarOutgoingPassWriters.writer_position w (.tdnStation word j p column)
    r.frame index ws wf wi
  rw [eq] at placed
  have node := (T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact R5StarSelectReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))


open R5StarAdm0 R5StarAdm0.SourceMaterial

private theorem route_stop_mem_Blk (r : Occurrence) :
    r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stageEq : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [stageEq]
  change _ ∈ (needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩

/-- Every original reference blocker is occupied by an actual earlier
station writer or the inherited stop. The reference inventory itself is
never used to infer an installed receiver. -/
theorem blocker_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (q : Position 3) (blocked : q∈R5TdnRouteJ.BR word.bits.length)
    (position : r.frame.place q=(history.placement c).position) : False := by
  simp only [R5TdnRouteJ.BR,List.mem_toFinset,List.mem_map] at blocked
  obtain ⟨point,member,rfl⟩ := blocked
  simp only [R5TdnRouteJ.blockersR,List.mem_append,List.mem_map,List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | stop
  · have coordinate : R5OutBtermLiftJ.P (R5TdnRouteJ.guideC column)=
        Position.translate (columnOrigin word.bits.length column) (Tile.Checker.TreeStock.pos 31 8 6) := by
      rw [R5StarFupLinks.columnOrigin_eq bound]
      funext axis;fin_cases axis <;>
        simp [R5OutBtermLiftJ.P,R5TdnRouteJ.guideC,Position.translate_apply,Tile.Checker.TreeStock.pos]
    rw [coordinate] at position
    exact guide_not_birth T c hc a ha r registered word j p source ⟨column,bound⟩ position
  · rw [stop] at position
    exact fresh (position ▸ route_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r)

private def view {L : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (m : PhysicalMove 3 LR) : PhysicalMove 3 L := (m.1,M m.2)

private theorem body_view {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat) :
    (R5TdnRouteJ.routeBody id n).map (view M)=R5TdnRouteJ.routeBody M n :=
  body_map id M n

private theorem previous_view {L : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (pred : Position 3) (xs : List (PhysicalMove 3 LR)) (i : Nat) :
    previous pred (xs.map (view M)) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k => simp only [previous,List.getElem?_map,Option.map_map]; rfl

private theorem previous_append {L : Type} (pred : Position 3)
    (xs ys : List (PhysicalMove 3 L)) (i : Nat) (bound : i≤xs.length) :
    previous pred (xs++ys) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [previous]
    rw [List.getElem?_append_left (by omega)]

theorem occurrence_step_mask (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ out,nbr r.localMove.1 out=((r.source.moves r.frame.turn)[r.index.val+1]'more).1 ∧
      ∀ d,d≠out → nbr r.localMove.1 d=r.predecessorLocal ∨
        nbr r.localMove.1 d∈R5TdnRouteJ.BR word.bits.length ∨
        r.tile (r.frame.direction d)=none := by
  let xs := R5TdnRouteJ.routeBody id word.bits.length
  let spell : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellT j p)
  let render : PhysicalMove 3 LR → StringMove := fun m =>
    (m.1,FrozenFrames.tile r.frame.turn (spell m.2))
  have moves : r.source.moves r.frame.turn=xs.map render := by
    rw [source,source_moves,←body_view]
    simp only [List.map_map]
    rfl
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=render (xs[k]'(lt_of_lt_of_eq hk length)) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  let old := xs[r.index.val]'(lt_of_lt_of_eq r.index.isLt length)
  let next := xs[r.index.val+1]'(lt_of_lt_of_eq more length)
  have move : r.localMove=render old := lookup _ _
  have nextMove : (r.source.moves r.frame.turn)[r.index.val+1]'more=render next := lookup _ _
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have pred : r.predecessorLocal=previous (R5OutBtermLiftJ.P (R5TdnRouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      rw [R5StarFupLinks.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis;fin_cases axis <;>
        simp [R5TdnRouteJ.predR,R5TdnRouteJ.sh32,R5OutBtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  obtain ⟨out,edge,mask⟩ := R5StarTdmRouteRegistration.body_step_mask (0 : Fin 3) false false word.bits.length positive r.index.val old next
    (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  refine ⟨out,?_,?_⟩
  · rw [move,nextMove]
    exact edge
  · intro d off
    rcases mask d off with prior | blocked | blank
    · exact Or.inl (by rw [move,pred];exact prior)
    · exact Or.inr (Or.inl (by rw [move];exact blocked))
    · apply Or.inr;apply Or.inr
      change r.localMove.2 (r.frame.direction d)=none
      rw [move]
      change FrozenFrames.tile r.frame.turn (spell old.2)
        ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)) d)=none
      simp only [FrozenFrames.tile_apply,Equiv.symm_apply_apply]
      change ((old.2 d).map (spellT j p)).map (FrozenFrames.label r.frame.turn)=none
      rw [blank]
      rfl


theorem raw_serial_position {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'more).1 := by
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
  let d := (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm e
  have physical : r.frame.direction d=e := by
    change (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)) d=e
    exact Equiv.apply_symm_apply _ e
  have placed : nbr r.position e=r.frame.place (nbr r.localMove.1 d) := by
    rw [←physical]
    change nbr (r.frame.place r.localMove.1) (OwnedFrame.turnJ r.frame.turn d)=_
    exact R5StarKeyedReturnContact.place_nbr r.frame _ d
  obtain ⟨out,edge,mask⟩ := occurrence_step_mask word j p r source more
  have forward : d=out := by
    by_contra different
    rcases mask d different with prior | blocked | blank
    · apply fresh
      rw [position,placed,prior]
      exact R5StarPredCell.predCell_mem_Blk (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact blocker_not_birth T c hc a (hc ▸ha) r registered word j p source fresh
        (nbr r.localMove.1 d) blocked (position.trans placed).symm
    · rw [physical] at blank
      rw [blank] at parentFace
      cases parentFace
  rw [position,placed,forward,edge]



private theorem route_choice_none (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p) : r.choice=none := by
  have chosen := r.choice_eq
  have zero : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source]
    rfl
  rw [zero] at chosen
  cases eq : r.choice with
  | none => rfl
  | some v => rw [eq] at chosen; cases chosen

theorem source_gate (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(Tile.Checker.TreeStock.pos (-1) 18 (-7),
      FrozenFrames.tile r.frame.turn
        (TdnStructuralRoute.shearedRoleTile j p
          (.base (.head R5NativeKeyData.gateIdx)))) := by
  obtain ⟨en,headLast,cell,tile⟩ := R5TdnRouteJ.gate_ent
  have endpoint : (r.source.moves r.frame.turn).getLast?=some
      (Tile.Checker.TreeStock.pos (-1) 18 (-7),
        FrozenFrames.tile r.frame.turn
          (TdnStructuralRoute.shearedRoleTile j p
            (.base (.head R5NativeKeyData.gateIdx)))) := by
    rw [source,source_moves]
    simp only [R5TdnRouteJ.routeBody,List.getLast?_append,List.getLast?_map,headLast,
      Option.map_some,Option.orElse_some]
    apply congrArg some
    simp only [R5TdnRouteJ.mvS,cell,tile,R5TdnRouteJ.sh32,Int.mul_zero]
    apply Prod.ext
    · rfl
    · change FrozenFrames.tile r.frame.turn
        (R5Lift1J.relabel (spellT j p) (R5TdnRouteJ.roleTileL
          (.base (.head R5NativeKeyData.gateIdx))))=_
      rw [R5TdnRouteJ.roleTileL_spell]
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt] at endpoint
  exact Option.some.inj endpoint

private theorem gate_local :
    R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx))=
      (fun d => if d=Tile.Checker.TreeStock.zm then some (LR.headEdge 49)
        else if d=Tile.Checker.TreeStock.zp then some LR.launch else none) := by
  funext e
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;> decide +kernel

/-- At the actual terminal source occurrence, the assigned face is zm.
The launch on zp stays a producing port; no launch receiver is discarded. -/
theorem gate_input (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.inputFace=Tile.Checker.TreeStock.zm ∧
      nbr r.position Tile.Checker.TreeStock.zm=r.predecessorPosition := by
  obtain ⟨en,hen,tile,input,neighbor⟩ := occurrence_entry word j p r source
  have gate := congrArg Prod.snd (source_gate word j p r source last)
  have native := FrozenFrames.tile_injective r.frame.turn (tile.symm.trans gate)
  rw [←R5TdnRouteJ.roleTileL_spell] at native
  have face : (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx)) en.ind).map
      (spellT j p)=some (spellT j p (R5TdnRouteJ.inLabR en)) := by
    change R5Lift1J.relabel (spellT j p)
      (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx))) en.ind=_
    rw [←native]
    change (en.t en.ind).map (spellT j p)=_
    rw [R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en
      (List.mem_append_left [R5TdnRouteJ.luE] hen)).1]
    rfl
  have direction : en.ind=Tile.Checker.TreeStock.zm := by
    rw [gate_local] at face
    dsimp only at face
    split_ifs at face with back forward
    · exact back
    · simp only [Option.map_some,Option.some.injEq] at face
      have label := (R5SpellFaithful2.spellT_inj j j p p LR.launch
        (R5TdnRouteJ.inLabR en) (by trivial)
        (R5StarTdmRouteRegistration.actual_receiving_domain en hen).1 face).2.2
      have nonlaunch := (R5StarTdmRouteRegistration.actual_receiving_domain en hen).2
      rw [←label] at nonlaunch
      exact nonlaunch.elim
    · cases face
  have fixed : r.frame.direction Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
    change OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
    generalize r.frame.turn=f
    fin_cases f <;> rfl
  rw [direction,fixed] at input neighbor
  exact ⟨input,neighbor⟩

private theorem frame_zm_symm (f : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow f.val)).symm Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
  fin_cases f <;> rfl
private theorem frame_zp_symm (f : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow f.val)).symm Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
  fin_cases f <;> rfl

private theorem gate_rendered (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.tile=FrozenFrames.tile r.frame.turn (R5Lift1J.relabel (spellT j p)
      (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx)))) := by
  change r.localMove.2=_
  rw [source_gate word j p r source last,R5TdnRouteJ.roleTileL_spell]

private theorem gate_directions (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (e : Direction 3) (label : String) (face : r.tile e=some label) :
    e=Tile.Checker.TreeStock.zm ∨ e=Tile.Checker.TreeStock.zp := by
  by_cases back : e=Tile.Checker.TreeStock.zm
  · exact Or.inl back
  by_cases forward : e=Tile.Checker.TreeStock.zp
  · exact Or.inr forward
  have notBack : (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm e ≠ Tile.Checker.TreeStock.zm := by
    intro eq
    exact back ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm.injective
      (eq.trans (frame_zm_symm r.frame.turn).symm))
  have notForward : (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm e ≠ Tile.Checker.TreeStock.zp := by
    intro eq
    exact forward ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm.injective
      (eq.trans (frame_zp_symm r.frame.turn).symm))
  rw [gate_rendered word j p r source last] at face
  simp only [FrozenFrames.tile_apply,R5Lift1J.relabel,gate_local,notBack,notForward,
    if_false,Option.map_none] at face
  cases face

private theorem gate_output (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.tile Tile.Checker.TreeStock.zp=some (FrozenFrames.label r.frame.turn
      (TdnStructuralCore.nextLaunch j p)) := by
  rw [gate_rendered word j p r source last,FrozenFrames.tile_apply,frame_zp_symm]
  change ((R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx)) Tile.Checker.TreeStock.zp).map
    (spellT j p)).map (FrozenFrames.label r.frame.turn)=_
  rw [gate_local]
  rfl

theorem serial_successor (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p) (ref : EntryRef)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (en : R5TdnRouteJ.EntR),
      SourceSuccessor r after ∧ after.source=r.source ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1]'more ∧
      en∈actualE ∧ after.tile=FrozenFrames.tile r.frame.turn (R5StarTdnRouteOrient.rTile j p en) ∧
      after.inputFace=r.frame.direction en.ind := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,more⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  have graph : SourceGraph r after := by
    apply SourceGraph.serial r after rfl rfl rfl
    unfold ChoiceStep
    rw [route_choice_none word j p r source]
    exact Or.inl rfl
  have pred : after.predecessorLocal=r.localMove.1 := by
    change (if h : r.index.val+1=0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1)=_
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl
  have predecessor : after.predecessorPosition=r.position := by
    change r.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [pred]
  have afterSource : after.source=.tdnRoute word j p := source
  obtain ⟨en,member,tile,input,adjacent⟩ := occurrence_entry word j p after afterSource
  have adjacent' : nbr after.position after.inputFace=r.position := by
    rw [input]
    exact adjacent.trans predecessor
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have serial : R5StarDeliveryLinks.Serial
      (R5StarDeliveryMoves.placed r.frame (r.source.moves r.frame.turn)) := by
    rw [source]
    exact R5StarArmParents.tdnRoute_serial word j p r.frame positive
  have linked := serial r.index.val (by simpa only [R5StarDeliveryMoves.placed,List.length_map] using more)
  simp only [R5StarDeliveryMoves.placed,List.getElem_map] at linked
  change R5StarDeliveryLinks.SLink (r.position,r.tile) (after.position,after.tile) at linked
  obtain ⟨d,edge,bond⟩ := linked
  have nativeEdge : nbr after.position d=r.position := by
    exact edge
  have direction : d=after.inputFace :=
    R5StarQ6StationRoute.nbr_dir_inj (nativeEdge.trans adjacent'.symm)
  rw [direction] at bond
  obtain ⟨label,childFace,parentFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ bond
  refine ⟨after,en,⟨graph,rfl,predecessor.symm,adjacent',label,childFace,parentFace⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,member,tile,input⟩


theorem raw_serial_receiver {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (en : R5TdnRouteJ.EntR),
      SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧ en∈actualE ∧
      after.tile=FrozenFrames.tile r.frame.turn (R5StarTdnRouteOrient.rTile j p en) ∧
      (history.placement c).tile∈DelayDepositRepairStock.starInventory.stock ∧
      (history.placement c).tile (r.frame.direction en.ind)=some
        (FrozenFrames.label r.frame.turn (spellT j p (R5TdnRouteJ.inLabR en))) := by
  obtain ⟨after,en,successor,same,ref,parentEq,none,frame,move,member,tile,input⟩ :=
    serial_successor word j p r source (.birth (history.rank c)) more
  have placed : (history.placement c).position=after.position := by
    have h := raw_serial_position T c hc a ha parent r registered word j p source more
    change (history.placement c).position=after.frame.place after.localMove.1
    rw [frame,move]
    exact h
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
  have back : nbr r.position after.inputFace.opposite=after.position := by
    rw [←successor.adjacent]
    exact nbr_nbr_opposite _ _
  have direction : e=after.inputFace.opposite :=
    R5StarQ6StationRoute.nbr_dir_inj (position.symm.trans (placed.trans back.symm))
  have nativeFace : after.tile after.inputFace=some
      (FrozenFrames.label r.frame.turn (spellT j p (R5TdnRouteJ.inLabR en))) := by
    rw [tile,input]
    change FrozenFrames.tile r.frame.turn (R5StarTdnRouteOrient.rTile j p en)
      ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)) en.ind)=_
    simp only [FrozenFrames.tile_apply,Equiv.symm_apply_apply]
    change ((en.t en.ind).map (spellT j p)).map (FrozenFrames.label r.frame.turn)=_
    rw [R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en
      (List.mem_append_left [R5TdnRouteJ.luE] member)).1]
    rfl
  obtain ⟨glue,afterFace,beforeFace⟩ := successor.port
  have glueEq := Option.some.inj (afterFace.symm.trans nativeFace)
  rw [glueEq] at beforeFace
  rw [direction] at parentFace childFace
  have labelEq := Option.some.inj (parentFace.symm.trans beforeFace)
  rw [labelEq,Direction.opposite_opposite,input] at childFace
  exact ⟨after,en,successor,ref,parentEq,none,placed,member,tile,stock,childFace⟩



/-- The original next station's source LU is independent of the read bit,
while the source occurrence still retains that actual bit in its word. -/
private abbrev stationLU (j : Pass) (p : Bool) : PhysicalTile 3 String :=
  TdmStructuralNorth.tile2 Tile.Checker.TreeStock.zm (TdnStructuralCore.lo j p 3)
    Tile.Checker.TreeStock.xp (TdnStructuralStation.localLab j p "ln" [toString 0])

private theorem station_lu (j : Pass) (p b : Bool) :
    R5Lift1J.relabel (R5TdnStructJ.spellN j p b) (R5Lift1J.readerTileL false .lu)=stationLU j p := by
  funext e
  simp only [R5Lift1J.relabel,R5Lift1J.readerTileL,TdmStructuralNorth.tile2]
  split_ifs <;> rfl

attribute [local irreducible] SourcePiece.moves

/-- The original full-word first station target of a nonfinal TDN route.
The coordinate/frame identities are source definitions, not receiver input. -/
private theorem first_tdn_target (word : WordVersion) (j : Pass) (p : Bool)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0<word.bits.length) :
    ∃ after : Occurrence,
      after.source=.tdnStation word j p ⟨0,positive⟩ ∧
      after.ref=ref ∧ after.parent=parent ∧ after.choice=none ∧ after.index.val=0 ∧
      after.frame=f ∧ after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
        FrozenFrames.tile f.turn (stationLU j p)) ∧
      after.predecessorLocal=Tile.Checker.TreeStock.pos (-1) 1 0 := by
  let column : Fin word.bits.length := ⟨0,positive⟩
  let piece := SourcePiece.tdnStation word j p column
  have origin : columnOrigin word.bits.length 0=Tile.Checker.TreeStock.pos 0 0 0 :=
    R5StarFupLinks.columnOrigin_eq positive
  have head : (piece.moves f.turn).head?=some
      (Tile.Checker.TreeStock.pos (-1) 1 1,FrozenFrames.tile f.turn (stationLU j p)) := by
    simp only [piece,SourcePiece.moves,shiftMoves,List.head?_map,List.map_map]
    rw [R5StarTdmTdnParents.tdn_station_head j p (word.bits[column.val]'column.isLt)]
    simp only [Option.map_some,Function.comp_apply,Prod.fst,Prod.snd,column,origin,plainTile_eq]
    apply congrArg some
    apply Prod.ext
    · funext axis;fin_cases axis <;> rfl
    · rw [station_lu]
  have length : 0<(piece.moves f.turn).length := by
    cases eq : piece.moves f.turn with
    | nil => rw [eq] at head;cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref,parent,piece,f,True.intro,
    List.ne_nil_of_length_pos positive,⟨0,length⟩,none,rfl⟩
  have move : after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
      FrozenFrames.tile f.turn (stationLU j p)) := by
    change (piece.moves f.turn)[0]'length=_
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,rfl,move,?_⟩
  change Position.translate (columnOrigin word.bits.length 0) (Tile.Checker.TreeStock.pos (-1) 1 0)=_
  rw [origin]
  funext axis;fin_cases axis <;> rfl



/-- The raw nonfinal terminal birth supplies exactly the original next
station LO3 query. Full-stock identification is consumed separately. -/
theorem raw_terminal_receiver {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) (early : j.val<11) :
    ∃ (after : Occurrence) (nextPass : Pass),SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧
      after.tile=FrozenFrames.tile r.frame.turn (stationLU nextPass (!p)) ∧
      (history.placement c).tile∈DelayDepositRepairStock.starInventory.stock ∧
      (history.placement c).tile Tile.Checker.TreeStock.zm=some
        (FrozenFrames.label r.frame.turn (TdnStructuralCore.lo nextPass (!p) 3)) := by
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
  have forward : e=Tile.Checker.TreeStock.zp := by
    rcases gate_directions word j p r source last e label parentFace with back | top
    · exfalso
      apply fresh
      rw [position,back,(gate_input word j p r source last).2]
      exact R5StarPredCell.predCell_mem_Blk (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact top
  let nextWord := word.write (SourcePiece.tdnRoute word j p).output
  have bits : nextWord.bits=word.bits := by
    simp only [nextWord,WordVersion.write,SourcePiece.output,R5StarOutgoingEnvelope.tdn_output]
  have nonempty : 0<nextWord.bits.length := by
    rw [bits]
    have own := r.nonemptyWord
    rw [source] at own
    exact List.length_pos_of_ne_nil own
  let nextPass : Pass := ⟨j.val+1,by omega⟩
  let frame := r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))
  obtain ⟨after,piece,ref,parentEq,none,first,afterFrame,move,pred⟩ :=
    first_tdn_target nextWord nextPass (!p) frame (.birth (history.rank c)) r.ref nonempty
  have output := gate_output word j p r source last
  rw [forward] at parentFace childFace
  have labelEq := Option.some.inj (parentFace.symm.trans output)
  rw [labelEq] at childFace
  simp only [TdnStructuralCore.nextLaunch,dif_pos early] at childFace
  have hand : r.source.handoff r.frame=some (.outgoing after.source.context after.frame) := by
    rw [source,SourcePiece.handoff,dif_pos early,piece,afterFrame]
    rfl
  have oldPosition : r.position=r.frame.place (Tile.Checker.TreeStock.pos (-1) 18 (-7)) := by
    change r.frame.place r.localMove.1=_
    rw [source_gate word j p r source last]
  have edge : nbr r.position Tile.Checker.TreeStock.zp=after.position := by
    change nbr r.position Tile.Checker.TreeStock.zp=after.frame.place after.localMove.1
    rw [oldPosition,afterFrame,move]
    have fixed : OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
      generalize r.frame.turn=f
      fin_cases f <;> rfl
    rw [←fixed,R5StarKeyedReturnContact.place_nbr]
    change r.frame.place (nbr (Tile.Checker.TreeStock.pos (-1) 18 (-7)) Tile.Checker.TreeStock.zp)=
      (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place (Tile.Checker.TreeStock.pos (-1) 1 1)
    rw [R5StarPredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.position
    rw [afterFrame,pred,oldPosition]
    change (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
    rw [R5StarPredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have afterInput : after.inputFace=Tile.Checker.TreeStock.zm := by
    change after.frame.direction (PassDriverSelect.routeDirection after.localMove.1 after.predecessorLocal)=_
    rw [move,pred]
    have native : PassDriverSelect.routeDirection (Tile.Checker.TreeStock.pos (-1) 1 1)
        (Tile.Checker.TreeStock.pos (-1) 1 0)=Tile.Checker.TreeStock.zm := by decide +kernel
    rw [native,afterFrame]
    change OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
    generalize r.frame.turn=f
    fin_cases f <;> rfl
  have candidateFace : after.tile after.inputFace=some
      (FrozenFrames.label r.frame.turn (TdnStructuralCore.lo nextPass (!p) 3)) := by
    rw [afterInput]
    change after.localMove.2 Tile.Checker.TreeStock.zm=_
    rw [move]
    simp only [FrozenFrames.tile_apply,frame_zm_symm]
    rfl
  have parentOutput : r.tile after.inputFace.opposite=some
      (FrozenFrames.label r.frame.turn (TdnStructuralCore.lo nextPass (!p) 3)) := by
    rw [afterInput]
    change r.tile Tile.Checker.TreeStock.zp=_
    have known := gate_output word j p r source last
    simpa only [TdnStructuralCore.nextLaunch,dif_pos early] using known
  have successor : SourceSuccessor r after := by
    refine ⟨SourceGraph.handoff r after hand last first none,parentEq,predecessor.symm,?_,
      _,candidateFace,parentOutput⟩
    rw [afterInput,←edge]
    exact nbr_nbr_opposite _ _
  refine ⟨after,nextPass,successor,ref,parentEq,none,?_,?_,stock,childFace⟩
  · rw [position,forward,edge]
  · change after.localMove.2=_
    rw [move]
    rfl


end Tile.Section4.Round3.R5StarTdnRouteRegistration
#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.source_entry
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.source_entry
#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.occurrence_entry
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.body_unique
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.body_inputs
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.occurrence_entry

#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.guide_not_birth
#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_serial_position
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.station_writer
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.blocker_not_birth
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.occurrence_step_mask
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_serial_position

#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.gate_input
#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_serial_receiver
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.gate_input
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.gate_output
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.serial_successor
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_serial_receiver

#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.station_lu
#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.first_tdn_target
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.first_tdn_target

#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_terminal_receiver
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_terminal_receiver

namespace Tile.Section4.Round3.R5StarTdnRouteRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open R5StarOutgoingSource R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarSeamLifts
open TdnStructuralCore (Pass)
attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N DelayDepositRepairLabels.oldStock
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Complete original TDN-route registration, including its actual final
S4 receiver. The serial and early terminal branches retain their entire
original source successor and handed word. -/
theorem raw_tdn_route_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p) :
    Admitted raw c (prevOf T c hc) := by
  have finish (after : Occurrence) (successor : SourceSuccessor r after)
      (ref : after.ref=.birth (history.rank c)) (parentEq : after.parent=r.ref)
      (none : after.choice=none)
      (node : ((history.placement c).position,(history.placement c).tile)=
        (after.position,after.tile)) : Admitted raw c (prevOf T c hc) := by
    have binding := (prevOf T c hc a ha).choice_bound
    rw [registered] at binding
    refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
      (outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
    · change after.parent=.birth (history.rank a)
      exact parentEq.trans binding.1
    · rw [registered]
      exact AuthSourceEdge.outgoing r after successor
    · intro d hd
      cases hd
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · obtain ⟨after,en,successor,ref,parentEq,none,position,member,tile,stock,face⟩ :=
      raw_serial_receiver T c hc a ha parent r registered word j p source more
    have received := R5StarTdnRouteReceiving.star_route j p en member
      r.frame.turn (history.placement c).tile stock face
    exact finish after successor ref parentEq none
      (Prod.ext position (received.trans tile.symm))
  · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
      have bound := r.index.isLt
      omega
    by_cases early : j.val<11
    · obtain ⟨after,nextPass,successor,ref,parentEq,none,position,tile,stock,face⟩ :=
        raw_terminal_receiver T c hc a ha parent r registered word j p source last early
      have received := R5StarTdnRouteReceiving.star_lo3 nextPass (!p)
        r.frame.turn (history.placement c).tile stock face
      change (history.placement c).tile=FrozenFrames.tile r.frame.turn
        (stationLU nextPass (!p)) at received
      exact finish after successor ref parentEq none
        (Prod.ext position (received.trans tile.symm))
    · have finalPass : j=(11 : Pass) := Fin.ext (by have bound:=j.isLt; omega)
      subst j
      exact R5StarS4Registration.raw_final_tdn_admitted raw T c hc a ha parent
        r registered word p source last
end Tile.Section4.Round3.R5StarTdnRouteRegistration
#check @Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_tdn_route_admitted
#print axioms Tile.Section4.Round3.R5StarTdnRouteRegistration.raw_tdn_route_admitted
