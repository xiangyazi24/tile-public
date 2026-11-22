/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdn.RouteRegistration
import Tile.Construction.Travel.TrvStationRegistration
import Tile.Construction.Travel.TrvNoninitialReceiver
import Tile.Construction.Travel.StripWriters

/-! Original TRAVEL keyed-route registration. The source word and live key
remain those of the registered occurrence. Native source geometry is proved
independently of the whole-stock receiver inverse. -/
set_option autoImplicit false
namespace Tile.Construction.Travel.TrvRouteRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym yp)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.BtermLiftJ (bodyM P headCell sh)
open Tile.Construction.Passes.Lift.Lift1J (relabel)
open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR)
open Tile.Construction.Passes.Tdm.RouteRegistration (previous)
abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
abbrev Key := Tile.Construction.Travel.TrvKey.Key
abbrev Role := Tile.Construction.Family.SelectKeyedRoute.Role

theorem native_moves (p : Parity) (k : Key) (m : Nat) :
    Tile.Construction.Travel.J.trvRoute p k m =
      (P (headCell m),tail0Tile p k)::
        (bodyM m).map (fun a => (a.1,relabel (Tile.Construction.Travel.J.portSpell p k) a.2)) := by
  simp only [Tile.Construction.Travel.J.trvRoute,Tile.Construction.Travel.J.outRouteRL,
      List.map_cons,List.map_map,
    Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,Function.comp_def]
  rfl

/-- Physical rendering keeps the complete original emitted source. -/
theorem source_moves (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k)) (f : Fin 4) :
    (SourcePiece.travelRoute word p mode k live).moves f=
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
        (fun a => (a.1,Tile.Construction.Frames.Frozen.tile f a.2)) := by
  simp only [SourcePiece.moves,plainTile_eq]

/-- The emitted source has its actual reset head followed by original
keyed-body roles. No bound on the word length is imposed. -/
theorem native_entry (p : Parity) (k : Key) (m : Nat) (a : StringMove)
    (member : a∈Tile.Construction.Travel.J.trvRoute p k m) :
    a.2=tail0Tile p k ∨ ∃r : Role,a.2=roleTile p k r := by
  rw [native_moves] at member
  rcases List.mem_cons.mp member with h | h
  · exact Or.inl (congrArg Prod.snd h)
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,hr⟩ := Tile.Construction.Travel.TrvComponentOrient.bodyM_role m b hb
    right
    refine ⟨r,?_⟩
    rw [hr]
    rfl

/-- Original route cells never repeat, including the reset head that is
not part of bodyM. This is inherited from the symbolic reference route. -/
theorem native_unique (p : Parity) (k : Key) (m : Nat) :
    ((Tile.Construction.Travel.J.trvRoute p k m).map Prod.fst).Nodup := by
  have unique : ((Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst]
    exact (Tile.Construction.Passes.Out.BtermLiftJ.cellsM_nodup m).map
        Tile.Construction.Passes.Out.BtermLiftJ.P_injective
  have off : P (headCell m)∉(Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst]
    rintro h
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp h
    exact Tile.Construction.Passes.Out.BtermLiftJ.cellsM_off m c hc
      (by rw [Tile.Construction.Passes.Out.BtermLiftJ.P_injective equal]; exact List.mem_cons_self)
  have all := List.nodup_cons.mpr ⟨off,unique⟩
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append] at all
  change ((P (headCell m)::(bodyM m).map Prod.fst)++_).Nodup at all
  have cut := (List.nodup_append.mp all).1
  simpa only [native_moves,List.map_cons,List.map_map,Function.comp_def] using cut

/-- The input producer is one cell south of the actual reset head. -/
def producer (m : Nat) : Position 3 := nbr (P (headCell m)) ym

private theorem fixed_y :
    (∀c∈Tile.Construction.Passes.Out.BtermLiftJ.tailC, (2:Int)≤c.2.1) ∧
    (∀ph : Tile.Construction.Family.SelectKeyedRoute.Phase,
      ∀c∈Tile.Construction.Passes.Out.BtermLiftJ.segC ph,(2:Int)≤c.2.1) ∧
    (∀c∈Tile.Construction.Passes.Out.BtermLiftJ.headC,(2:Int)≤c.2.1) := by
  refine ⟨by decide,?_,by decide⟩
  intro ph
  cases ph <;> decide

private theorem cells_y (m : Nat) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c∈Tile.Construction.Passes.Out.BtermLiftJ.cellsM m) : (2:Int)≤c.2.1 := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.cellsM,List.mem_append] at hc
  rcases hc with ht | hf | hm | hh
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.1 b hb
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.2.1 .first b hb
  · obtain ⟨j,hj,hjm,b,hb,rfl⟩ := Tile.Construction.Passes.Out.BtermLiftJ.mem_segsC hm
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.2.1 .middle b hb
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    change (2:Int)≤b.2.1+0
    simpa only [add_zero] using fixed_y.2.2 b hb

/-- The original producer is outside the entire emitted route, including
ordinal zero. Source uniqueness therefore applies before the first move. -/
theorem producer_unique (p : Parity) (k : Key) (m : Nat) :
    (producer m::(Tile.Construction.Travel.J.trvRoute p k m).map Prod.fst).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,native_unique p k m⟩
  rw [native_moves,List.map_cons,List.map_map]
  simp only [List.mem_cons,Function.comp_def]
  rintro (h|h)
  · have y := congrFun h (1:Fin 3)
    change (1:Int)=2 at y
    omega
  · have hb : producer m∈(Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append]
      exact List.mem_append_left _ h
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hb
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hb
    have lower := cells_y m c hc
    have y := congrFun eq (1:Fin 3)
    change c.2.1=(1:Int) at y
    omega

/-- Positive original bonds and non-backtracking recover every source input
from its genuine predecessor. No whole-stock receiving claim is used. -/
theorem native_inputs (p : Parity) (k : Key) (m i : Nat) (a : StringMove)
    (current : (Tile.Construction.Travel.J.trvRoute p k m)[i]?=some a)
    (d : Direction 3) (orientation : Tile.Construction.Travel.TrvComponentOrient.Oriented a.2 d) :
    nbr a.1 d=previous (producer m) (Tile.Construction.Travel.J.trvRoute p k m) i := by
  apply Tile.Construction.Passes.Tdm.RouteRegistration.chain_inputs
      Tile.Construction.Travel.TrvLabelDir.RecvDir
    (fun _ _ _ h h' => Tile.Construction.Travel.TrvLabelDir.recvDir_functional h h')
    _ _ (producer_unique p k m) (Tile.Construction.Arm.Parents.Travel.route_chain p k m)
    _ _ i a current d orientation
  · intro b hb
    rcases native_entry p k m b hb with h | ⟨r,h⟩
    · refine ⟨ym,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k
    · refine ⟨inR r,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.role_oriented p k r
  · intro b head input oriented
    rw [native_moves,List.head?_cons] at head
    cases head
    have face := Tile.Construction.Travel.TrvComponentOrient.tail0_ym p k
    have known := (Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k).1 _ face
    have same : input=ym := by
      by_contra h
      have other := oriented.2 ym _ face (Ne.symm h)
      exact Direction.opposite_ne_self ym
        (Tile.Construction.Travel.TrvLabelDir.recvDir_functional other known)
    rw [same]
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

/-- The actual occurrence has an internally recovered native input and
predecessor. The reset head and keyed roles retain complete physical tiles. -/
theorem occurrence_entry (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live) :
    ∃ (a : StringMove) (d : Direction 3),
      a∈Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1) ∧
      r.localMove=(a.1,Tile.Construction.Frames.Frozen.tile r.frame.turn a.2) ∧
      Tile.Construction.Travel.TrvComponentOrient.Oriented a.2 d ∧
      r.inputFace=r.frame.direction d ∧
      nbr r.position (r.frame.direction d)=r.predecessorPosition := by
  let xs := Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)
  have positive : 0<word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have moves : r.source.moves r.frame.turn=xs.map
      (fun m => (m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2)) := by
    rw [source]
    exact source_moves word p mode k live r.frame.turn
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have bound : r.index.val<xs.length := lt_of_lt_of_eq r.index.isLt length
  let a := xs[r.index.val]'bound
  have lookup (i : Nat) (hi : i<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[i]'hi=
        ((xs[i]'(lt_of_lt_of_eq hi length)).1,
          Tile.Construction.Frames.Frozen.tile r.frame.turn (xs[i]'(lt_of_lt_of_eq hi
              length)).2) := by
    have same := congrArg (fun ys : List StringMove => ys[i]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hi length),Option.map_some,Option.some.injEq] at same
    exact same
  have move : r.localMove=(a.1,Tile.Construction.Frames.Frozen.tile r.frame.turn a.2) := lookup _ _
  have member : a∈xs := List.getElem_mem bound
  obtain ⟨d,oriented⟩ : ∃d,Tile.Construction.Travel.TrvComponentOrient.Oriented a.2 d := by
    rcases native_entry p k _ a member with h | ⟨role,h⟩
    · refine ⟨ym,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k
    · refine ⟨inR role,?_⟩
      rw [h]
      exact Tile.Construction.Travel.TrvComponentOrient.role_oriented p k role
  have pred : r.predecessorLocal=previous (producer (word.bits.length-1)) xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega),producer,
          Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      funext axis
      fin_cases axis <;>
        simp [headCell,sh,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
          Position.translate_apply,Tile.Checker.TreeStock.pos,ym] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  have aligned : nbr r.localMove.1 d=r.predecessorLocal := by
    rw [move,pred]
    exact native_inputs p k _ r.index.val a (List.getElem?_eq_getElem bound) d oriented
  refine ⟨a,d,member,move,oriented,?_,?_⟩
  · change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=_
    rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ aligned]
  · change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
      d)=
      r.frame.place r.predecessorLocal
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,aligned]

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingStationChain
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every original station column is in the strict past of the actual
route occurrence, irrespective of its current ordinal or later handoff. -/
theorem station_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (column : Fin word.bits.length)
    (index : Fin ((SourcePiece.travelStation word p mode column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a)
      (w : Occurrence), (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.travelStation word p mode column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  exact route_station_writer T
    (Tile.Construction.Travel.StripWriters.travelFamily (code:=code) (hcode:=hcode) (hseed:=hseed)
        word p mode)
    a ha r registered (by rw [source]; trivial)
    (fun r' same entry => by simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry,
                                same,source] at entry)
    (fun before join => by
      rw [source] at join
      cases join with
      | travelReset _ _ _ c final => exact ⟨c,final,rfl⟩)
    column index

private theorem station_guide_position (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (column : Fin word.bits.length) (f : Fin 4) :
    ∃ i : Fin ((SourcePiece.travelStation word p mode column).moves f).length,
      (((SourcePiece.travelStation word p mode column).moves f).get i).1=
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Checker.TreeStock.pos 31 8 6) := by
  let i : Fin 63 := ⟨40,by decide⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i=(31,8,6) := by
      decide +kernel
  let state := Engine.stateAt (.travel mode) word.bits column.val
  let next := Tile.Construction.Travel.TrvControl.step state (word.bits[column.val]'column.isLt)
  let native := (Tile.Checker.TreeStock.pos 31 8 6,Tile.Construction.Travel.TrvGuide.guideTile p
      next i)
  have emitted : native∈Tile.Construction.Travel.TrvStation.stationPiece p state
      (word.bits[column.val]'column.isLt) := by
    unfold Tile.Construction.Travel.TrvStation.stationPiece
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    rw [point]
  have member :
      (Position.translate (columnOrigin word.bits.length column.val) native.1,
        plainTile f native.2)∈(SourcePiece.travelStation word p mode column).moves f := by
    apply List.mem_map.mpr
    refine ⟨_,List.mem_map.mpr ⟨_,emitted,rfl⟩,rfl⟩
  obtain ⟨index,eq⟩ := List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst eq⟩

/-- The original guide cap has a genuine earlier station writer. It cannot
be the current birth, even before the route's last source atom is reached. -/
theorem guide_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live) (column : Fin word.bits.length)
    (position : r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Checker.TreeStock.pos 31 8 6))=(history.placement c).position) : False := by
  obtain ⟨index,eq⟩ := station_guide_position word p mode column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩ := station_writer T a ha r registered word p mode k live source column
      index
  have placed := Tile.Construction.Passes.Out.OutgoingPassWriters.writer_position w
      (.travelStation word p mode column)
    r.frame index ws wf wi
  rw [eq] at placed
  have node := (T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))

private theorem previous_append {L : Type} (pred : Position 3)
    (xs ys : List (PhysicalMove 3 L)) (i : Nat) (bound : i≤xs.length) :
    previous pred (xs++ys) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [previous]
    rw [List.getElem?_append_left (by omega)]

private theorem previous_body (p : Parity) (k : Key) (m i : Nat)
    (bound : i≤(bodyM m).length) :
    previous (producer m) (Tile.Construction.Travel.J.trvRoute p k m) (i+1)=
      previous (P (headCell m)) (bodyM m) i := by
  rw [native_moves]
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j<(bodyM m).length := by omega
    simp only [previous,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]

/-- On an actual non-input face of a body role, an empty reference fibre
means blank. The original source grammar supplies every nonblank receiver. -/
private theorem reference_blank (role : Role) (d : Direction 3)
    (off : d≠inR role)
    (empty : incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys
      (Tile.Construction.Family.SelectKeyedRoute.sourceFaces role) d=∅) :
    Tile.Construction.Family.SelectKeyedRoute.sourceFaces role d=none := by
  cases face : Tile.Construction.Family.SelectKeyedRoute.sourceFaces role d with
  | none => rfl
  | some port =>
    have actual : Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role role) d=some port := face
    rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role role) d port actual with
        ⟨receiver,direction⟩ | direction
    · have input := Tile.Construction.Travel.TrvComponentOrient.recvR_inPort port role receiver.symm
      exact (off (by rw [direction,input];rfl)).elim
    · have inhabited := Tile.Construction.Passes.Out.BtermLiftJ.recv_out (.role role) d port actual
        direction
      change incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys
        (Tile.Construction.Family.SelectKeyedRoute.sourceFaces role) d={_} at inhabited
      rw [empty] at inhabited
      exact (Finset.empty_ne_singleton _ inhabited).elim

/-- The original keyed-body reference route supplies its complete geometric
mask. Its receiver law is used only for the original source Port grammar. -/
theorem body_step_mask (p : Parity) (k : Key) (m i : Nat)
    (old next : PhysicalMove 3 Tile.Construction.Family.SelectKeyedRoute.Port)
    (current : (bodyM m)[i]?=some old) (successor : (bodyM m)[i+1]?=some next) :
    ∃out,nbr old.1 out=next.1 ∧ ∀d,d≠out →
      nbr old.1 d=previous (P (headCell m)) (bodyM m) i ∨
      nbr old.1 d∈Tile.Construction.Passes.Out.BtermLiftJ.blockers m ∨ old.2 d=none := by
  have oldBound := (List.getElem?_eq_some_iff.mp current).1
  have nextBound := (List.getElem?_eq_some_iff.mp successor).1
  have refCurrent : (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)[i]?=some old := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.getElem?_append_left oldBound]
    exact current
  have refNext : (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)[i+1]?=some next := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.getElem?_append_left nextBound]
    exact successor
  have checked := Tile.Construction.Passes.Tdm.RouteRegistration.good_at
      Tile.Construction.Passes.Out.BtermLiftJ.refSys
    (Tile.Construction.Passes.Out.BtermLiftJ.blockers m) (P (headCell m)) _
        (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)
      i old next refCurrent refNext
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,previous_append _ _ _ _ (by omega)]
      at checked
  obtain ⟨role,tile⟩ := Tile.Construction.Travel.TrvComponentOrient.bodyM_role m old
      (List.mem_of_getElem? current)
  have nativeCurrent : (Tile.Construction.Travel.J.trvRoute p k m)[i+1]?=
      some (old.1,relabel (Tile.Construction.Travel.J.portSpell p k) old.2) := by
    rw [native_moves,List.getElem?_cons_succ,List.getElem?_map,current]
    rfl
  have oriented : Tile.Construction.Travel.TrvComponentOrient.Oriented
      (relabel (Tile.Construction.Travel.J.portSpell p k) old.2) (inR role) := by
    rw [tile]
    exact Tile.Construction.Travel.TrvComponentOrient.role_oriented p k role
  have aligned := native_inputs p k m (i+1) _ nativeCurrent (inR role) oriented
  rw [previous_body p k m i (by omega)] at aligned
  obtain ⟨out,edge,receiver,mask⟩ := checked
  refine ⟨out,edge,?_⟩
  intro d different
  by_cases input : d=inR role
  · exact Or.inl (input ▸ aligned)
  · rcases mask d different with prior | blocked | empty
    · exact Or.inl prior
    · exact Or.inr (Or.inl blocked)
    · apply Or.inr; apply Or.inr
      rw [tile] at empty ⊢
      exact reference_blank role d input empty

/-- Source masks for the entire emitted TRAVEL route: the initial reset
head is handled on its actual two faces, followed by the symbolic body. -/
theorem native_step_mask (p : Parity) (k : Key) (m i : Nat) (old next : StringMove)
    (current : (Tile.Construction.Travel.J.trvRoute p k m)[i]?=some old)
    (successor : (Tile.Construction.Travel.J.trvRoute p k m)[i+1]?=some next) :
    ∃out,nbr old.1 out=next.1 ∧ ∀d,d≠out →
      nbr old.1 d=previous (producer m) (Tile.Construction.Travel.J.trvRoute p k m) i ∨
      nbr old.1 d∈Tile.Construction.Passes.Out.BtermLiftJ.blockers m ∨ old.2 d=none := by
  cases i with
  | zero =>
    rw [native_moves,List.getElem?_cons_zero,Option.some.injEq] at current
    subst old
    obtain ⟨suffix,body⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons m
    rw [native_moves,body,List.map_cons] at successor
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at successor
    subst next
    refine ⟨Tile.Checker.TreeStock.zp,?_,?_⟩
    · rw [Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      change P (Tile.Construction.Passes.Out.BtermLiftJ.mv (headCell m) Tile.Checker.TreeStock.zp)=
        P ((0,2,1)+sh (m+1))
      congr 1
      simp [Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
          headCell,sh,Tile.Checker.TreeStock.zp]
    · intro d off
      by_cases input : d=ym
      · exact Or.inl (by rw [input]; rfl)
      · apply Or.inr; apply Or.inr
        change (Tile.Construction.Travel.J.tail0RL d).map (Tile.Construction.Travel.J.spellRL p
            k)=none
        simp only [Tile.Construction.Travel.J.tail0RL,if_neg input,if_neg off,Option.map_none]
  | succ i =>
    rw [native_moves,List.getElem?_cons_succ,List.getElem?_map] at current successor
    obtain ⟨a,ha,heq⟩ := Option.map_eq_some_iff.mp current
    obtain ⟨b,hb,hbeq⟩ := Option.map_eq_some_iff.mp successor
    rw [←heq,←hbeq]
    obtain ⟨out,edge,mask⟩ := body_step_mask p k m i a b ha hb
    refine ⟨out,edge,?_⟩
    intro d off
    rcases mask d off with prior | blocked | blank
    · exact Or.inl (by rw [previous_body p k m i (by have :=
                                                        (List.getElem?_eq_some_iff.mp
                                                        ha).1;omega)];exact prior)
    · exact Or.inr (Or.inl blocked)
    · exact Or.inr (Or.inr (by change (a.2 d).map (Tile.Construction.Travel.J.portSpell p k)=none;rw
                                [blank];rfl))

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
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

/-- The reset head is an actual earlier-or-current source writer even
when the parent route has not reached its terminal handoff. -/
private theorem head_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (position : r.frame.place (P (headCell (word.bits.length-1)))=(history.placement c).position) :
    False := by
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩ := piece_index_writer T _ a ha rfl r registered
    (by rw [source];trivial) 0 (Nat.zero_le _)
  let index : Fin (r.source.moves r.frame.turn).length := ⟨0,by have := r.index.isLt;omega⟩
  have head : (r.source.moves r.frame.turn)[0]?=some
      (P (headCell (word.bits.length-1)),Tile.Construction.Frames.Frozen.tile r.frame.turn
          (tail0Tile p k)) := by
    rw [source,source_moves,native_moves]
    rfl
  have point := congrArg Prod.fst
    (Option.some.inj ((List.getElem?_eq_getElem index.isLt).symm.trans head))
  have placed := writer_position w r.source r.frame index ws wf wi
  rw [List.get_eq_getElem,point] at placed
  have node := (T.1 b (lt_of_le_of_lt hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))

/-- Every reference blocker has an original strict-past source writer or
is an inherited strip need. No reference inventory ownership is inferred. -/
theorem blocker_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (blocked : q∈Tile.Construction.Passes.Out.BtermLiftJ.blockers
        (word.bits.length-1))
    (position : r.frame.place q=(history.placement c).position) : False := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.blockers,List.mem_toFinset,List.mem_map]
      at blocked
  obtain ⟨point,member,rfl⟩ := blocked
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.blockersL,List.mem_cons,List.mem_map,
      List.mem_range] at member
  rcases member with head | stop | ⟨column,bound,rfl⟩
  · rw [head] at position
    exact head_not_birth T c hc a ha r registered word p mode k live source position
  · rw [stop] at position
    change r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)=(history.placement c).position
        at position
    exact fresh (position ▸ route_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r)
  · have positive : 0<word.bits.length := by
      have h := r.nonemptyWord
      rw [source] at h
      exact List.length_pos_of_ne_nil h
    have hc' : column<word.bits.length := by omega
    have coordinate : P ((0,8,6)+sh (column+1))=
        Position.translate (columnOrigin word.bits.length column)
            (Tile.Checker.TreeStock.pos 31 8 6) := by
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc']
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Out.BtermLiftJ.P,sh,Position.translate_apply,
            Tile.Checker.TreeStock.pos] <;> ring
    rw [coordinate] at position
    exact guide_not_birth T c hc a ha r registered word p mode k live source ⟨column,hc'⟩ position

theorem occurrence_step_mask (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃out,nbr r.localMove.1 out=((r.source.moves r.frame.turn)[r.index.val+1]'more).1 ∧
      ∀d,d≠out → nbr r.localMove.1 d=r.predecessorLocal ∨
        nbr r.localMove.1 d∈Tile.Construction.Passes.Out.BtermLiftJ.blockers (word.bits.length-1) ∨
        r.tile (r.frame.direction d)=none := by
  let xs := Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)
  let render : StringMove → StringMove := fun a => (a.1,
                                                      Tile.Construction.Frames.Frozen.tile
                                                      r.frame.turn a.2)
  have moves : r.source.moves r.frame.turn=xs.map render := by
    rw [source]
    exact source_moves word p mode k live r.frame.turn
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have lookup (i : Nat) (hi : i<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[i]'hi=render (xs[i]'(lt_of_lt_of_eq hi length)) := by
    have same := congrArg (fun ys : List StringMove => ys[i]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hi length),Option.map_some,Option.some.injEq] at same
    exact same
  let old := xs[r.index.val]'(lt_of_lt_of_eq r.index.isLt length)
  let next := xs[r.index.val+1]'(lt_of_lt_of_eq more length)
  have move : r.localMove=render old := lookup _ _
  have nextMove : (r.source.moves r.frame.turn)[r.index.val+1]'more=render next := lookup _ _
  have pred : r.predecessorLocal=previous (producer (word.bits.length-1)) xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      have positive : 0<word.bits.length := by
        have h := r.nonemptyWord
        rw [source] at h
        exact List.length_pos_of_ne_nil h
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega),producer,
          Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      funext axis
      fin_cases axis <;>
        simp [headCell,sh,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Out.BtermLiftJ.mv,Tile.Construction.Passes.Out.BtermLiftJ.dv,
          Position.translate_apply,Tile.Checker.TreeStock.pos,ym] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  obtain ⟨out,edge,mask⟩ := native_step_mask p k (word.bits.length-1) r.index.val old next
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
      change Tile.Construction.Frames.Frozen.tile r.frame.turn old.2
        ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            r.frame.turn.val)) d)=none
      simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply]
      rw [blank]
      rfl

/-- The actual raw birth takes the unique unblocked original forward
position. Reference receivers are never used for physical ownership. -/
theorem raw_serial_position {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'more).1 := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  let d := (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm e
  have physical : r.frame.direction d=e := by
    change (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)) d=e
    exact Equiv.apply_symm_apply _ e
  have placed : nbr r.position e=r.frame.place (nbr r.localMove.1 d) := by
    rw [←physical]
    change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
        d)=_
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr r.frame _ d
  obtain ⟨out,edge,mask⟩ := occurrence_step_mask word p mode k live r source more
  have forward : d=out := by
    by_contra different
    rcases mask d different with prior | blocked | blank
    · apply fresh
      rw [position,placed,prior]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact blocker_not_birth T c hc a (hc ▸ha) r registered word p mode k live source fresh
        (nbr r.localMove.1 d) blocked (position.trans placed).symm
    · rw [physical] at blank
      rw [blank] at parentFace
      cases parentFace
  rw [position,placed,forward,edge]

/-- Positive source ordinals retain their original body role and its
true input direction; index zero remains the actual reset head. -/
theorem occurrence_role (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live)
    (positive : 0<r.index.val) :
    ∃role : Role,r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) ∧
      r.inputFace=r.frame.direction (inR role) ∧
      nbr r.position (r.frame.direction (inR role))=r.predecessorPosition := by
  have lookup : ((Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
      (fun a => (a.1,Tile.Construction.Frames.Frozen.tile r.frame.turn a.2)))[r.index.val]?=some
          r.localMove := by
    rw [←source_moves word p mode k live r.frame.turn,←source]
    exact List.getElem?_eq_getElem r.index.isLt
  rw [List.getElem?_map] at lookup
  obtain ⟨native,emitted,eq⟩ := Option.map_eq_some_iff.mp lookup
  obtain ⟨body,role,bodyIndex,bodyTile,full⟩ :=
    Tile.Construction.Travel.TrvNoninitialReceiver.trv_route_noninitial p k (word.bits.length-1)
        r.index.val
      positive native emitted
  rw [full] at eq
  have tile : r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) :=
    (congrArg Prod.snd eq).symm
  obtain ⟨a,d,member,move,oriented,input,adjacent⟩ := occurrence_entry word p mode k live r source
  have same : a.2=roleTile p k role := Tile.Construction.Frames.Frozen.tile_injective r.frame.turn
    ((congrArg Prod.snd move).symm.trans tile)
  rw [same] at oriented
  have dir : d=inR role := by
    by_contra different
    have face := Tile.Construction.Travel.TrvComponentOrient.role_in p k role
    have wrong := oriented.2 (inR role) _ face (Ne.symm different)
    have actual := (Tile.Construction.Travel.TrvComponentOrient.role_oriented p k role).1 _ face
    exact Direction.opposite_ne_self (inR role)
      (Tile.Construction.Travel.TrvLabelDir.recvDir_functional wrong actual)
  rw [dir] at input adjacent
  exact ⟨role,tile,input,adjacent⟩

private theorem route_choice_none (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live) : r.choice=none := by
  have chosen := r.choice_eq
  have zero : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=i
    rw [source]
    rfl
  rw [zero] at chosen
  cases eq : r.choice with
  | none => rfl
  | some value => rw [eq] at chosen;cases chosen

/-- The genuine indexed original next occurrence, with its full source
role and SourceSuccessor data. This does not assume a receiver law. -/
theorem serial_successor (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (r : Occurrence) (source : r.source=.travelRoute word p mode k live) (ref : EntryRef)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (role : Role),
      SourceSuccessor r after ∧ after.source=r.source ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1]'more ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) ∧
      after.inputFace=r.frame.direction (inR role) := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,more⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  have graph : SourceGraph r after := by
    apply SourceGraph.serial r after rfl rfl rfl
    unfold ChoiceStep
    rw [route_choice_none word p mode k live r source]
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
  obtain ⟨role,tile,input,adjacent⟩ := occurrence_role word p mode k live after source
      (by dsimp [after];omega)
  have adjacent' : nbr after.position after.inputFace=r.position := by
    rw [input]
    exact adjacent.trans predecessor
  have serial : Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed r.frame (r.source.moves r.frame.turn)) := by
    rw [source]
    exact Tile.Construction.Arm.Parents.travelRoute_serial word p mode k live r.frame
  have linked := serial r.index.val
    (by simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.length_map] using more)
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.getElem_map] at linked
  change Tile.Construction.Intake.DeliveryLinks.SLink (r.position,r.tile)
      (after.position,after.tile) at linked
  obtain ⟨d,edge,bond⟩ := linked
  have direction : d=after.inputFace :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (edge.trans adjacent'.symm)
  rw [direction] at bond
  obtain ⟨label,childFace,parentFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ bond
  refine ⟨after,role,⟨graph,rfl,predecessor.symm,adjacent',label,childFace,parentFace⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,tile,input⟩

/-- Actual serial births expose exactly the keyed-role whole-stock query.
The whole-stock inverse is a separate theorem, never a new caller field. -/
theorem raw_serial_receiver {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (role : Role),
      SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role) ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile (r.frame.direction (inR role))=some
        (Tile.Construction.Frames.Frozen.label r.frame.turn
            (Tile.Construction.Travel.J.portSpell p k
            (Tile.Construction.Travel.TrvComponentOrient.inPort role))) := by
  obtain ⟨after,role,successor,same,ref,parentEq,none,frame,move,tile,input⟩ :=
    serial_successor word p mode k live r source (.birth (history.rank c)) more
  have placed : (history.placement c).position=after.position := by
    have h := raw_serial_position T c hc a ha parent r registered word p mode k live source more
    change (history.placement c).position=after.frame.place after.localMove.1
    rw [frame,move]
    exact h
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  have back : nbr r.position after.inputFace.opposite=after.position := by
    rw [←successor.adjacent]
    exact nbr_nbr_opposite _ _
  have direction : e=after.inputFace.opposite :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (position.symm.trans (placed.trans back.symm))
  have nativeFace : after.tile after.inputFace=some
      (Tile.Construction.Frames.Frozen.label r.frame.turn
          (Tile.Construction.Travel.J.portSpell p k
          (Tile.Construction.Travel.TrvComponentOrient.inPort role))) := by
    rw [tile,input]
    change Tile.Construction.Frames.Frozen.tile r.frame.turn (roleTile p k role)
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          r.frame.turn.val)) (inR role))=_
    simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply,
      Tile.Construction.Travel.TrvComponentOrient.role_in,Option.map_some]
  obtain ⟨glue,afterFace,beforeFace⟩ := successor.port
  have glueEq := Option.some.inj (afterFace.symm.trans nativeFace)
  rw [glueEq] at beforeFace
  rw [direction] at parentFace childFace
  have labelEq := Option.some.inj (parentFace.symm.trans beforeFace)
  rw [labelEq,Direction.opposite_opposite,input] at childFace
  exact ⟨after,role,successor,ref,parentEq,none,placed,tile,stock,childFace⟩

#check @occurrence_role
#check @serial_successor
#check @raw_serial_receiver
#check @blocker_not_birth
#check @occurrence_step_mask
#check @raw_serial_position
#check @source_moves
#check @native_entry
#check @body_step_mask
#check @native_step_mask
#check @native_inputs
#check @occurrence_entry
#check @station_writer
#check @guide_not_birth
#print axioms occurrence_role
#print axioms serial_successor
#print axioms raw_serial_receiver
#print axioms blocker_not_birth
#print axioms occurrence_step_mask
#print axioms raw_serial_position
#print axioms source_moves
#print axioms native_entry
#print axioms native_unique
#print axioms producer_unique
#print axioms body_step_mask
#print axioms native_step_mask
#print axioms native_inputs
#print axioms occurrence_entry
#print axioms station_writer
#print axioms guide_not_birth
end Tile.Construction.Travel.TrvRouteRegistration
