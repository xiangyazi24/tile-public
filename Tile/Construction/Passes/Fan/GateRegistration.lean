/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fan.HeadRegistration
import Tile.Construction.Passes.Out.WholeReceiver
import Tile.Construction.Odd.AlignHeaderAndEntry

/-! Original FAN-gate parent registration. The source gate's own
predecessor blocks its input; the receiving whole-star fibre identifies
the full first OUT tile. Its word, fork anchor and pending row are built
from the actual registered root, without a future OUT-choice premise. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.GateRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

private theorem gate_index (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) : r.index.val=0 := by
  have h:=r.index.isLt
  simp only [source,Dispatch.SourcePiece.moves,List.length_singleton] at h
  omega
private theorem gate_move (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) :
    r.localMove=(pos (-1) 18 (bayZ bay),Tile.Construction.Passes.Fan.OutGateString.installedGate
        root.side root.fanParity bay) := by
  simp only [Dispatch.Occurrence.localMove,source,Dispatch.SourcePiece.moves,
    gate_index root live bay r source,List.getElem_cons_zero]
  rfl
private theorem gate_frame (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) :
        r.frame=root.fanFrame := by
  simp only [Dispatch.Occurrence.frame,source,Dispatch.SourcePiece.frame]
private theorem gate_predecessor (root : Dispatch.Root) (live : root.fanFinalState=.done)
    (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) :
    r.predecessorLocal=pos (-1) 18 (bayZ bay-1) := by
  simp only [Dispatch.Occurrence.predecessorLocal,gate_index root live bay r source,
    dite_true,source,Dispatch.SourcePiece.producer]
private theorem gate_face_direction (side : Fin 4) (p : Bool) (bay : Bay)
    (e : Direction 3) (label : String)
    (face : Tile.Construction.Passes.Fan.OutGateString.installedGate side p bay e=some label) :
        e=zm ∨ e=zp := by
  rcases e with ⟨axis,sign⟩
  fin_cases side <;> fin_cases axis <;> cases sign
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | (change none=some label at face;cases
                                                              face)

/-- Only the original source table's state-count fields are exposed.
No station rows, stock or arbitrary controls are enumerated. -/
private theorem row_one_mem (side : Fin 4) (odd b : Bool) :
    (cbpData side odd).rowOf 1 b false∈(cbpData side odd).rows := by
  cases odd with
  | false =>
    exact (Tile.Construction.Passes.Cbp.StationLinks.even_wf side).rowOf_mem 1
      (by fin_cases side <;> decide +kernel) b false
  | true =>
    exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).rowOf_mem 1
      (by fin_cases side <;> decide +kernel) b false

private theorem outer_zm (side : Fin 4) :
    Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
        zm=zm := by
  fin_cases side <;> rfl
private theorem outer_zp (side : Fin 4) :
    Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
        zp=zp := by
  fin_cases side <;> rfl

private theorem native_lu (side : Fin 4) (odd : Bool) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l=>Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).luTile 1))=Tile.Construction.Passes.Fan.OutGateString.installedOutLU
            side odd := by
  unfold Tile.Construction.Passes.Fan.OutGateString.installedOutLU
      Tile.Construction.Passes.Fan.OutGateString.taggedOutLU
  apply congrArg (Tile.Construction.Frames.Frozen.tile
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side))
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map]
  cases odd <;> rfl

private theorem out_target (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (r : Dispatch.Occurrence) (source : r.source=.fanGate root live bay) (ref : EntryRef) :
    ∃after : Occurrence,Dispatch.OutgoingJoin r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=root.bayFrame bay ∧
      after.localMove=(pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU
          root.side (!root.fanParity)) ∧
      after.predecessorLocal=pos (-1) 1 0 := by
  let word:=root.bayWord bay r.parent
  have positive : 0<word.bits.length := by
    rw [show word.bits=(root.bayWord bay r.parent).bits from rfl,
        Tile.Construction.Transport.BayWord.bayWord_bits]
    exact Nat.zero_lt_succ _
  let column : Fin word.bits.length:=⟨0,positive⟩
  let row:=(cbpData root.side (!root.fanParity)).rowOf 1 (word.bits[0]'positive) false
  let trace : OutColumn root.side (!root.fanParity) word.bits column:=
    {writtenPrefix:=[],state:=1,path:=Tile.Construction.Select.PrefixEffect.OutputPath.nil 1,
      row:=row,row_mem:=row_one_mem _ _ _,source_eq:=rfl,read_eq:=rfl}
  obtain ⟨rest,slots⟩:=List.head?_eq_some_iff.mp
    (Tile.Construction.Return.KeyedReturnLinks.slots_head root.side (!root.fanParity) row.b row.bp)
  let piece : SourcePiece:=.outStation word root.side (!root.fanParity) column trace
  have length : 0<(piece.moves (root.bayFrame bay).turn).length := by
    simp only [piece,SourcePiece.moves,List.length_map]
    rw [slots]
    exact Nat.zero_lt_succ _
  let after : Occurrence:=⟨ref,r.ref,piece,root.bayFrame bay,by
      change root.fanFrame.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side
      rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn,
          Tile.Construction.Passes.Out.LaunchForkUniform.frame_eq],
    List.ne_nil_of_length_pos positive,⟨0,length⟩,none,by
      change false=(((cbpData root.side (!root.fanParity)).slots row.b row.bp).take 1).any
        (fun slot=>decide (slot.2.2=Tile.Construction.Select.Select.Mode.choice))
      rw [slots];rfl⟩
  have move :
      after.localMove=(pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU
      root.side (!root.fanParity)) := by
    have head : (piece.moves (root.bayFrame bay).turn).head?=some
        (pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side
            (!root.fanParity)) := by
      simp only [piece,SourcePiece.moves,List.head?_map]
      rw [slots]
      simp only [List.head?_cons,Option.map_some]
      apply congrArg some
      simp only [Prod.fst,Prod.snd,column,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero]
      apply Prod.ext
      · funext axis;fin_cases axis <;> rfl
      · rw [Tile.Construction.Odd.InitialDispatchReification.cbp_tile_lu]
        exact native_lu root.side (!root.fanParity)
    have get : (piece.moves (root.bayFrame bay).turn)[0]?=some
        (pos (-1) 1 1,Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side
            (!root.fanParity)) := by
      simpa only [List.head?_eq_getElem?] using head
    rw [List.getElem?_eq_getElem length] at get
    exact Option.some.inj get
  refine ⟨after,?_,rfl,rfl,rfl,rfl,move,?_⟩
  · change Dispatch.OutgoingJoin r after
    simp only [Dispatch.OutgoingJoin,source]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    change after.localMove.2=Dispatch.fanTile root.side (bfLauncherTile (!root.fanParity))
    rw [move]
    exact (Tile.Construction.Passes.Out.FanOutGateWhole.sourceLauncher_eq_installedOutLU root.side
        (!root.fanParity)).symm
  · change (if h : (0 : Nat)=0 then piece.producer else _)=_
    rw [dif_pos rfl]
    change Position.translate (cbpStationOrigin root.side (!root.fanParity) word.bits.length 0)
        (pos (-1) 1 0)=_
    rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_zero]
    funext axis;fin_cases axis <;> rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Every original FAN gate fixes the actual OUT entry, full source word
and fork anchor. The gate's occupied predecessor blocks its input. -/
theorem raw_fan_gate_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source=.dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (source : r.source=.fanGate root live bay) :
    ∃after : Occurrence,Dispatch.OutgoingSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have move:=gate_move root live bay r source
  have frame:=gate_frame root live bay r source
  have tile : r.tile=Tile.Construction.Passes.Fan.OutGateString.installedGate root.side
      root.fanParity bay:=congrArg Prod.snd move
  obtain ⟨label,parentFace,childFace⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _
      positive
  have face : Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay
      e=some label:=
    tile ▸ parentFace
  have forward : e=zp := by
    rcases gate_face_direction root.side root.fanParity bay e label face with back | top
    · exfalso
      apply fresh
      have old:=Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.dispatch r : AuthSource code hcode hseed)
      have pred : nbr r.position zm=r.predecessorPosition := by
        change nbr (r.frame.place r.localMove.1) zm=r.frame.place r.predecessorLocal
        rw [move,gate_predecessor root live bay r source]
        have rz : (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn) zm=zm := by
          rw [frame,Tile.Construction.Passes.Fan.Links.fanFrame_turn]
          exact outer_zm root.side
        rw [←rz,Tile.Construction.Return.KeyedReturnContact.place_nbr]
        congr 1
        funext axis
        fin_cases axis <;> simp [nbr,Position.translate_apply,pos,zm,Direction.step,
          AxisSign.coefficient,Pi.single_apply] <;> omega
      rw [position,back,pred]
      exact old
    · exact top
  have childTile :
      (history.placement c).tile=Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side
      (!root.fanParity) := by
    apply Tile.Construction.Passes.Out.FanOutWhole.gate_output_receiver root.side root.fanParity bay
        _ stock
    rwa [tile,forward] at positive
  obtain ⟨after,graph,href,hpar,hnone,afterFrame,afterMove,afterPred⟩:=
    out_target root live bay r source (.birth (history.rank c))
  have edge : nbr r.position zp=after.position := by
    change nbr (r.frame.place r.localMove.1) zp=after.frame.place after.localMove.1
    rw [move,frame,afterMove,afterFrame]
    have rz : (Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn) zp=zp := by
      rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn]
      exact outer_zp root.side
    rw [←rz,Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change root.fanFrame.place (nbr (pos (-1) 18 (bayZ bay)) zp)=
      (root.fanFrame.shift (pos 0 17 (bayZ bay))).place (pos (-1) 1 1)
    rw [Tile.Construction.Tower.PredCell.shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [nbr,Position.translate_apply,pos,zp,Direction.step,
      AxisSign.coefficient,Pi.single_apply] <;> omega
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [afterFrame,afterPred,move,frame]
    change (root.fanFrame.shift (pos 0 17 (bayZ bay))).place (pos (-1) 1 0)=_
    rw [Tile.Construction.Tower.PredCell.shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,pos]
  have input : after.inputFace=zm := by
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal)=_
    rw [afterMove,afterPred]
    have eq : Tile.Construction.Select.Select.routeDirection (pos (-1) 1 1) (pos (-1) 1 0)=zm:=by
        decide +kernel
    rw [eq,afterFrame]
    change (Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn) zm=zm
    rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn]
    exact outer_zm root.side
  have nodeTile : (history.placement c).tile=after.tile:=
    childTile.trans (congrArg Prod.snd afterMove).symm
  have actualEdge : nbr r.position e=after.position := by rw [forward];exact edge
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,hnone,
    Prod.ext (position.trans actualEdge) nodeTile⟩
  · rw [input,←edge]
    exact nbr_nbr_opposite _ zp
  · refine ⟨label,?_,?_⟩
    · rw [input,←nodeTile]
      rw [forward] at childFace
      exact childFace
    · rw [input]
      change r.tile zp=some label
      rwa [forward] at parentFace

/-- Complete original FAN-gate admission with no caller receiver, input,
row, word or handoff hypothesis. -/
theorem raw_fan_gate_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source=.dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (source : r.source=.fanGate root live bay) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hpar,none,node⟩:=raw_fan_gate_node T c hc a ha parent r registered
      root live bay source
  have bound:=(prevOf T c hc a ha).choice_bound
  rw [registered] at bound
  exact s3_lift raw c a ha (prevOf T c hc) parent r after registered bound.1 successor.graph href
      hpar none
    successor.position successor.adjacent successor.port node.symm

end
end Tile.Construction.Passes.Fan.GateRegistration
#check @Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_node
#check @Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_admitted
#print axioms Tile.Construction.Passes.Fan.GateRegistration.row_one_mem
#print axioms Tile.Construction.Passes.Fan.GateRegistration.native_lu
#print axioms Tile.Construction.Passes.Fan.GateRegistration.out_target
#print axioms Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_node
#print axioms Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_admitted
