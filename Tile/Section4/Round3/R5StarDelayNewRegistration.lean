/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOutReturnRegistration
import Tile.Section4.Round3.R5StarDelayTravelSeam

/-! Complete original repaired DELAY deposit-parent registration. Native
source predecessors block the assigned input directly, including ordinal zero.
Fresh internal fibres and the original tail/TRAVEL boundary fibres retain
all parameters, full tiles, frames and raw birth bindings. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDelayNewRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Section4.U4 DelayStructuralControl
open DelayDepositRepairStock DelayDepositRepairInternal
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep R5StarSeamLifts
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep R5StarOutgoingSource
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N

private abbrev Dep (run : DelayRun) := ∃ ph bit first final, run.key = .deposit ph bit first final
private abbrev origin (run : DelayRun) := columnOrigin run.word.bits.length (run.word.bits.length-1)
private abbrev pointPos (a : Params) (i : Fin (newPoints a).length) :=
  DelayStructuralStageGeometry.pointPosition (DelayStructuralRoutePrefix.point (newPoints a) i)
private abbrev priorPos (a : Params) (i : Fin (newPoints a).length) :=
  DelayStructuralStageGeometry.pointPosition
    (DelayStructuralRoutePrefix.prior (newPoints a) DelayDepositRepairGeometry.producer i)

private theorem source_length (run : DelayRun) (dep : Dep run) (j : Fin 4) :
    ((SourcePiece.delayNew run dep).moves j).length = (newPoints (depositParams run dep)).length := by
  simp only [SourcePiece.moves,List.length_map,List.length_finRange]

private def sourceIndex (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source = .delayNew run dep) : Fin (newPoints (depositParams run dep)).length :=
  ⟨r.index.val, by
    have length:=congrArg (fun P : SourcePiece => (P.moves r.frame.turn).length) source
    rw [source_length] at length
    exact lt_of_lt_of_eq r.index.isLt length⟩

private theorem source_move (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source = .delayNew run dep) :
    r.localMove = (Position.translate (origin run) (pointPos (depositParams run dep) (sourceIndex run dep r source)),
      newTile (depositParams run dep) r.frame.turn (sourceIndex run dep r source)) := by
  unfold Occurrence.localMove
  simp only [source,SourcePiece.moves,List.getElem_map,List.getElem_finRange]
  rfl

private theorem source_last (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source=.delayNew run dep)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(Position.translate (origin run)
      (pointPos (depositParams run dep) (DelayDepositRepairContacts.lastIndex (depositParams run dep))),
      newTile (depositParams run dep) r.frame.turn (DelayDepositRepairContacts.lastIndex (depositParams run dep))) := by
  have length:=congrArg (fun P : SourcePiece => (P.moves r.frame.turn).length) source
  rw [source_length] at length
  have eq : sourceIndex run dep r source=DelayDepositRepairContacts.lastIndex (depositParams run dep) := by
    apply Fin.ext
    dsimp only [sourceIndex,DelayDepositRepairContacts.lastIndex]
    omega
  rw [source_move run dep r source,eq]

private theorem source_previous (run : DelayRun) (dep : Dep run) (s : SourcePiece)
    (source : s = .delayNew run dep) (j : Fin 4) (k : Nat)
    (bound : k < (s.moves j).length) :
    (if h : k=0 then s.producer else ((s.moves j)[k-1]'(by omega)).1) =
      Position.translate (origin run) (priorPos (depositParams run dep)
        ⟨k, by rw [source,source_length] at bound; exact bound⟩) := by
  subst s
  by_cases zero : k=0
  · simp only [dif_pos zero,SourcePiece.producer,priorPos,DelayStructuralRoutePrefix.prior,
      Fin.val_mk,zero,ite_true,DelayDepositRepairGeometry.producer]
    rfl
  · simp only [dif_neg zero,priorPos,DelayStructuralRoutePrefix.prior,Fin.val_mk,if_neg zero,
      SourcePiece.moves,List.getElem_map,List.getElem_finRange]
    rfl

private theorem source_predecessor (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source = .delayNew run dep) :
    r.predecessorLocal = Position.translate (origin run)
      (priorPos (depositParams run dep) (sourceIndex run dep r source)) :=
  source_previous run dep r.source source r.frame.turn r.index.val r.index.isLt

private theorem input_neighbor (a : Params) (i : Fin (newPoints a).length) :
    nbr (pointPos a i) (newInputFace a i) = priorPos a i := by
  have h := List.isChain_iff_getElem.mp (producer_newPoints_chain a) i.val
    (by simp only [List.length_cons]; omega)
  have hp := (DelayStructuralPrefixAdjacency.adjacent_geometry _ _ h).1
  have hd := (DelayStructuralPrefixAdjacency.adjacent_geometry _ _ h).2
  have rev := nbr_nbr_opposite
    (DelayStructuralStageGeometry.pointPosition
      ((DelayDepositRepairGeometry.producer :: newPoints a)[i.val]'(by simp only [List.length_cons]; omega)))
    (FanStructuralGuide.toward
      ((DelayDepositRepairGeometry.producer :: newPoints a)[i.val]'(by simp only [List.length_cons]; omega))
      ((DelayDepositRepairGeometry.producer :: newPoints a)[i.val+1]'(by simp only [List.length_cons]; omega)))
  rw [hp] at rev
  rw [← hd] at rev
  simpa only [newInputFace,priorPos,pointPos,prior_eq_extended,
    List.getElem_cons_succ,DelayStructuralRoutePrefix.point] using rev

private theorem source_choice_none (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source = .delayNew run dep) : r.choice=none := by
  have h := r.choice_eq
  have hf : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source]; rfl
  rw [hf] at h
  cases hc : r.choice with
  | none => rfl
  | some v => rw [hc] at h; cases h

/-- Fresh output labels have one full physical U* receiver. The two
assigned-input cases are retained until actual predecessor occupancy excludes them. -/
private theorem internal_receiver (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (child : PhysicalTile 3 String) (member : child ∈ starInventory.stock)
    (e : Direction 3) (g : String)
    (face : newTile a j i e = some g) (recv : child e.opposite = some g)
    (notInput : e ≠ (FrameAction.standard String).rotDir j (newInputFace a i)) :
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      child = newTile a j ⟨i.val+1,hi⟩) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a)=some (d,l) ∧
      e=(FrameAction.standard String).rotDir j d ∧
      child ∈ starInventory.fibre e.opposite (some (DelayDepositRepairLabels.boundaryRendered l j))) := by
  rcases newTile_face_source a j i e g face with h | h | ⟨hi,he,hg⟩ | ⟨d,l,hi,hf,he,hg⟩
  · exact False.elim (notInput h.2.1)
  · exact False.elim (notInput h.2.1)
  · left
    refine ⟨hi,he,?_⟩
    have hm := Inventory.mem_fibre.mpr ⟨member,recv⟩
    rw [he,hg,star_internal_fibre a j i hi] at hm
    exact Finset.mem_singleton.mp hm
  · right
    refine ⟨d,l,hi,hf,he,?_⟩
    exact Inventory.mem_fibre.mpr ⟨member,hg ▸ recv⟩

private theorem serial_target (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source=.delayNew run dep) (ref : EntryRef)
    (more : (sourceIndex run dep r source).val+1 < (newPoints (depositParams run dep)).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      after.localMove=(Position.translate (origin run)
        (pointPos (depositParams run dep) ⟨(sourceIndex run dep r source).val+1,more⟩),
        newTile (depositParams run dep) r.frame.turn ⟨(sourceIndex run dep r source).val+1,more⟩) := by
  have bound : r.index.val+1 < (r.source.moves r.frame.turn).length := by
    have length:=congrArg (fun P : SourcePiece => (P.moves r.frame.turn).length) source
    rw [source_length] at length
    exact lt_of_lt_of_eq more length.symm
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,bound⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · unfold ChoiceStep; rw [source_choice_none run dep r source]; exact Or.inl rfl
  · change (if h : r.index.val+1=0 then _ else _) = _
    rw [dif_neg (by omega)]; rfl
  · exact source_move run dep after source

private theorem frame_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (QT.rhoPow f.turn.val)
  exact add_left_cancel h

private theorem input_of_neighbor (r : Occurrence) (e : Direction 3)
    (h : nbr r.position e = r.predecessorPosition) : r.inputFace=e := by
  let d := (OwnedFrame.turnJ r.frame.turn).symm e
  have hd : r.frame.direction d=e := by
    change (OwnedFrame.turnJ r.frame.turn) ((OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have localEdge : nbr r.localMove.1 d=r.predecessorLocal := by
    apply frame_injective r.frame
    rw [← R5StarKeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [hd]
    exact h
  change r.frame.direction (PassDriverSelect.routeDirection r.localMove.1 r.predecessorLocal)=e
  rw [R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ localEdge]
  exact hd

private theorem first_get {α : Type} (xs : List α) (m : α)
    (bound : 0<xs.length) (head : xs.head?=some m) : xs[0] = m := by
  cases xs with
  | nil => simp at bound
  | cons a xs => exact Option.some.inj head

private theorem tail_target (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source=.delayNew run dep) (ref : EntryRef)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first false)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorPosition=r.position ∧
      after.localMove=(Position.translate (origin run) (pos 31 8 5),
        DelayDepositFBoundary.dlyRenderedTile r.frame.turn
          (DelayStructuralRouteContinuation.tailForkTile run.mode run.parity run.key)) := by
  have cont : DelayStructuralWest.continuing run.key=true := by rw [hk]; rfl
  have hw : run.word.bits ≠ [] := by
    have h:=r.nonemptyWord; rw [source] at h; exact h
  have hL : 0<run.word.bits.length := List.length_pos_iff.mpr hw
  let piece : SourcePiece := .delayTail run dep cont
  have hh := R5StarDelayReturnParents.delayTail_head run dep cont r.frame
  have hh' : (piece.moves r.frame.turn).head?=some
      (Position.translate (origin run) (pos 31 8 5),
        DelayDepositFBoundary.dlyRenderedTile r.frame.turn
          (DelayStructuralRouteContinuation.tailForkTile run.mode run.parity run.key)) := by
    have hx : pos (-1+32*(run.word.bits.length:Int)) 8 5=
        Position.translate (origin run) (pos 31 8 5) := by
      dsimp only [origin]
      rw [R5StarFupLinks.columnOrigin_eq (by omega)]
      funext d; fin_cases d <;> simp [Position.translate_apply,pos] <;> omega
    simp only [R5StarDeliveryMoves.placed,List.head?_map] at hh
    rw [hx] at hh
    cases hm : (piece.moves r.frame.turn).head? with
    | none => rw [hm] at hh; cases hh
    | some m =>
      rw [hm,Option.map_some] at hh
      have he := Option.some.inj hh
      have hp := frame_injective r.frame (congrArg Prod.fst he)
      have equal : m=(Position.translate (origin run) (pos 31 8 5),
          DelayDepositFBoundary.dlyRenderedTile r.frame.turn
            (DelayStructuralRouteContinuation.tailForkTile run.mode run.parity run.key)) := by
        injection he with hpos htile
        exact Prod.ext (frame_injective r.frame hpos) htile
      exact congrArg some equal
  have nonempty : 0<(piece.moves r.frame.turn).length := by
    cases he : piece.moves r.frame.turn with
    | nil => rw [he] at hh'; cases hh'
    | cons m ms => simp
  let after : Occurrence := ⟨ref,r.ref,piece,r.frame,by
      have h:=r.frame_eq; rw [source] at h; exact h,hw,⟨0,nonempty⟩,none,rfl⟩
  have move : after.localMove=(Position.translate (origin run) (pos 31 8 5),
      DelayDepositFBoundary.dlyRenderedTile r.frame.turn
        (DelayStructuralRouteContinuation.tailForkTile run.mode run.parity run.key)) := by
    exact first_get _ _ nonempty hh'
  refine ⟨after,SourceGraph.join r after ?_ rfl last rfl ?_,rfl,rfl,rfl,rfl,?_,move⟩
  · rw [source]; exact PieceJoin.delayRejoin run dep cont
  · change JoinChoice r after
    unfold JoinChoice
    rw [source]
    exact (source_choice_none run dep r source).symm
  · have lastMove := source_last run dep r source last
    have lastPoint := (DelayDepositRepairContacts.continuing_last_geometry
      (depositParams run dep) ph bit first hk).1
    dsimp only [pointPos] at lastMove
    rw [lastPoint] at lastMove
    change r.frame.place (Position.translate (origin run) (pos 32 8 5))=r.position
    exact congrArg (fun m : StringMove => r.frame.place m.1) lastMove.symm

private theorem final_first (run : DelayRun) (ph : Nat) (hL : 0<run.original.bits.length)
    (f : NativeFrame) :
    let w:=run.word.write run.original.bits
    let p:=uniformLaunch run.parity ph
    let mu:=DelayDepositTravelBoundary.travelMode run.mode
    (R5StarDeliveryMoves.placed f
      ((SourcePiece.travelStation w p mu ⟨0,hL⟩).moves f.turn)).head?=
      some (f.place (pos (-1) 1 1),DelayDepositTravelBoundary.renderedLU f.turn run.mode p) := by
  dsimp only
  rw [R5StarArmParents.travelStation_head]
  have hc : columnOrigin (run.word.write run.original.bits).bits.length 0=pos 0 0 0 := by
    change columnOrigin run.original.bits.length 0=pos 0 0 0
    simpa [pos] using R5StarDispatchCube.columnOrigin_coords run.original.bits.length 0 hL
  rw [hc]
  have hs : Engine.stateAt (.travel (DelayDepositTravelBoundary.travelMode run.mode))
      (run.word.write run.original.bits).bits 0=TravelTrvR5Control.initial
        (DelayDepositTravelBoundary.travelMode run.mode) := rfl
  rw [hs,plainTile_eq]
  simp [DelayDepositTravelBoundary.renderedLU,DelayDepositTravelBoundary.initialLU,
    TravelTrvR5Reader.readerTile,NativeFrame.place,Position.translate,pos]

private theorem boundary_receiver (a : Params) (j : Fin 4)
    (child : PhysicalTile 3 String) (d : Direction 3) (l : DelayStructuralCore.Label)
    (hf : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a)=some (d,l))
    (member : child ∈ starInventory.fibre
      (((FrameAction.standard String).rotDir j d).opposite)
      (some (DelayDepositRepairLabels.boundaryRendered l j))) :
    (∃ ph bit first, key a=.deposit ph bit first false ∧ d=xm ∧
      child=DelayDepositFBoundary.dlyRenderedTile j
        (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a))) ∨
    (∃ ph bit first, key a=.deposit ph bit first true ∧ d=zp ∧
      child=DelayDepositTravelBoundary.renderedLU ((1:Fin 4)+j) a.1 (uniformLaunch a.2.1 ph)) := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  cases final with
  | false =>
    have parts : d=xm ∧ l=.route a.1 a.2.1 (key a) .tailFork := by
      simpa only [DelayStructuralRoutePrefix.prefixFinal,hk,Option.some.injEq,Prod.mk.injEq]
        using hf.symm
    rcases parts with ⟨rfl,rfl⟩
    have cont : DelayStructuralWest.continuing (key a)=true := by rw [hk]; rfl
    have hm := member
    rw [← frame_opposite,show xm.opposite=xp from rfl,
      DelayDepositBoundaryEncoding.boundary_tail] at hm
    change child ∈ starInventory.fibre ((FrameAction.standard String).rotDir j xp)
      (some (DelayDepositP5Boundary.framedQuery (.tail a.1 a.2.1 (key a)) j)) at hm
    have fibre:=DelayDepositRepairFibres.continuing_tail_fibre j a.1 a.2.1 a.2.2.val cont
    change starInventory.fibre ((FrameAction.standard String).rotDir j xp)
      (some (DelayDepositP5Boundary.framedQuery (.tail a.1 a.2.1 (key a)) j))=_ at fibre
    rw [fibre] at hm
    exact Or.inl ⟨ph,bit,first,hk,rfl,Finset.mem_singleton.mp hm⟩
  | true =>
    have parts : d=zp ∧ l=.gate a.1 (uniformLaunch a.2.1 ph) := by
      simpa only [DelayStructuralRoutePrefix.prefixFinal,hk,Option.some.injEq,Prod.mk.injEq]
        using hf.symm
    rcases parts with ⟨rfl,rfl⟩
    rw [DelayDepositRepairContacts.frame_zp,DelayDepositRepairLabels.boundary_gate,
      show zp.opposite=zm from rfl,DelayDepositRepairFibres.travel_gate_fibre] at member
    exact Or.inr ⟨ph,bit,first,hk,rfl,Finset.mem_singleton.mp member⟩

private theorem place_z (f : NativeFrame) (q : Position 3) :
    f.place q (2:Fin 3)=f.origin 2+q 2 := by
  rcases f with ⟨o,j⟩
  fin_cases j <;> simp [NativeFrame.place,QuarterTurn.rotatePosition,QT.rhoPow,QT.comp,QT.rho,
    Position.translate,pos,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]

private theorem final_target
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx pass : Nat}
    (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source=.delayNew run dep) (ref : EntryRef)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx pass ⟨run.word,.delay run⟩ r.frame)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.predecessorPosition=r.position ∧
      nbr r.position zp=after.position ∧
      after.tile=DelayDepositTravelBoundary.renderedLU ((1:Fin 4)+r.frame.turn)
        run.mode (uniformLaunch run.parity ph) := by
  have hf : r.frame=run.frame := by have h:=r.frame_eq; rw [source] at h; exact h
  have hw : run.word.bits ≠ [] := by have h:=r.nonemptyWord; rw [source] at h; exact h
  have hlen : run.word.bits.length=run.original.bits.length := DelayStructuralWord.stageRow_length _ _
  have hL : 0<run.original.bits.length := by rw [← hlen]; exact List.length_pos_iff.mpr hw
  let w:=run.word.write run.original.bits
  let p:=uniformLaunch run.parity ph
  let mu:=DelayDepositTravelBoundary.travelMode run.mode
  let f:=run.turnedFrame
  let piece : SourcePiece := .travelStation w p mu ⟨0,hL⟩
  have firstPlaced := final_first run ph hL f
  have firstLocal : (piece.moves f.turn).head?=some
      (pos (-1) 1 1,DelayDepositTravelBoundary.renderedLU f.turn run.mode p) := by
    simp only [R5StarDeliveryMoves.placed,List.head?_map] at firstPlaced
    cases hm : (piece.moves f.turn).head? with
    | none => rw [hm] at firstPlaced; cases firstPlaced
    | some m =>
      rw [hm,Option.map_some] at firstPlaced
      have he:=Option.some.inj firstPlaced
      have equal : m=(pos (-1) 1 1,DelayDepositTravelBoundary.renderedLU f.turn run.mode p) := by
        injection he with hpos htile
        exact Prod.ext (frame_injective f hpos) htile
      exact congrArg some equal
  have nonempty : 0<(piece.moves f.turn).length := by
    cases he : piece.moves f.turn with
    | nil => rw [he] at firstLocal; cases firstLocal
    | cons m ms => simp
  let after : Occurrence := ⟨ref,r.ref,piece,f,by trivial,List.ne_nil_of_length_pos hL,
    ⟨0,nonempty⟩,none,rfl⟩
  have afterMove : after.localMove=(pos (-1) 1 1,
      DelayDepositTravelBoundary.renderedLU f.turn run.mode p) := by
    exact first_get _ _ nonempty firstLocal
  have hand : r.source.handoff r.frame=some (.outgoing piece.context f) := by
    rw [source]; simp only [SourcePiece.handoff,hk]; rfl
  have oldLast : ((R5StarArmPasses.passPieces ⟨run.word,.delay run⟩).flatMap
      (fun P=>R5StarDeliveryMoves.placed r.frame (P.moves r.frame.turn))).getLast?=
      some (r.position,r.tile) := by
    have he : R5StarArmPasses.delayEnd run=[SourcePiece.delayNew run dep] := by
      unfold R5StarArmPasses.delayEnd
      split <;> simp_all [DelayStructuralWest.continuing]

    have hr := R5StarArmParents.delayNew_last run dep r.frame
    change _=some (r.frame.place r.localMove.1,r.localMove.2)
    rw [source_last run dep r source last]
    simp only [R5StarArmPasses.passPieces,R5StarArmPasses.delayPieces,he,List.flatMap_append,
      List.flatMap_singleton,List.getLast?_append]
    rw [hr]
    simp only [Option.some_or]
  have newHead : ((R5StarArmPasses.passPieces piece.context).flatMap
      (fun P=>R5StarDeliveryMoves.placed f (P.moves f.turn))).head?=some (after.position,after.tile) := by
    change ((R5StarArmPasses.passPieces ⟨w,.travel p mu⟩).flatMap
      (fun P=>R5StarDeliveryMoves.placed f (P.moves f.turn))).head?=
      some (f.place after.localMove.1,after.localMove.2)
    rw [afterMove]
    have hfirst:=final_first run ph hL f
    have hblock := R5StarFupLinks.head?_flatMap hL
      (fun c : Fin w.bits.length=>R5StarDeliveryMoves.placed f ((SourcePiece.travelStation w p mu c).moves f.turn)) hfirst
    simpa only [R5StarArmPasses.passPieces,R5StarArmPasses.travelPieces,List.flatMap_append,
      List.flatMap_map,Function.comp_def,w,WordVersion.write] using R5StarFupLinks.head?_append_of hblock
  obtain ⟨ctx,g,ht,seam⟩:=R5StarDelayTravelSeam.scheduled_delay_travel_seam run r.frame hA ph bit first hk
  have he : ctx=piece.context ∧ g=f := by
    rw [show (SourcePiece.delayNew run ⟨ph,bit,first,true,hk⟩).handoff r.frame=
      r.source.handoff r.frame by rw [source]] at ht
    rw [hand] at ht
    have hh:=HandoffTarget.outgoing.inj (Option.some.inj ht)
    exact ⟨hh.1.symm,hh.2.symm⟩
  rcases he with ⟨rfl,rfl⟩
  obtain ⟨d,neighbor,positive⟩ := seam _ _ oldLast newHead
  have oldZ : r.position (2:Fin 3)=run.entryFrame.origin 2 := by
    have lastMove:=source_last run dep r source last
    have fields:=R5StarDelayHandoffEntry.final_key_data run ph bit first hk
    obtain ⟨rfl,rfl,_,_⟩:=fields
    dsimp only [pointPos] at lastMove
    rw [(DelayDepositRepairContacts.final_last_geometry (depositParams run dep) ph hk).1] at lastMove
    change r.frame.place r.localMove.1 2=_
    rw [lastMove,place_z,hf]
    have ho : origin run (2:Fin 3)=0 := by
      dsimp only [origin]
      rw [R5StarFupLinks.columnOrigin_eq (by have := List.length_pos_iff.mpr hw; omega)]
      rfl
    change run.entryFrame.place (pos 0 (17*(run.generation:Int)) 0) 2+
      ((origin run).translate (pos 45 (DelayStructuralRouteGeometry.depositOffset ph+4) 0)) 2=_
    rw [place_z]
    simp only [Position.translate_apply,ho]
    change run.entryFrame.origin 2+0+(0+0)=run.entryFrame.origin 2
    omega
  have newZ : after.position (2:Fin 3)=run.entryFrame.origin 2+1 := by
    change f.place after.localMove.1 2=_
    rw [afterMove,place_z]
    change run.entryFrame.place (pos (32*(run.original.bits.length:Int)+12)
      (32*(run.original.bits.length:Int)-12) 0) 2+1=_
    rw [place_z]
    simp [pos]
  have hd : d=zm := by
    have hz:=congrFun neighbor (2:Fin 3)
    change d.step 2+after.position 2=r.position 2 at hz
    rw [oldZ,newZ] at hz
    rcases d with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      norm_num [Direction.step,AxisSign.coefficient,zm,Pi.single_apply,Fin.ext_iff] at hz
    all_goals first | rfl | omega
  subst d
  have adj : nbr after.position zm=r.position := neighbor
  have forward : nbr r.position zp=after.position := by
    rw [← adj]; exact nbr_nbr_opposite _ _
  have pred : after.predecessorPosition=r.position := by
    have hp : after.predecessorPosition=nbr after.position zm := by
      change f.place piece.producer=nbr (f.place after.localMove.1) zm
      rw [afterMove]
      have hs := R5StarKeyedReturnContact.place_nbr f (pos (-1) 1 1) zm
      have hc : columnOrigin w.bits.length 0=pos 0 0 0 := by
        simpa [pos] using R5StarDispatchCube.columnOrigin_coords w.bits.length 0 hL
      change f.place (Position.translate (columnOrigin w.bits.length 0) (pos (-1) 1 0))=_
      rw [hc]
      have hd : OwnedFrame.turnJ f.turn zm=zm := by
        obtain ⟨fo,ft⟩:=f
        fin_cases ft <;> rfl
      rw [hd,show nbr (pos (-1) 1 1) zm=pos (-1) 1 0 from by decide] at hs
      have hz : Position.translate (pos 0 0 0) (pos (-1) 1 0)=pos (-1) 1 0 := by
        funext k; fin_cases k <;> rfl
      rw [hz]
      exact hs.symm
    exact hp.trans adj
  refine ⟨after,SourceGraph.handoff r after hand last rfl rfl,rfl,rfl,rfl,pred,forward,?_⟩
  change (after.localMove).2=_
  rw [afterMove]
  have turn : f.turn=(1:Fin 4)+r.frame.turn := by rw [hf]; rfl
  rw [turn]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Every original repaired deposit ordinal has its original full child,
including nonfinal tail rejoin and final turned TRAVEL launch. Assigned-input
occupancy is obtained directly from the actual source predecessor. -/
theorem raw_delay_new_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c=N) (a : history.NonseedOccurrence)
    (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : Dep run) (source : r.source=.delayNew run dep) :
    ∃ after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a<N := hc ▸ ha
  have reg : (T.1 a haN).source=.outgoing r := registered
  let params:=depositParams run dep
  let i:=sourceIndex run dep r source
  let e:=(raw.parent c).direction.opposite
  have move:=source_move run dep r source
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=R5StarOrientationProjection.positive_faces _ _ _ positive
  have srcFace : newTile params r.frame.turn i e=some label := by
    change r.localMove.2 e=some label at face
    rw [move] at face
    exact face
  have notInput : e≠(FrameAction.standard String).rotDir r.frame.turn (newInputFace params i) := by
    intro he
    apply fresh
    have neighbor:=R5StarArmParents.placed_neighbor r.frame (origin run) _ _ _ (input_neighbor params i)
    rw [← he] at neighbor
    have hp : (history.placement c).position=r.predecessorPosition := by
      rw [position,Occurrence.position,move,neighbor]
      change r.frame.place _=r.frame.place r.predecessorLocal
      rw [source_predecessor run dep r source]
    rw [hp]
    exact R5StarPredCell.predCell_mem_Blk (AuthSource.outgoing r : AuthSource code hcode hseed)
  have target : ∃ after : Occurrence, SourceGraph r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      after.predecessorPosition=r.position ∧ nbr r.position e=after.position ∧
      (history.placement c).tile=after.tile := by
    rcases internal_receiver params r.frame.turn i (history.placement c).tile stock e label srcFace recv notInput with
      ⟨more,he,child⟩ | ⟨d,l,nomore,hfinal,he,child⟩
    · obtain ⟨after,graph,href,hpar,none,frame,predecessor,afterMove⟩:=
        serial_target run dep r source (.birth (history.rank c)) more
      refine ⟨after,graph,href,hpar,none,?_,?_,?_⟩
      · change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
        rw [frame,predecessor]
      · rw [he,Occurrence.position,move,Occurrence.position,afterMove,frame]
        exact R5StarArmParents.placed_neighbor r.frame (origin run) _ _ _ (internal_neighbor params i more)
      · change _=after.localMove.2
        rw [afterMove]; exact child
    · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
        have hi:=i.isLt
        have length:=congrArg (fun P : SourcePiece => (P.moves r.frame.turn).length) source
        rw [source_length] at length
        apply Eq.trans _ length.symm
        change r.index.val+1=(newPoints params).length
        change ¬ r.index.val+1<(newPoints params).length at nomore
        change r.index.val<(newPoints params).length at hi
        omega
      rcases boundary_receiver params r.frame.turn (history.placement c).tile d l hfinal (by rwa [← he]) with
        ⟨ph,bit,first,hk,rfl,child⟩ | ⟨ph,bit,first,hk,rfl,child⟩
      · have hkey : run.key=.deposit ph bit first false := hk
        obtain ⟨after,graph,href,hpar,none,frame,pred,afterMove⟩:=
          tail_target run dep r source (.birth (history.rank c)) ph bit first hkey last
        refine ⟨after,graph,href,hpar,none,pred,?_,?_⟩
        · have lastMove:=source_last run dep r source last
          dsimp only [pointPos] at lastMove
          rw [(DelayDepositRepairContacts.continuing_last_geometry params ph bit first hk).1] at lastMove
          rw [he,Occurrence.position,lastMove,Occurrence.position,afterMove,frame]
          exact R5StarArmParents.placed_neighbor r.frame (origin run) _ _ xm (by decide)
        · change _=after.localMove.2
          rw [afterMove]; exact child
      · have hkey : run.key=.deposit ph bit first true := hk
        obtain ⟨root,bay,_,canonical,s,_,idx,pass,atBefore⟩:=
          R5StarTowerOutputs.outgoingEnvelopeB raw N T a haN r reg
        have hA : R5StarOutgoingEnvelope.At code.tiles.length root bay s idx pass
            ⟨run.word,.delay run⟩ r.frame := by
          rw [source] at atBefore; exact atBefore
        obtain ⟨after,graph,href,hpar,none,pred,edge,tile⟩:=
          final_target run dep r source (.birth (history.rank c)) hA ph bit first hkey last
        refine ⟨after,graph,href,hpar,none,pred,?_,child.trans tile.symm⟩
        rw [he,DelayDepositRepairContacts.frame_zp]
        exact edge
  obtain ⟨after,graph,href,hpar,none,pred,edge,tile⟩:=target
  have nodePos : (history.placement c).position=after.position := position.trans edge
  have incoming : after.inputFace=e.opposite :=
    input_of_neighbor after e.opposite (by rw [pred,← edge]; exact nbr_nbr_opposite _ _)
  have successor : SourceSuccessor r after := by
    refine ⟨graph,hpar,pred.symm,?_,?_⟩
    · rw [incoming,← edge]; exact nbr_nbr_opposite _ _
    · refine ⟨label,?_,?_⟩
      · rw [incoming,← tile]; exact recv
      · rw [incoming,Direction.opposite_opposite]; exact face
  exact ⟨after,successor,href,hpar,none,Prod.ext nodePos tile⟩

/-- Complete original delayNew parent source group, with no extra input,
control, geometry or future-completion assumption. -/
theorem raw_delay_new_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (source : r.source=.delayNew run dep) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,none,node⟩:=
    raw_delay_new_node T c hc a ha parent r registered run dep source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (outgoing_none_bound after c href none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]; exact AuthSourceEdge.outgoing r after successor
  · intro d hd; cases hd

end
end Tile.Section4.Round3.R5StarDelayNewRegistration
#check @Tile.Section4.Round3.R5StarDelayNewRegistration.raw_delay_new_node
#check @Tile.Section4.Round3.R5StarDelayNewRegistration.raw_delay_new_admitted
#print axioms Tile.Section4.Round3.R5StarDelayNewRegistration.input_neighbor
#print axioms Tile.Section4.Round3.R5StarDelayNewRegistration.internal_receiver
#print axioms Tile.Section4.Round3.R5StarDelayNewRegistration.boundary_receiver
#print axioms Tile.Section4.Round3.R5StarDelayNewRegistration.final_target
#print axioms Tile.Section4.Round3.R5StarDelayNewRegistration.raw_delay_new_node
#print axioms Tile.Section4.Round3.R5StarDelayNewRegistration.raw_delay_new_admitted
