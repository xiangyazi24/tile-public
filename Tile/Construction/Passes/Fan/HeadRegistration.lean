/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fan.Registration
import Tile.Construction.Passes.Fan.HeadGateFibre

/-! Whole original FAN head-parent registration. The serial head excludes its
three separate bay gates; private head-edge and gate-wire fibres recover each
full receiver from the original whole inventory contact. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.HeadSegments Tile.Construction.Passes.Fan.HeadBays
open Tile.Construction.Passes.Fan.HeadLocal
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

private theorem head_owned (p : Bool) (i : Fin (headPoints (-1)).length) :
    headTile p (-1) i ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily,Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_right
  exact Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p (.head i)

private theorem head_input (p : Bool) (i : Fin (headPoints (-1)).length) :
    Tile.Construction.Passes.Fan.Orientation.input (headTile p (-1) i) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i) := by
  obtain ⟨g,face,recv⟩ := (Tile.Construction.Passes.Fan.Orientation.head_oriented p i).1
  exact (Tile.Construction.Passes.Fan.Orientation.input_of_recv (head_owned p i) face recv).symm

/-- A source head face other than its assigned input is exactly a private
next-head edge or its actual same-bay gate wire. -/
private theorem head_output (p : Bool) (i : Fin (headPoints (-1)).length)
    (d : Direction 3) (g : Label)
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input (headTile p (-1) i))
    (face : headTile p (-1) i d = some g) :
    (∃ h : i.val+1 < (headPoints (-1)).length,
      d = headDirection i h ∧ g = .route p (.headEdge i.val)) ∨
    (∃ bay : Bay, forkBay (-1) (point (headPoints (-1)) i) = some bay ∧
      d = zp ∧ g = .gateWire p bay) := by
  rw [head_input] at notInput
  by_cases gate : ∃ bay : Bay, forkBay (-1) (point (headPoints (-1)) i) = some bay ∧ d = zp
  · obtain ⟨bay,fork,rfl⟩ := gate
    right
    refine ⟨bay,fork,rfl,?_⟩
    have equal : .gateWire p bay = g := by
      simpa only [headTile,fork,ite_true,Option.some.injEq] using face
    exact equal.symm
  have serial : serialTile (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun k => .route p (.headEdge k)) none i d = some g := by
    by_cases up : d = zp
    · subst d
      cases hb : forkBay (-1) (point (headPoints (-1)) i) with
      | some bay => exact False.elim (gate ⟨bay,hb,rfl⟩)
      | none => simpa only [headTile,hb,ite_true] using face
    · simpa only [headTile,if_neg up] using face
  left
  by_cases more : i.val+1 < (headPoints (-1)).length
  · simp only [serialTile,if_neg notInput,dif_pos more] at serial
    split at serial
    next direction => exact ⟨more,direction,(Option.some.inj serial).symm⟩
    next => simp at serial
  · simp only [serialTile,if_neg notInput,dif_neg more] at serial
    cases serial

private theorem head_receiver (p : Bool) (i : Fin (headPoints (-1)).length)
    (child : PhysicalTile 3 Label)
        (owned : child ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (d : Direction 3) (g : Label)
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input (headTile p (-1) i))
    (face : headTile p (-1) i d = some g) (receives : child d.opposite = some g) :
    (∃ h : i.val+1 < (headPoints (-1)).length,
      d = headDirection i h ∧ child = headTile p (-1) (headNext i h)) ∨
    (∃ bay : Bay, forkBay (-1) (point (headPoints (-1)) i) = some bay ∧
      d = zp ∧ child = gateTile p bay) := by
  have canonical : child ∈
      Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily.stock := by
    rw [Tile.Construction.Passes.Fan.String.own_stock_union_launchers]
    exact Finset.mem_union_left _ owned
  rcases head_output p i d g notInput face with ⟨more,direction,rfl⟩ | ⟨bay,fork,direction,rfl⟩
  · left
    refine ⟨more,direction,?_⟩
    rw [direction] at receives
    have member := Tile.Construction.Family.Family.mem_fibre.mpr ⟨canonical,receives⟩
    rw [Tile.Construction.Passes.Fan.HeadFibre.canonical_headEdge_fibre p i more] at member
    exact Finset.mem_singleton.mp member
  · right
    refine ⟨bay,fork,direction,?_⟩
    rw [direction] at receives
    change child zm = some (.gateWire p bay) at receives
    have member := Tile.Construction.Family.Family.mem_fibre.mpr ⟨canonical,receives⟩
    rw [Tile.Construction.Passes.Fan.HeadGateFibre.canonical_gateWire_fibre p bay] at member
    exact Finset.mem_singleton.mp member

private theorem fork_index (i : Fin (headPoints (-1)).length) (bay : Bay)
    (fork : forkBay (-1) (point (headPoints (-1)) i) = some bay) : i = bayForkIndex bay := by
  have equal : point (headPoints (-1)) i = point (headPoints (-1)) (bayForkIndex bay) := by
    unfold forkBay at fork
    split_ifs at fork with h0 h1 h2
    · have hb : bay = 0 := (Option.some.inj fork).symm
      subst bay
      exact h0.trans (bay_source_point 0).1.symm
    · have hb : bay = 1 := (Option.some.inj fork).symm
      subst bay
      exact h1.trans (bay_source_point 1).1.symm
    · have hb : bay = 2 := (Option.some.inj fork).symm
      subst bay
      exact h2.trans (bay_source_point 2).1.symm
  exact headPosition_injective i _ (congrArg (fun q :
      Tile.Construction.Passes.Fan.StructuralGuide.Pt => pos q.1 q.2.1 q.2.2) equal)

private theorem head_length (root : Dispatch.Root) (live : root.fanFinalState = .done) :
    (Dispatch.SourcePiece.fanHead root live).moves.length = (headPoints (-1)).length := by
  simp only [Dispatch.SourcePiece.moves,Dispatch.fanHead,List.length_map,List.length_finRange]

private def headIndex (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) :
        Fin (headPoints (-1)).length :=
  ⟨r.index.val,by
    have length := congrArg (fun s : Dispatch.SourcePiece => s.moves.length) source
    rw [head_length] at length
    exact lt_of_lt_of_eq r.index.isLt length⟩

private theorem head_move (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) :
    r.localMove = (headPosition (headIndex root live r source),
      Dispatch.fanTile root.side (headTile root.fanParity (-1)
          (headIndex root live r source))) := by
  unfold Dispatch.Occurrence.localMove
  simp only [source,Dispatch.SourcePiece.moves,Dispatch.fanHead,List.getElem_map,
      List.getElem_finRange]
  rfl

/-- The source projection is proved before packing its dependent occurrence
index, so rewriting the source never transports a live Fin binder. -/
private theorem head_previous (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (s : Dispatch.SourcePiece) (source : s = .fanHead root live)
    (k : Nat) (bound : k < s.moves.length) :
    (if h : k = 0 then s.producer else (s.moves[k-1]'(by omega)).1) =
      headPriorPosition ⟨k,by
        have length := congrArg (fun s : Dispatch.SourcePiece => s.moves.length) source
        rw [head_length] at length
        exact lt_of_lt_of_eq bound length⟩ := by
  subst s
  by_cases zero : k = 0
  · simp only [dif_pos zero,headPriorPosition,Fin.val_mk,Dispatch.SourcePiece.producer]
  · simp only [dif_neg zero,headPriorPosition,Fin.val_mk]
    simp only [Dispatch.SourcePiece.moves,Dispatch.fanHead,List.getElem_map,List.getElem_finRange]
    rfl

private theorem head_predecessor (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) :
    r.predecessorLocal = headPriorPosition (headIndex root live r source) :=
  head_previous root live r.source source r.index.val r.index.isLt

private theorem head_frame (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) : r.frame = root.fanFrame :=
  congrArg Dispatch.SourcePiece.frame source

private theorem head_direction (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) (d : Direction 3) :
    r.frame.direction d = Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame root.side) d := by
  rw [head_frame root live r source]
  change Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn d = _
  rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn root]

/-- Construct the original serial child without changing its source or choice. -/
private theorem serial_target (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live)
    (ref : EntryRef) (more : (headIndex root live r source).val+1 < (headPoints (-1)).length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (headPosition (headNext (headIndex root live r source) more),
        Dispatch.fanTile root.side (headTile root.fanParity (-1)
            (headNext (headIndex root live r source) more))) := by
  have bound : r.index.val+1 < r.source.moves.length := by
    have length := congrArg (fun s : Dispatch.SourcePiece => s.moves.length) source
    rw [head_length] at length
    exact lt_of_lt_of_eq more length.symm
  let after : Dispatch.Occurrence := ⟨ref,r.ref,r.source,⟨r.index.val+1,bound⟩,none,
    by simp only [Option.isSome_none,source,Dispatch.SourcePiece.choiceReached]⟩
  have choiceNone : r.choice = none := by
    have h := r.choice_eq
    have zero : r.source.choiceReached r.index.val = false := by
      generalize r.index.val = j
      rw [source]
      rfl
    rw [zero] at h
    cases chosen : r.choice with
    | none => rfl
    | some v => rw [chosen] at h; cases h
  refine ⟨after,Dispatch.SourceGraph.serial r after rfl rfl ?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · unfold Dispatch.ChoiceStep
    rw [choiceNone]
    exact Or.inl rfl
  · change (if h : r.index.val+1 = 0 then r.source.producer else
        (r.source.moves[r.index.val+1-1]'(by omega)).1) = _
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl
  · have hs : after.source = .fanHead root live := source
    exact head_move root live after hs

/-- Each gate is a branch of its actual indexed head fork, with the original
root, live proof, bay, frame and predecessor preserved. -/
private theorem gate_target (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live)
    (ref : EntryRef) (bay : Bay)
    (fork : forkBay (-1) (point (headPoints (-1)) (headIndex root live r source)) = some bay) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (nbr (headPosition (headIndex root live r source)) zp,
        Dispatch.fanTile root.side (gateTile root.fanParity bay)) := by
  let after : Dispatch.Occurrence := ⟨ref,r.ref,.fanGate root live bay,
      ⟨0,by simp [Dispatch.SourcePiece.moves]⟩,none,rfl⟩
  have index := fork_index (headIndex root live r source) bay fork
  have pointEq := (bay_source_point bay).1
  have gatePos : nbr (headPosition (headIndex root live r source)) zp = pos (-1) 18 (bayZ bay) := by
    rw [index]
    have h := Tile.Construction.Passes.Fan.HeadForkSteps.gatePosition_eq bay
    change nbr (headPosition (bayForkIndex bay)) zp = _ at h
    rw [h]
    congr 1
    fin_cases bay <;> rfl
  refine ⟨after,Dispatch.SourceGraph.fanBranch r after ?_,rfl,rfl,rfl,?_,?_,?_⟩
  · change Dispatch.FanBranch r after
    simp only [Dispatch.FanBranch,source]
    exact ⟨rfl,rfl,headIndex root live r source,rfl,fork⟩
  · exact (head_frame root live r source).symm
  · rw [head_move root live r source,index]
    change pos (-1) 18 (bayZ bay-1) = headPosition (bayForkIndex bay)
    rw [headPosition,pointEq]
    congr 1
    fin_cases bay <;> rfl
  · change (pos (-1) 18 (bayZ bay),Dispatch.fanTile root.side (gateTile root.fanParity bay)) = _
    rw [gatePos]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Every original head ordinal gives its full next head tile or its genuine
same-bay gate. The actual registered predecessor blocks the assigned input. -/
theorem raw_fan_head_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanHead root live) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  let i := headIndex root live r source
  let current := headTile root.fanParity (-1) i
  have move := head_move root live r source
  have tile : r.tile = Dispatch.fanTile root.side current := congrArg Prod.snd move
  have owned : current ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock :=
      head_owned root.fanParity i
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side) d = e := Equiv.apply_symm_apply _ _
  have direction : r.frame.direction d = e := (head_direction root live r source d).trans de
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have placed : (history.placement c).position = r.frame.place (nbr (headPosition i) d) := by
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [congrArg Prod.fst move,← direction]
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr _ _ _
  have notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input current := by
    intro equal
    apply fresh
    have localInput : nbr (headPosition i) d = headPriorPosition i := by
      rw [equal,head_input]
      exact head_prior_neighbor i
    rw [placed,localInput]
    rw [← head_predecessor root live r source]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch r : AuthSource code hcode hseed)
  have currentStock : Dispatch.fanTile root.side current ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    have member := history.placement_mem a
    have node := congrArg Prod.snd (T.1 a haN).node_eq
    rw [reg] at node
    change r.tile = (history.placement a).tile at node
    rw [← node,tile] at member
    exact member
  have nativePositive := positive
  rw [tile,← de] at nativePositive
  obtain ⟨child,childOwned,childTile,g,face,receives⟩ :=
      Tile.Construction.Passes.Fan.Registration.native_partner
    root.side current owned (Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_headTile
        root.fanParity (-1) i)
    currentStock (history.placement c).tile d stock nativePositive notInput
  have classified := head_receiver root.fanParity i child childOwned d g notInput face receives
  have target : ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (nbr (headPosition i) d,Dispatch.fanTile root.side child) := by
    rcases classified with ⟨more,forward,rfl⟩ | ⟨bay,fork,forward,rfl⟩
    · obtain ⟨after,graph,href,hparent,hnone,frame,predecessor,afterMove⟩ :=
        serial_target root live r source (.birth (history.rank c)) more
      refine ⟨after,graph,href,hparent,hnone,frame,predecessor,?_⟩
      rw [afterMove,forward,head_neighbor i more]
    · obtain ⟨after,graph,href,hparent,hnone,frame,predecessor,afterMove⟩ :=
        gate_target root live r source (.birth (history.rank c)) bay fork
      exact ⟨after,graph,href,hparent,hnone,frame,predecessor,by rw [forward]; exact afterMove⟩
  obtain ⟨after,graph,href,hparent,hnone,frame,predecessor,afterMove⟩ := target
  have childPosition : (history.placement c).position = after.position := by
    rw [placed]
    change _ = after.frame.place after.localMove.1
    rw [frame,afterMove]
  have childTile' : (history.placement c).tile = after.tile :=
    childTile.trans (congrArg Prod.snd afterMove).symm
  have incoming : after.inputFace = e.opposite := by
    have reverse : nbr (nbr (headPosition i) d) d.opposite = headPosition i := nbr_nbr_opposite _ _
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
    rw [frame,afterMove,predecessor,move,
      Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
    rw [head_direction root live r source,Tile.Construction.Family.OwnedFrame.turnJ_opp,de]
  have successor : Dispatch.SourceSuccessor r after := by
    refine ⟨graph,hparent,?_,?_,?_⟩
    · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
      rw [frame,predecessor]
    · rw [incoming,← childPosition,position,nbr_nbr_opposite]
    · obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces
        _ _ _ positive
      refine ⟨label,?_,?_⟩
      · rw [incoming,← childTile']; exact childFace
      · rw [incoming,Direction.opposite_opposite]; exact parentFace
  exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile'⟩

/-- Complete original FAN head-parent source group, including all three
fork branches, with no caller receiver or geometry hypotheses. -/
theorem raw_fan_head_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanHead root live) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
    raw_fan_head_node T c hc a ha parent r registered root live source
  have binding := (prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.dispatch after) node.symm
    (Tile.Construction.Select.SeamLifts.dispatch_none_bound after c href hnone) trivial ?_ ?_ ?_
  · change after.parent = .birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.dispatch r after successor
  · intro d hd
    cases hd
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc a ha r after registered successor

end
end Tile.Construction.Passes.Fan.HeadRegistration

#check @Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_node
#check @Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_admitted
#print axioms Tile.Construction.Passes.Fan.HeadRegistration.head_output
#print axioms Tile.Construction.Passes.Fan.HeadRegistration.head_receiver
#print axioms Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_node
#print axioms Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_admitted
