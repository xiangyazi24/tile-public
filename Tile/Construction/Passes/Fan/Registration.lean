/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fup.Registration
import Tile.Construction.Passes.Fan.OutReadStopCover
import Tile.Construction.Passes.Fan.MiddleForkLowerStep

/-! Original FAN reset-parent registration. Native source membership,
whole-inventory contact, and actual earlier Tower writers retain the full
source tiles and the original raw binders. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Fan.RouteComposition (occupiedAfter)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

private abbrev FMove := PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label

/-- Exact native list inside the original `Dispatch.fanReset` renderer. -/
private def resetNative (p : Bool) (length : Nat) : List FMove :=
  let x : Int := 32*((length-1 : Nat) : Int)+31
  Tile.Construction.Passes.Fan.Route.tailPiece p x ++
    [(pos x 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile p)] ++
    ((List.range length).reverse.flatMap fun i =>
      Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1 = length)) (i+1))

/-- Only actual same-root stations and reset pieces occur in reset ancestry. -/
inductive ResetAncestor (root : Dispatch.Root) : Dispatch.SourcePiece → Prop
  | station (column : Fin root.fanWord.bits.length) :
      ResetAncestor root (.fanStation root column)
  | reset (live : root.fanFinalState = .done) :
      ResetAncestor root (.fanReset root live)

private def nativeSource : Dispatch.SourcePiece → List FMove
  | .fanStation root c =>
      (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
        (root.fanWord.bits[c.val]'c.isLt)).map
        (translateMove (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
          root.fanWord.bits.length c.val))
  | .fanReset root _ => resetNative root.fanParity root.fanWord.bits.length
  | _ => []

private theorem native_moves {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : ResetAncestor root s) :
    s.moves = (nativeSource s).map (fun m => (m.1,Dispatch.fanTile root.side m.2)) := by
  cases source <;> simp only [nativeSource,Dispatch.SourcePiece.moves,
    Dispatch.fanReset,resetNative,List.map_map,Function.comp_def] <;> rfl

private theorem own_of_route (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (member : t ∈ Tile.Construction.Passes.Fan.StructuralRouteRoles.routeRoleFamily.stock) :
    t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily,Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _ member

private theorem segment_no_launch (p : Bool) (first : Bool) (j : Nat) (m : FMove)
    (member : m ∈ Tile.Construction.Passes.Fan.Route.segmentPiece p first j) :
    Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece,List.mem_append] at member
  rcases member with (lower | west) | fork
  · exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_lowerPiece p first _ m lower
  · exact Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces.noLaunch_westRoutePiece p _ m
      west
  · obtain rfl := List.mem_singleton.mp fork
    exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_middleForkTile p

private theorem reset_native_owned (p : Bool) (length : Nat) (m : FMove)
    (member : m ∈ resetNative p length) : m.2 ∈
        Tile.Construction.Passes.Fan.String.ownFamily.stock := by
  simp only [resetNative,List.mem_append] at member
  rcases member with (tail | fork) | segments
  · exact own_of_route _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.tailPiece_mem p _ m
      tail)
  · obtain rfl := List.mem_singleton.mp fork
    exact own_of_route _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p .tailFork)
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp segments
    exact own_of_route _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.segmentPiece_mem p _
        _ m member)

private theorem reset_native_no_launch (p : Bool) (length : Nat) (m : FMove)
    (member : m ∈ resetNative p length) :
        Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  simp only [resetNative,List.mem_append] at member
  rcases member with (tail | fork) | segments
  · exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_tailPiece p _ m tail
  · obtain rfl := List.mem_singleton.mp fork
    exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_tailForkTile p
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp segments
    exact segment_no_launch p _ _ m member

/-- These are source projections, not a classification assumption on a raw birth. -/
private theorem native_owned_no_launch {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : ResetAncestor root s) (m : FMove) (member : m ∈ nativeSource s) :
    m.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock ∧
        Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  cases source with
  | station column =>
      obtain ⟨n,stationMember,rfl⟩ := List.mem_map.mp member
      refine ⟨?_,?_⟩
      · rw [Tile.Construction.Passes.Fan.String.ownFamily,
          Tile.Construction.Family.Family.stock_union]
        apply Finset.mem_union_left
        exact (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff n.2).mpr
          ⟨root.fanParity,root.fanStateAt column.val,
            root.fanWord.bits[column.val],n.1,stationMember⟩
      · intro d p face
        rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry
          root.fanParity (root.fanStateAt column.val) root.fanWord.bits[column.val]
          n stationMember d (.bfLaunch p) face with privateFace | ⟨_,_,_,impossible⟩
        · exact privateFace trivial
        · cases impossible
  | reset live =>
      exact ⟨reset_native_owned _ _ m member,reset_native_no_launch _ _ m member⟩

private theorem source_native {root : Dispatch.Root} (r : Dispatch.Occurrence)
    (source : ResetAncestor root r.source) :
    ∃ m ∈ nativeSource r.source,
      r.localMove = (m.1,Dispatch.fanTile root.side m.2) ∧
      m.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock ∧
          Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  have member := List.getElem_mem r.index.isLt
  change r.localMove ∈ r.source.moves at member
  rw [native_moves source] at member
  obtain ⟨m,member,move⟩ := List.mem_map.mp member
  obtain ⟨owned,noLaunch⟩ := native_owned_no_launch source m member
  exact ⟨m,member,move.symm,owned,noLaunch⟩

private theorem native_direction {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : ResetAncestor root s) (d : Direction 3) :
    s.frame.direction d = Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame root.side) d := by
  cases source <;> change Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn d = _ <;>
    rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn root]

private theorem render_injective (side : Fin 4) : Function.Injective (Dispatch.fanTile side) := by
  intro a b equal
  exact GlueLift.liftTile_injective (Tile.Construction.Passes.Fan.String.labelName side)
    (Tile.Construction.Passes.Fan.SpellInj.labelName_injective side)
        (Tile.Construction.Frames.Frozen.tile_injective _ equal)


private theorem render_face (side : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Fan.Core.Label)
    (d : Direction 3) :
    Dispatch.fanTile side t (Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame side) d) =
      (t d).map (fun g => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame side)
          (Tile.Construction.Passes.Fan.String.labelName side g)) :=
  Tile.Construction.Orientation.Fan.fanTile_face side t d

/-- A non-launch source face cannot carry a BF-token label. -/
private theorem source_face_non_bf {t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label}
    (owned : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
        (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch t)
    {d : Direction 3} {g : Tile.Construction.Passes.Fan.Core.Label} (face : t d = some g) :
    Tile.Construction.Orientation.Fan.isBF g = false := by
  cases h : Tile.Construction.Orientation.Fan.isBF g
  · rfl
  · rcases Tile.Construction.Orientation.Fan.own_shared t owned d g face
      (Tile.Construction.Orientation.Fan.shared_of_isBF h) with ⟨_,q,equal⟩ | ⟨q,equal⟩
    · subst g
      simp [Tile.Construction.Orientation.Fan.isBF] at h
    · subst g
      exact False.elim (noLaunch d q face)

/-- Whole-inventory contact retains the entire native child tile. The
source-derived absence of a BF launch excludes the external gate branch. -/
theorem native_partner (side : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (owned : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
        (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch t)
    (currentStock : Dispatch.fanTile side t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Dispatch.fanTile side t) u (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame side) d))
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input t) :
    ∃ child ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, u = Dispatch.fanTile side child ∧
      ∃ g, t d = some g ∧ child d.opposite = some g := by
  have contact := Tile.Construction.Orientation.Fan.fan_case side t owned currentStock u
    (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
        d) stock positive
  rcases contact with input | ⟨child,tile,_⟩ | ⟨other,q,face⟩
  · exact False.elim (notInput ((Tile.Construction.Family.OwnedFrame.turnJ _).injective input))
  · cases child with
    | fan other child childOwned childStock =>
      change Dispatch.fanTile other child = u at tile
      obtain ⟨label,parentFace,childFace⟩ :=
        Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
      rw [render_face] at parentFace
      obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
      let d' := (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame other)).symm
        (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
            side) d).opposite
      have direction : Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame other) d' =
          (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
              side) d).opposite :=
        Equiv.apply_symm_apply _ _
      rw [← tile,← direction,render_face] at childFace
      obtain ⟨g',hg',hlabel'⟩ := Option.map_eq_some_iff.mp childFace
      obtain ⟨sameSide,sameLabel⟩ := Tile.Construction.Orientation.Fan.framed_inj
        (hlabel.trans hlabel'.symm)
      subst other
      subst g'
      have dd : d' = d.opposite := by
        apply
            (Tile.Construction.Family.OwnedFrame.turnJ
            (Tile.Construction.Passes.Fan.String.outerFrame side)).injective
        rw [direction,Tile.Construction.Family.OwnedFrame.turnJ_opp]
      rw [dd] at hg'
      exact ⟨child,childOwned,tile.symm,g,hg,hg'⟩
  · obtain ⟨label,parentFace,childFace⟩ :=
      Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
    rw [render_face] at parentFace
    obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
    have names := Option.some.inj (childFace.symm.trans face)
    obtain ⟨_,equal⟩ := Tile.Construction.Orientation.Fan.framed_inj (hlabel.trans names)
    subst g
    exact False.elim (noLaunch d q hg)

/-- The original structural singleton is applied to the actual full
native receiver, never to a tile inferred merely from its input label. -/
theorem checked_contact (side : Fin 4) (current next : FMove)
    (owned : current.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch current.2)
    (currentStock : Dispatch.fanTile side current.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (past : Finset (Position 3)) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      past ⟨current,out,next⟩)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Dispatch.fanTile side current.2) u (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame side) d))
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input current.2) :
    (d = out ∧ u = Dispatch.fanTile side next.2) ∨ nbr current.1 d ∈ past := by
  obtain ⟨child,childOwned,tile,g,parentFace,childFace⟩ :=
    native_partner side current.2 owned noLaunch currentStock u d stock positive notInput
  have childStock : child ∈ Tile.Construction.Passes.Fan.Links.refS.tileSet := by
    rw [Tile.Construction.Passes.Fan.Links.refS_stock,
        Tile.Construction.Passes.Fan.String.own_stock_union_launchers]
    exact Finset.mem_union_left _ childOwned
  have receives : child ∈ indexedIncoming Tile.Construction.Passes.Fan.Links.refS
      (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet) current.2 d := by
    rw [indexedIncoming_eq_incomingTiles _ _ (canonicalIndex_checkB _),mem_incomingTiles]
    refine ⟨childStock,?_⟩
    rw [parentFace,childFace]
    exact (GluePhysics.bond_pos_iff Tile.Construction.Passes.Fan.Links.refS.glue _ _).mpr
      ⟨g,rfl,rfl,Tile.Construction.Passes.Fan.Links.refS_pos g⟩
  by_cases forward : d = out
  · rw [forward,step.2.2.1] at receives
    obtain equal := Finset.mem_singleton.mp receives
    exact Or.inl ⟨forward,tile.trans (congrArg (Dispatch.fanTile side) equal)⟩
  · rcases step.2.2.2 d forward with blocked | empty
    · exact Or.inr blocked
    · rw [empty] at receives
      simpa using receives


private theorem ancestor_join {root : Dispatch.Root} {before after : Dispatch.SourcePiece}
    (source : ResetAncestor root after) (join : Dispatch.PieceJoin before after) :
    ResetAncestor root before ∨ ∃ pass : Fin 9, before = .fupHead root pass ∧ pass.val = 8 := by
  cases source with
  | station column =>
    cases join with
    | fupFan _ pass terminal _ zero => exact Or.inr ⟨pass,rfl,terminal⟩
    | fanNext _ previous _ step => exact Or.inl (.station previous)
  | reset live =>
    cases join with
    | fanReset _ column last _ => exact Or.inl (.station column)

private theorem ancestor_parent {root : Dispatch.Root} {before after : Dispatch.Occurrence}
    (source : ResetAncestor root after.source) (edge : Dispatch.SourceSuccessor before after) :
    ResetAncestor root before.source ∨
      ∃ pass : Fin 9, before.source = .fupHead root pass ∧ pass.val = 8 := by
  rcases edge.graph with ⟨same,index,choice⟩ | ⟨index,refine,choice⟩ |
    ⟨join,last,first,choice⟩ | ⟨branch⟩
  · exact Or.inl (same ▸ source)
  · unfold Dispatch.PendingRefinement at refine
    split at refine
    next old ph col tr new ph' col' tr' oldSource childSource =>
      rw [childSource] at source
      cases source
    · exact refine.elim
  · exact ancestor_join source join
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay oldSource childSource =>
      rw [childSource] at source
      cases source
    · exact branch.elim

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Assigned-input occupancy is recovered only at actual earlier Tower nodes. -/
def InputBlocked (root : Dispatch.Root) (r : Dispatch.Occurrence) : Prop :=
  ∃ t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, r.tile = Dispatch.fanTile root.side t ∧
    nbr r.position (Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame root.side)
      (Tile.Construction.Passes.Fan.Orientation.input t)) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk

private theorem input_step {root : Dispatch.Root} (before after : Dispatch.Occurrence)
    (old : InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root before)
    (source : ResetAncestor root after.source) (edge : Dispatch.SourceSuccessor before after)
    (fresh : after.position ∉ (AuthSource.dispatch before : AuthSource code hcode hseed).Blk) :
    InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root after := by
  obtain ⟨t,owned,tile,blocked⟩ := old
  obtain ⟨m,member,move,childOwned,noLaunch⟩ := source_native after source
  have childTile : after.tile = Dispatch.fanTile root.side m.2 := congrArg Prod.snd move
  let e := after.inputFace.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side) d = e :=
    Equiv.apply_symm_apply _ _
  have adjacent : nbr before.position e = after.position := by
    rw [← edge.adjacent]
    exact nbr_nbr_opposite _ _
  have notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input t := by
    intro equal
    apply fresh
    rw [← adjacent,← de,equal]
    exact blocked
  obtain ⟨label,childFace,parentFace⟩ := edge.port
  change before.tile e = some label at parentFace
  rw [tile,← de,render_face] at parentFace
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
  have childFace' : Dispatch.fanTile root.side m.2
      (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
          root.side) d.opposite) =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame
          root.side) (Tile.Construction.Passes.Fan.String.labelName root.side g)) := by
    rw [Tile.Construction.Family.OwnedFrame.turnJ_opp,de]
    simpa only [e,Direction.opposite_opposite,childTile,hlabel] using childFace
  rw [render_face] at childFace'
  obtain ⟨g',hg',equal⟩ := Option.map_eq_some_iff.mp childFace'
  have same : g' = g := (Tile.Construction.Orientation.Fan.framed_inj equal).2
  subst g'
  have input := Tile.Construction.Passes.Fan.Orientation.own_closure owned childOwned d g hg hg'
      notInput
  refine ⟨m.2,childOwned,childTile,?_⟩
  have direction : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)
      (Tile.Construction.Passes.Fan.Orientation.input m.2) = after.inputFace := by
    rw [← input,Tile.Construction.Family.OwnedFrame.turnJ_opp,de]
    exact Direction.opposite_opposite _
  rw [direction,edge.adjacent,edge.position]
  exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
      (AuthSource.dispatch after : AuthSource code hcode hseed)

/-- At the actual FUP base, its recovered original row and the FAN
header interface determine the assigned FAN input. -/
private theorem input_fup_step {root : Dispatch.Root} (before after : Dispatch.Occurrence)
    (old : Tile.Construction.Passes.Fup.Registration.InputBlocked (code := code) (hcode := hcode)
      (hseed := hseed) root before)
    (source : ResetAncestor root after.source) (edge : Dispatch.SourceSuccessor before after) :
    InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root after := by
  obtain ⟨k,hk,p,parentTile,assigned,blocked⟩ := old
  obtain ⟨m,member,move,owned,noLaunch⟩ := source_native after source
  have tile : after.tile = Dispatch.fanTile root.side m.2 := congrArg Prod.snd move
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)).symm after.inputFace
  have direction : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side) d = after.inputFace :=
    Equiv.apply_symm_apply _ _
  obtain ⟨label,childFace,parentFace⟩ := edge.port
  rw [tile,← direction,render_face] at childFace
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp childFace
  have nonBF := source_face_non_bf owned noLaunch hg
  have fupFace : Tile.Construction.Passes.Fup.Contact.fupTile root.side k after.inputFace.opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame
          root.side) (Tile.Construction.Passes.Fan.String.labelName root.side g)) := by
    change before.tile after.inputFace.opposite = some label at parentFace
    rw [parentTile,← hlabel] at parentFace
    exact parentFace
  obtain ⟨_,q,header⟩ := Tile.Construction.Orientation.Fan.fup_fan_label nonBF fupFace
  subst g
  have input := Tile.Construction.Orientation.Fan.header_input owned hg
  refine ⟨m.2,owned,tile,?_⟩
  rw [← input,direction,edge.adjacent,edge.position]
  exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
      (AuthSource.dispatch after : AuthSource code hcode hseed)

/-- This descent uses only registrations whose genuine raw ranks are
strictly earlier than the child under construction. -/
theorem registered_input (T : Tower raw N) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < N),
      history.rank a = k → ∀ (r : Dispatch.Occurrence)
        (registered : (T.1 a ha).source = .dispatch r) (root : Dispatch.Root),
        ResetAncestor root r.source →
        InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha rank r registered root source
    obtain ⟨-,⟨-,initial,birth⟩,-,-⟩ := T.2 a ha
    cases href : (raw.parent a).atom.ref with
    | seed x =>
      have impossible := initial x href
      rw [registered] at impossible
      exact impossible.elim
    | birth m =>
      obtain ⟨b,hb,hm,edge⟩ := birth m href
      have hbN : history.rank b < N := lt_trans hb ha
      change AuthSourceEdge (.birth (history.rank a)) (T.1 b hbN).source
        (T.1 a ha).source at edge
      rw [registered] at edge
      generalize old : (T.1 b hbN).source = previous at edge
      cases edge with
      | selectDispatch before choice after root' phase column trace oldPiece body last
          word sender job version anchor side parity frame zero columnZero first pending =>
        rw [oldPiece] at source
        cases source
      | dispatch before after successor =>
        have fresh : r.position ∉
            (AuthSource.dispatch before : AuthSource code hcode hseed).Blk := by
          have h := Tile.Construction.Passes.Fup.Registration.registered_fresh T b a hbN hb
          rw [old] at h
          have node := congrArg Prod.fst (T.1 a ha).node_eq
          rw [registered] at node
          change r.position = (history.placement a).position at node
          rwa [node]
        rcases ancestor_parent source successor with beforeSource | ⟨pass,beforeSource,terminal⟩
        · exact input_step before r
            (ih (history.rank b) (rank ▸ hb) b hbN rfl before old root beforeSource)
            source successor fresh
        · have invariant := Tile.Construction.Passes.Fup.Registration.registered_input T _ b hbN rfl
            before old
            root (beforeSource ▸ Tile.Construction.Passes.Fup.Registration.FupSource.head pass)
          exact input_fup_step before r invariant source successor


/-- Each checked local step keeps its own exact reference occupied set.
Only the provenance inclusion grows when source pieces are concatenated. -/
private def NativeSteps : Finset (Position 3) → List FMove → Prop
  | _, [] => True
  | _, [_] => True
  | base, current :: next :: rest =>
      (∃ past out, LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet) past ⟨current,out,next⟩ ∧
            past ⊆ base) ∧
      NativeSteps (insert current.1 base) (next :: rest)

private theorem steps_of_route (base : Finset (Position 3)) (route : List FMove)
    (checked : RouteOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      base route) : NativeSteps base route := by
  induction route generalizing base with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨out,step⟩,tail⟩ := checked
      exact ⟨⟨base,out,step,Finset.Subset.refl base⟩,ih _ tail⟩

private theorem steps_mono {base larger : Finset (Position 3)} {route : List FMove}
    (checked : NativeSteps base route) (inclusion : base ⊆ larger) : NativeSteps larger route := by
  induction route generalizing base larger with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨past,out,step,origin⟩,tail⟩ := checked
      refine ⟨⟨past,out,step,origin.trans inclusion⟩,ih tail ?_⟩
      exact Finset.insert_subset_insert _ inclusion

private theorem occupied_after (base : Finset (Position 3)) (route : List FMove) :
    occupiedAfter base route = base ∪ (route.map Prod.fst).toFinset := by
  induction route generalizing base with
  | nil => simp [occupiedAfter]
  | cons current rest ih =>
    change occupiedAfter (insert current.1 base) rest = _
    rw [ih]
    ext q
    simp only [List.map_cons,List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
    tauto

private theorem steps_splice (base : Finset (Position 3)) (first : List FMove)
    (join : FMove) (rest : List FMove)
    (left : NativeSteps base (first ++ [join]))
    (right : NativeSteps (occupiedAfter base first) (join :: rest)) :
    NativeSteps base (first ++ join :: rest) := by
  induction first generalizing base with
  | nil => exact right
  | cons current first ih =>
    cases first with
    | nil => exact ⟨left.1,right⟩
    | cons next first =>
      exact ⟨left.1,ih (insert current.1 base) left.2 right⟩

private theorem steps_translate {base : Finset (Position 3)} {route : List FMove}
    (checked : NativeSteps base route) (v : Position 3) :
    NativeSteps (base.image (Position.translate v)) (route.map (translateMove v)) := by
  induction route generalizing base with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨past,out,step,origin⟩,tail⟩ := checked
      refine ⟨⟨past.image (Position.translate v),out,step.translate v,?_⟩,?_⟩
      · exact Finset.image_mono _ origin
      · simpa only [List.map_cons,Finset.image_insert,translateMove] using ih tail

/-- A symbolic source ordinal extracts its original reference step and
only original blockers or cells through the current ordinal. -/
private theorem steps_get (base : Finset (Position 3)) :
    ∀ (route : List FMove) (i : Nat) (checked : NativeSteps base route)
      (bound : i+1 < route.length),
      ∃ past out, LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet) past
        ⟨route[i]'(by omega),out,route[i+1]'bound⟩ ∧
        ∀ q ∈ past, q ∈ base ∨ q ∈ (route.take i).map Prod.fst := by
  intro route
  induction route generalizing base with
  | nil => intro i checked bound; simp at bound
  | cons current rest ih =>
    intro i checked bound
    cases rest with
    | nil => simp only [List.length_cons,List.length_nil] at bound; omega
    | cons next rest =>
      cases i with
      | zero =>
        obtain ⟨past,out,step,origin⟩ := checked.1
        exact ⟨past,out,step,fun q member => Or.inl (origin member)⟩
      | succ i =>
        obtain ⟨past,out,step,origin⟩ := ih (base := insert current.1 base)
          i checked.2 (by simp only [List.length_cons] at bound ⊢; omega)
        refine ⟨past,out,step,?_⟩
        intro q member
        rcases origin q member with initial | prior
        · rcases Finset.mem_insert.mp initial with equal | initial
          · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
          · exact Or.inl initial
        · exact Or.inr (List.mem_cons_of_mem _ prior)

/-- Exact reference blockers required at the FAN reset entry and all
segment boundaries. Station membership remains symbolic in the column. -/
private def resetBase (length : Nat) : Finset (Position 3) :=
  insert (pos (-1) 8 4)
    (((List.range length).flatMap fun (c : Nat) =>
      [pos (32*(c : Int)+31) 8 6,pos (32*(c : Int)+31) 1 0]).toFinset)

private theorem guide_in_base {length c : Nat} (bound : c < length) :
    pos (32*(c : Int)+31) 8 6 ∈ resetBase length := by
  apply Finset.mem_insert_of_mem
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr bound,by simp⟩

private theorem fork_in_base {length c : Nat} (bound : c < length) :
    pos (32*(c : Int)+31) 1 0 ∈ resetBase length := by
  apply Finset.mem_insert_of_mem
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr bound,by simp⟩


private theorem steps_prepend (base : Finset (Position 3)) (current next : FMove)
    (rest : List FMove) (head : rest.head? = some next)
    (past : Finset (Position 3)) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      past ⟨current,out,next⟩) (origin : past ⊆ base)
    (tail : NativeSteps (insert current.1 base) rest) :
    NativeSteps base (current :: rest) := by
  obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp head
  exact ⟨⟨past,out,step,origin⟩,tail⟩

attribute [local irreducible] NativeSteps RouteOK
  Tile.Construction.Passes.Fan.Route.lowerPoints Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute
  Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat

private theorem lower_first_two :
    ∃ rest, Tile.Construction.Passes.Fan.Route.lowerPoints true 31 =
      ((31,8,4) : Tile.Construction.Passes.Fan.StructuralGuide.Pt) :: (31,9,4) :: rest := by
  obtain ⟨rest,spelling⟩ := List.head?_eq_some_iff.mp
      Tile.Construction.Passes.Fan.LowerPolyline.lower_flatMap_head
  rw [Tile.Construction.Passes.Fan.LowerPolyline.lowerPoints_eq_segments,spelling]
  exact ⟨rest,rfl⟩

private theorem serial_first_face (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (i : Fin xs.length) (zero : i.val = 0) (rest : List
        Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (spelling : xs = (31,8,4) :: (31,9,4) :: rest)
    (incoming : Tile.Construction.Passes.Fan.Core.Label)
        (edge : Nat → Tile.Construction.Passes.Fan.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label)) (d : Direction 3) :
    Tile.Construction.Passes.Fan.Route.serialTile xs (31,8,5) incoming edge finalPort i d =
      if d = zp then some incoming else if d = yp then some (edge 0) else none := by
  subst xs
  have index : i = ⟨0,by simp⟩ := Fin.ext zero
  subst i
  simp [Tile.Construction.Passes.Fan.Route.serialTile,Tile.Construction.Passes.Fan.Route.point,
      Tile.Construction.Passes.Fan.Route.prior,
    Tile.Construction.Passes.Fan.StructuralGuide.toward,zp,yp] <;> rfl

private theorem first_lower_step (p : Bool) :
    LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      {pos 31 8 5}
      ⟨Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0,yp,
        Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p⟩ := by
  have step := Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerFirst_localStep
    Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
        Tile.Construction.Passes.Fan.Links.refS_pos p
  rw [Tile.Construction.Passes.Fan.Links.lowerMoveNat_zero]
  refine ⟨step.1,?_,step.2.2.1,?_⟩
  · change pos 31 9 4 ∉ ({pos 31 8 5} : Finset (Position 3))
    decide
  · intro d different
    by_cases input : d = zp
    · subst d
      left
      change nbr (pos 31 8 4) zp ∈ ({pos 31 8 5} : Finset (Position 3))
      decide
    · right
      rw [indexedIncoming_eq_incomingTiles _ _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      obtain ⟨rest,spelling⟩ := lower_first_two
      rw [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile]
      change Tile.Construction.Passes.Fan.Route.serialTile
          (Tile.Construction.Passes.Fan.Route.lowerPoints true 31)
        (31,8,5) (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
        (some (xm,.west p .entrance)) Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex
            d = none
      rw [serial_first_face _ _ rfl rest spelling _ _ _ d,if_neg input,if_neg different]

private theorem lower_occupied_one (p : Bool)
    (more : 1 < (Tile.Construction.Passes.Fan.Route.lowerPoints true 31).length) :
    Tile.Construction.Passes.Fan.LowerPolyline.lowerOccupied ⟨1,more⟩ =
      insert (Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0).1 {pos 31 8 5} := by
  obtain ⟨xs,spelling⟩ := lower_first_two
  have current : Tile.Construction.Passes.Fan.LowerPolyline.lowerPositionNat 0 = pos 31 8 4 := by
    rw [Tile.Construction.Passes.Fan.LowerPolyline.lowerPositionNat,dif_pos (by omega)]
    unfold Tile.Construction.Passes.Fan.LowerPolyline.lowerPosition
        Tile.Construction.Passes.Fan.Route.point
    simp only [spelling,List.getElem_cons_zero]
  rw [Tile.Construction.Passes.Fan.Links.lowerMoveNat_zero]
  simp only [Tile.Construction.Passes.Fan.LowerPolyline.lowerOccupied,Finset.range_one,
    Finset.image_singleton,current]
  ext q
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem segment_steps_one (p : Bool) (first : Bool) :
    NativeSteps {pos 31 8 5} (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1) := by
  cases first
  · rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route]
    have h := steps_of_route _ _
      (Tile.Construction.Passes.Fan.MiddleWestFullRoute.middleWestRoute_ok
          Tile.Construction.Passes.Fan.Links.refS
        Tile.Construction.Passes.Fan.Links.refS_stock Tile.Construction.Passes.Fan.Links.refS_pos p)
    simpa only [Tile.Construction.Passes.Fan.MiddlePolyline.middleOccupied,Finset.range_zero,
      Finset.image_empty,Finset.insert_empty] using h
  · rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.first_segment_one_eq_tail]
    have route := Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute_ok
        Tile.Construction.Passes.Fan.Links.refS
      Tile.Construction.Passes.Fan.Links.refS_stock Tile.Construction.Passes.Fan.Links.refS_pos p
    obtain ⟨rest,first⟩ := Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_first p
    have spelling : Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p =
        Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p ::
          (rest ++ [Tile.Construction.Passes.Fan.WestForkJoint.middleMove p]) := by
      have h := (Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_exit p).symm
      rw [first,List.cons_append] at h
      exact h
    have head : (Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p).head? =
        some (Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p) :=
      (congrArg List.head? spelling).trans rfl
    apply steps_prepend _ _ _ _ head _ yp (first_lower_step p) (Finset.Subset.refl _)
    apply steps_mono (steps_of_route _ _ route)
    exact Finset.subset_of_eq (lower_occupied_one p _)

private theorem segment_steps (p : Bool) (first : Bool) (j : Nat) :
    NativeSteps {pos (Tile.Construction.Passes.Fan.Route.routeColumn j) 8 5}
      (Tile.Construction.Passes.Fan.Route.segmentPiece p first j) := by
  have h := steps_translate (segment_steps_one p first)
    (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 0 0)
  rw [← Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift] at h
  have equal : Position.translate (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 0 0)
      (pos 31 8 5) = pos (Tile.Construction.Passes.Fan.Route.routeColumn j) 8 5 := by
    funext axis
    fin_cases axis <;> simp [Position.translate,pos]
  simpa only [Finset.image_singleton,equal] using h

private def segmentPre (p : Bool) (first : Bool) (j : Nat) : List FMove :=
  Tile.Construction.Passes.Fan.Route.lowerPiece p first (Tile.Construction.Passes.Fan.Route.routeColumn j) ++
    Tile.Construction.Passes.Fan.Route.westRoutePiece p
        (Tile.Construction.Passes.Fan.Route.routeColumn j)

private def segmentFork (p : Bool) (j : Nat) : FMove :=
  (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-32) 8 5,
      Tile.Construction.Passes.Fan.Route.middleForkTile p)

private theorem segment_spelling (p : Bool) (first : Bool) (j : Nat) :
    Tile.Construction.Passes.Fan.Route.segmentPiece p first j = segmentPre p first
                                                                j ++ [segmentFork p j] := rfl

private theorem segment_west_prior (p : Bool) (first : Bool) (j : Nat) :
    pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 8 5 ∈
      (segmentPre p first j).map Prod.fst := by
  rw [segmentPre,List.map_append,List.mem_append]
  right
  apply List.mem_map.mpr
  refine ⟨(pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 8 5,
    Tile.Construction.Passes.Fan.Core.westTile p ⟨29,by decide⟩),?_,rfl⟩
  apply List.mem_map.mpr
  refine ⟨⟨29,by decide⟩,List.mem_finRange _,?_⟩
  apply Prod.ext
  · funext axis
    fin_cases axis <;> simp [pos] <;> omega
  · rfl

private def nextLower (p : Bool) (j : Nat) : FMove :=
  translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-63) 0 0)
    (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p)

private theorem segment_head (p : Bool) (j : Nat) :
    (Tile.Construction.Passes.Fan.Route.segmentPiece p false j).head? =
      some (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 0 0)
        (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p)) := by
  rw [Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift,List.head?_map,
    Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route,
    Tile.Construction.Passes.Fan.MiddleSegmentFirst.base_middle_first]
  rfl

private theorem boundary_lower {length j : Nat} (positive : 1 < j) (bound : j ≤ length)
    (p : Bool) (first : Bool) (base : Finset (Position 3))
    (initial : resetBase length ⊆ base) :
    NativeSteps (occupiedAfter base (segmentPre p first j))
      [segmentFork p j,nextLower p j] := by
  let shift := pos (Tile.Construction.Passes.Fan.Route.routeColumn j-63) 0 0
  have step := (Tile.Construction.Passes.Fan.MiddleForkLowerStep.middleFork_lower_localStep
    Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
        Tile.Construction.Passes.Fan.Links.refS_pos p).translate shift
  have current : translateMove shift (pos 31 8 5,Tile.Construction.Passes.Fan.Route.middleForkTile
      p) =
      segmentFork p j := by
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [shift,translateMove,segmentFork,Position.translate,pos] <;> omega
    · rfl
  rw [current] at step
  simp only [NativeSteps]
  refine ⟨⟨_,zm,step,?_⟩,trivial⟩
  intro q member
  rw [occupied_after]
  obtain ⟨old,oldMember,rfl⟩ := Finset.mem_image.mp member
  simp only [Tile.Construction.Passes.Fan.MiddleForkLowerStep.middleForkBlockers,
    Finset.mem_insert,Finset.mem_singleton] at oldMember
  rcases oldMember with rfl | rfl
  · apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    have equal : Position.translate shift (pos 32 8 5) =
        pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 8 5 := by
      funext axis
      fin_cases axis <;> simp [shift,Position.translate,pos] <;> omega
    rw [equal]
    exact segment_west_prior p first j
  · apply Finset.mem_union_left
    apply initial
    have equal : Position.translate shift (pos 31 8 6) = pos (32*((j-2 : Nat) : Int)+31) 8 6 := by
      have cast : ((j-2 : Nat) : Int) = (j : Int)-2 := by omega
      funext axis
      fin_cases axis <;> simp [shift,Position.translate,pos,
                          Tile.Construction.Passes.Fan.Route.routeColumn,cast] <;> ring
    rw [equal]
    exact guide_in_base (by omega)

private theorem boundary_head (p : Bool) (first : Bool) (base : Finset (Position 3))
    (stop : pos (-1) 8 4 ∈ base) :
    NativeSteps (occupiedAfter base (segmentPre p first 1))
      [segmentFork p 1,Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0] := by
  have step := Tile.Construction.Passes.Fan.MiddleForkStep.middle_localStep
    Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
        Tile.Construction.Passes.Fan.Links.refS_pos p
  simp only [NativeSteps]
  refine ⟨⟨_,zp,step,?_⟩,trivial⟩
  intro q member
  rw [occupied_after]
  simp only [Tile.Construction.Passes.Fan.MiddleForkStep.middleOccupied,Finset.mem_insert,
    Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · apply Finset.mem_union_right
    exact List.mem_toFinset.mpr (segment_west_prior p first 1)
  · exact Finset.mem_union_left _ stop

private theorem segment_with_lower {length j : Nat} (positive : 1 < j) (bound : j ≤ length)
    (p : Bool) (first : Bool) (base : Finset (Position 3))
    (initial : resetBase length ⊆ base)
    (entry : pos (Tile.Construction.Passes.Fan.Route.routeColumn j) 8 5 ∈ base) :
    NativeSteps base (Tile.Construction.Passes.Fan.Route.segmentPiece p first
        j ++ [nextLower p j]) := by
  rw [segment_spelling,List.append_assoc]
  apply steps_splice
  · rw [← segment_spelling]
    exact steps_mono (segment_steps p first j) (Finset.singleton_subset_iff.mpr entry)
  · exact boundary_lower positive bound p first base initial

private theorem segment_with_head (p : Bool) (first : Bool) (base : Finset (Position 3))
    (stop : pos (-1) 8 4 ∈ base) (entry : pos 31 8 5 ∈ base) :
    NativeSteps base (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1 ++
      [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0]) := by
  rw [segment_spelling,List.append_assoc]
  apply steps_splice
  · rw [← segment_spelling]
    exact steps_mono (segment_steps p first 1) (Finset.singleton_subset_iff.mpr entry)
  · exact boundary_head p first base stop


private def resetSegments (p : Bool) (length count : Nat) : List FMove :=
  (List.range count).reverse.flatMap fun i =>
    Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1 = length)) (i+1)

private theorem segments_succ (p : Bool) (length count : Nat) :
    resetSegments p length (count+1) =
      Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (count+1 = length)) (count+1) ++
        resetSegments p length count := by
  rw [resetSegments,Tile.Construction.Passes.Fan.Links.range_succ_reverse,List.flatMap_cons]
  rfl

private theorem segment_nonempty (p : Bool) (first : Bool) (j : Nat) :
    Tile.Construction.Passes.Fan.Route.segmentPiece p first j ≠ [] := by
  rw [segment_spelling]
  intro empty
  have length := congrArg List.length empty
  simp only [List.length_append,List.length_singleton,List.length_nil] at length
  omega

private theorem segments_head (p : Bool) (length count : Nat) (positive : 0 < count)
    (strict : count < length) :
    (resetSegments p length count).head? =
      some (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn count-31) 0 0)
        (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : count ≠ 0)
  rw [segments_succ,List.head?_append_of_ne_nil _ (segment_nonempty _ _ _)]
  have decideFalse : decide (k+1 = length) = false := by simp; omega
  rw [decideFalse,segment_head]

private theorem segments_steps (p : Bool) (length : Nat) :
    ∀ count, 0 < count → count ≤ length →
      ∀ base : Finset (Position 3), resetBase length ⊆ base →
      pos (Tile.Construction.Passes.Fan.Route.routeColumn count) 8 5 ∈ base →
      NativeSteps base (resetSegments p length count ++
        [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0]) := by
  intro count
  induction count with
  | zero => intro positive; omega
  | succ count ih =>
    intro positive bound base initial entry
    rw [segments_succ]
    cases count with
    | zero =>
      simpa only [resetSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,
        List.append_nil] using segment_with_head p (decide (1 = length)) base
          (initial (Finset.mem_insert_self _ _)) entry
    | succ count =>
      let segment := Tile.Construction.Passes.Fan.Route.segmentPiece p
        (decide (count+2 = length)) (count+2)
      let remaining := resetSegments p length (count+1)
      have head := segments_head p length (count+1) (by omega) (by omega)
      have same : translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn (count+1)-31) 0
          0)
          (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p) =
              nextLower p (count+2) := by
        congr 1
        funext axis
        fin_cases axis <;> simp [nextLower,Tile.Construction.Passes.Fan.Route.routeColumn,
                            pos] <;> ring
      rw [same] at head
      obtain ⟨rest,spell⟩ := List.head?_eq_some_iff.mp head
      have second := ih (by omega) (by omega) (occupiedAfter base segment) ?_ ?_
      · rw [spell,List.cons_append] at second
        rw [List.append_assoc,spell,List.cons_append]
        exact steps_splice base segment (nextLower p (count+2))
          (rest ++ [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0])
          (segment_with_lower (by omega) bound p _ base initial entry) second
      · rw [occupied_after]
        exact initial.trans Finset.subset_union_left
      · rw [occupied_after]
        apply Finset.mem_union_right
        apply List.mem_toFinset.mpr
        dsimp only [segment]
        rw [segment_spelling,List.map_append,List.mem_append]
        right
        have equal : (segmentFork p (count+2)).1 =
            pos (Tile.Construction.Passes.Fan.Route.routeColumn (count+1)) 8 5 := by
          funext axis
          fin_cases axis <;> simp [segmentFork,Tile.Construction.Passes.Fan.Route.routeColumn,
                              pos] <;> ring
        simpa only [List.map_singleton,List.mem_singleton,equal]

/-- Complete source reset with one actual emitted head sentinel. Width
and all repeated segment ordinals remain symbolic. -/
private theorem reset_steps (p : Bool) (length : Nat) (positive : 0 < length) :
    NativeSteps (resetBase length) (resetNative p length ++
      [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0]) := by
  let shift := pos (32*((length-1 : Nat) : Int)) 0 0
  let tail := Tile.Construction.Passes.Fan.Route.tailPiece p (32*((length-1 : Nat) : Int)+31) ++
    [(pos (32*((length-1 : Nat) : Int)+31) 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile p)]
  let first :=
              translateMove shift
              (pos 31 8 4,Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
    (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex))
  have tailRoute := RouteOK.translate _ _
    (Tile.Construction.Passes.Fan.ReleaseTailFork.tailPiece_fork_lower_route
      Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
          Tile.Construction.Passes.Fan.Links.refS_pos p) shift
  have tailSpell :
      ((Tile.Construction.Passes.Fan.Route.tailPiece p 31 ++
        [(pos 31 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile p)]) ++
        [(pos 31 8 4,Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
          (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex))]).map
          (translateMove shift) = tail ++ [first] := by
    rw [List.map_append,← Tile.Construction.Passes.Fan.Links.reset_tail_eq]
    rfl
  simp only [List.append_assoc,List.singleton_append] at tailSpell
  rw [tailSpell] at tailRoute
  have tailSteps : NativeSteps (resetBase length) (tail ++ [first]) := by
    apply steps_mono (steps_of_route _ _ tailRoute)
    intro q member
    obtain ⟨old,oldMember,rfl⟩ := Finset.mem_image.mp member
    have alternatives : old = pos 31 8 6 ∨ old = pos 31 1 0 := by simpa using oldMember
    have cast : ((length-1 : Nat) : Int) = (length : Int)-1 := by omega
    rcases alternatives with rfl | rfl
    · have equal : Position.translate shift (pos 31 8 6) =
          pos (32*((length-1 : Nat) : Int)+31) 8 6 := by
        funext axis
        fin_cases axis <;> simp [shift,Position.translate,pos]
      rw [equal]
      exact guide_in_base (by omega)
    · have equal : Position.translate shift (pos 31 1 0) =
          pos (32*((length-1 : Nat) : Int)+31) 1 0 := by
        funext axis
        fin_cases axis <;> simp [shift,Position.translate,pos]
      rw [equal]
      exact fork_in_base (by omega)
  have rest := segments_steps p length length positive le_rfl
    (occupiedAfter (resetBase length) tail)
    (by rw [occupied_after]; exact Finset.subset_union_left) ?_
  · have head : (resetSegments p length length).head? = some first := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : length ≠ 0)
      rw [segments_succ,List.head?_append_of_ne_nil _ (segment_nonempty _ _ _)]
      rw [decide_eq_true rfl,Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift,
        List.head?_map]
      obtain ⟨t,head,_,tile⟩ := Tile.Construction.Passes.Fan.Links.segment_one_head p true
      rw [head,tile rfl]
      simp only [Option.map_some]
      apply congrArg some
      dsimp only [first]
      apply congrArg (fun v => translateMove v
        (pos 31 8 4,Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
          (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)))
      have cast : ((n+1-1 : Nat) : Int) = (n : Int) := by omega
      simp only [shift,first,cast,Tile.Construction.Passes.Fan.Route.routeColumn,Nat.cast_add,
          Nat.cast_one]
      funext axis
      fin_cases axis <;> simp [pos] <;> ring
    obtain ⟨remaining,spell⟩ := List.head?_eq_some_iff.mp head
    rw [spell,List.cons_append] at rest
    change NativeSteps _ ((tail ++ resetSegments p length length) ++ _)
    rw [List.append_assoc,spell,List.cons_append]
    exact steps_splice _ tail first _ tailSteps rest
  · rw [occupied_after]
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    change _ ∈ (Tile.Construction.Passes.Fan.Route.tailPiece p _ ++ [_]).map Prod.fst
    rw [List.map_append,List.mem_append]
    right
    simp only [List.map_singleton,List.mem_singleton]
    funext axis
    have cast : ((length-1 : Nat) : Int) = (length : Int)-1 := by omega
    fin_cases axis <;> simp [Tile.Construction.Passes.Fan.Route.routeColumn,pos,cast] <;> ring


private theorem segments_last (p : Bool) (length : Nat) :
    ∀ count, 0 < count → (resetSegments p length count).getLast? =
      some (pos (-1) 8 5,Tile.Construction.Passes.Fan.Route.middleForkTile p) := by
  intro count
  induction count with
  | zero => intro positive; omega
  | succ count ih =>
    intro positive
    rw [segments_succ,List.getLast?_append]
    cases count with
    | zero =>
      simp only [resetSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,
        List.getLast?_nil,Option.none_or]
      exact Tile.Construction.Passes.Fan.Links.segment_one_last p _
    | succ count => rw [ih (by omega)]; rfl

private theorem reset_last (p : Bool) (length : Nat) (positive : 0 < length) :
    (resetNative p length).getLast? = some (pos (-1) 8 5,
        Tile.Construction.Passes.Fan.Route.middleForkTile p) := by
  change ((_ ++ _) ++ resetSegments p length length).getLast? = _
  rw [List.getLast?_append,segments_last p length length positive]
  rfl

private theorem get_last_of (xs : List FMove) (last : FMove)
    (endpoint : xs.getLast? = some last) (i : Nat) (bound : i < xs.length)
    (terminal : i+1 = xs.length) : xs[i] = last := by
  rw [List.getLast?_eq_getElem?,show xs.length-1 = i by omega,
    List.getElem?_eq_getElem bound,Option.some.injEq] at endpoint
  exact endpoint

private theorem reset_moves (root : Dispatch.Root) (live : root.fanFinalState = .done) :
    (Dispatch.SourcePiece.fanReset root live).moves =
      (resetNative root.fanParity root.fanWord.bits.length).map
        (fun m => (m.1,Dispatch.fanTile root.side m.2)) := by
  simp only [Dispatch.SourcePiece.moves, Dispatch.fanReset, resetNative]

private theorem reset_move (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanReset root live) :
    r.localMove =
      let native := resetNative root.fanParity root.fanWord.bits.length
      let current := native[r.index.val]'(by
        have bound := r.index.isLt
        simpa only [source,reset_moves,List.length_map] using bound)
      (current.1,Dispatch.fanTile root.side current.2) := by
  change r.source.moves[r.index.val] = _
  simp only [source,Dispatch.SourcePiece.moves,Dispatch.fanReset,List.getElem_map]
  rfl

/-- Actual source-index successor, including the reset-to-head join.
The target uses the emitted head row, not an appended reference LU. -/
private theorem head_moves_length (root : Dispatch.Root) (live : root.fanFinalState = .done) :
    (Dispatch.SourcePiece.fanHead root live).moves.length =
      (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length := by
  simp only [Dispatch.SourcePiece.moves,Dispatch.fanHead,List.length_map,List.length_finRange]

private theorem sentinel_get (xs : List FMove) (last : FMove) (i : Nat)
    (terminal : i+1 = xs.length) (bound : i+1 < (xs ++ [last]).length) :
    (xs ++ [last])[i+1]'bound = last := by
  rw [List.getElem_append_right (by omega)]
  have zero : i+1-xs.length = 0 := by omega
  simp only [zero,List.getElem_cons_zero]

attribute [local irreducible] resetNative nativeSource

private theorem reset_target (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanReset root live) (ref : EntryRef) :
    let native := resetNative root.fanParity root.fanWord.bits.length
    let head := Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity 0
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove =
        let next := (native ++ [head])[r.index.val+1]'(by
          have bound := r.index.isLt
          simp only [source,reset_moves,List.length_map] at bound
          simp only [List.length_append,List.length_singleton]
          exact Nat.add_lt_add_right bound 1)
        (next.1,Dispatch.fanTile root.side next.2) := by
  dsimp only
  let native := resetNative root.fanParity root.fanWord.bits.length
  let head := Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity 0
  have bound : r.index.val < native.length := by
    simpa only [source,reset_moves,List.length_map] using r.index.isLt
  have fullBound : r.index.val+1 < (native ++ [head]).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  have choiceNone : r.choice = none := by
    have h := r.choice_eq
    have zero : r.source.choiceReached r.index.val = false := by
      generalize indexEq : r.index.val = i
      rw [source]
      rfl
    rw [zero] at h
    cases chosen : r.choice with
    | none => rfl
    | some ref => rw [chosen] at h; cases h
  by_cases more : r.index.val+1 < r.source.moves.length
  · let after : Dispatch.Occurrence := ⟨ref,r.ref,r.source,⟨r.index.val+1,more⟩,none,
        by simp only [Option.isSome_none,source,Dispatch.SourcePiece.choiceReached]⟩
    refine ⟨after,Dispatch.SourceGraph.serial r after rfl rfl ?_,rfl,rfl,rfl,rfl,?_,?_⟩
    · unfold Dispatch.ChoiceStep
      rw [choiceNone]
      exact Or.inl rfl
    · change (if h : r.index.val+1 = 0 then r.source.producer else
        (r.source.moves[r.index.val+1-1]'(by omega)).1) = _
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl
    · have nextBound : r.index.val+1 < native.length := by
        simpa only [source,reset_moves,List.length_map] using more
      rw [List.getElem_append_left nextBound]
      show r.source.moves[r.index.val+1] = _
      have moves : r.source.moves = native.map (fun m => (m.1,Dispatch.fanTile root.side m.2)) :=
        source ▸ reset_moves root live
      simp only [moves,List.getElem_map]
  · have last : r.index.val+1 = r.source.moves.length := by have := r.index.isLt; omega
    let piece := Dispatch.SourcePiece.fanHead root live
    have headBound : 0 < piece.moves.length := by
      rw [head_moves_length]
      exact Tile.Construction.Passes.Fan.ReleaseForkBranch.headFirstIndex.isLt
    let after : Dispatch.Occurrence := ⟨ref,r.ref,piece,⟨0,headBound⟩,none,rfl⟩
    refine ⟨after,Dispatch.SourceGraph.join r after
      (source ▸ Dispatch.PieceJoin.fanHead root live) last rfl ?_,rfl,rfl,rfl,?_,?_,?_⟩
    · unfold Dispatch.JoinChoice
      rw [source]
    · change root.fanFrame = r.source.frame
      rw [source]
      rfl
    · have terminal : r.index.val+1 = native.length := by
        simpa only [source,reset_moves,List.length_map] using last
      have move := get_last_of native _
        (reset_last root.fanParity root.fanWord.bits.length
            (Tile.Construction.Passes.Fan.Links.fanWord_length_pos root))
        r.index.val bound terminal
      have oldMove := reset_move root live r source
      change r.localMove = ((native[r.index.val]'bound).1,
        Dispatch.fanTile root.side (native[r.index.val]'bound).2) at oldMove
      rw [move] at oldMove
      rw [oldMove]
      rfl
    · have terminal : r.index.val+1 = native.length := by
        simpa only [source,reset_moves,List.length_map] using last
      have exit := sentinel_get native head r.index.val terminal (by
        simp only [List.length_append,List.length_singleton]; omega)
      change after.localMove = (((native ++ [head])[r.index.val+1]'fullBound).1,
        Dispatch.fanTile root.side ((native ++ [head])[r.index.val+1]'fullBound).2)
      simp only [exit]
      change piece.moves[0] = _
      simp only [piece,Dispatch.SourcePiece.moves,Dispatch.fanHead,List.getElem_map,
        List.getElem_finRange,List.getElem_cons_zero]
      dsimp only [head]
      rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq _ 0
          Tile.Construction.Passes.Fan.ReleaseForkBranch.headFirstIndex.isLt]
      unfold Tile.Construction.Passes.Fan.HeadSegments.headMove
          Tile.Construction.Passes.Fan.HeadSegments.headPosition
        Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile
      rfl


private theorem stop_mem_Blk (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanReset root live) :
    root.fanFrame.place (pos (-1) 8 4) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stageEq : stage (AuthSource.dispatch r : AuthSource code hcode hseed) =
      some (.dispatch root .fan) := by
    simp only [stage,source]
  rw [stageEq]
  change _ ∈ (needs hcode hseed (.dispatch root .fan)).map Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.stop,root.fanFrame.place (pos (-1) 8 4)⟩,?_,rfl⟩
  simp [strip]

private theorem station_cell_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live)
    (column : Fin root.fanWord.bits.length) (q : Position 3)
    (listed : q ∈ (Dispatch.SourcePiece.fanStation root column).moves.map
      (fun m => root.fanFrame.place m.1)) : q ≠ (history.placement c).position := by
  obtain ⟨b,hb,station,before,stationReg,stationSource,last⟩ :=
    Tile.Construction.Passes.Fan.OutReadStopCover.fanReset_completed_station T a ha r registered
        root live source column
  have stationListed : q ∈ station.source.moves.map (fun m => station.frame.place m.1) := by
    simpa only [Dispatch.Occurrence.frame,stationSource,Dispatch.SourcePiece.frame] using listed
  have allowed : FanWriter root station.source := by rw [stationSource]; rfl
  obtain ⟨d,hd,writer,writerRank,writerReg,writerSource,writerPosition⟩ :=
    Tile.Construction.Passes.Fan.OutgoingExitCapCover.completed_fan_writer T b hb station stationReg
        root
      allowed last q stationListed
  intro equal
  apply Tile.Construction.Select.ReturnRegistration.not_earlier_cell c d
    (lt_of_le_of_lt writerRank (lt_trans before earlier))
  have node := congrArg Prod.fst (T.1 d hd).node_eq
  rw [writerReg] at node
  exact node.symm.trans (writerPosition.trans equal)

private theorem station_guide_listed (root : Dispatch.Root)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place (pos (32*(column.val : Int)+31) 8 6) ∈
      (Dispatch.SourcePiece.fanStation root column).moves.map
          (fun m => root.fanFrame.place m.1) := by
  rw [native_moves (ResetAncestor.station column)]
  simp only [nativeSource,List.map_map,Function.comp_def]
  rw [Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl column.isLt]
  apply List.mem_map.mpr
  refine ⟨_,Tile.Construction.Passes.Fan.ReleaseGuideBlocker.guideBlocker_mem_station root.fanParity
    (root.fanStateAt column.val) (root.fanWord.bits[column.val]'column.isLt),?_⟩
  congr 1
  funext axis
  fin_cases axis <;> simp [translateMove,Position.translate,pos]

private theorem station_fork_listed (root : Dispatch.Root)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place (pos (32*(column.val : Int)+31) 1 0) ∈
      (Dispatch.SourcePiece.fanStation root column).moves.map
          (fun m => root.fanFrame.place m.1) := by
  rw [native_moves (ResetAncestor.station column)]
  simp only [nativeSource,List.map_map,Function.comp_def]
  rw [Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl column.isLt]
  apply List.mem_map.mpr
  refine ⟨(pos 31 1 0,Tile.Construction.Passes.Fan.Station.forkTile root.fanParity
    (root.fanStateAt column.val) (root.fanWord.bits[column.val]'column.isLt)),?_,?_⟩
  · simp only [Tile.Construction.Passes.Fan.Station.stationPiece,List.mem_append,List.mem_singleton]
    exact Or.inr trivial
  · congr 1
    funext axis
    fin_cases axis <;> simp [translateMove,Position.translate,pos]

/-- Every fixed blocker has an actual already occupied source. The
original stop need is covered in the earlier Tower, using the checked
`fan_stop_cover` recipe; station blockers use actual earlier completions. -/
private theorem base_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live) (q : Position 3)
    (member : q ∈ resetBase root.fanWord.bits.length) :
    root.fanFrame.place q ≠ (history.placement c).position := by
  rcases Finset.mem_insert.mp member with rfl | stations
  · intro equal
    apply Tile.Construction.Passes.Fup.Registration.registered_fresh T a c ha earlier
    rw [registered,← equal]
    exact stop_mem_Blk root live r source
  · obtain ⟨column,bound,member⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp stations)
    have bound := List.mem_range.mp bound
    let index : Fin root.fanWord.bits.length := ⟨column,bound⟩
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact station_cell_not_birth T c a ha earlier r registered root live source index _
        (station_guide_listed root index)
    · exact station_cell_not_birth T c a ha earlier r registered root live source index _
        (station_fork_listed root index)

/-- All original reset ordinals, including its terminal head handoff,
produce the exact full next source node under the genuine raw binders. -/
theorem raw_fan_reset_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  have ancestor : ResetAncestor root r.source := source ▸ ResetAncestor.reset live
  obtain ⟨inputTile,inputOwned,inputTileEq,inputBlocked⟩ :=
    registered_input T _ a haN rfl r reg root ancestor
  let native := resetNative root.fanParity root.fanWord.bits.length
  let head := Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity 0
  let route := native ++ [head]
  have bound : r.index.val < native.length := by
    simpa only [source,reset_moves,List.length_map] using r.index.isLt
  have nextBound : r.index.val+1 < route.length := by
    simp only [route,List.length_append,List.length_singleton]
    omega
  have move := reset_move root live r source
  have nativeMember : native[r.index.val] ∈ nativeSource r.source := by
    simpa only [source,nativeSource] using List.getElem_mem bound
  obtain ⟨owned,noLaunch⟩ := native_owned_no_launch ancestor _ nativeMember
  have tileEq : inputTile = (native[r.index.val]'bound).2 :=
    render_injective root.side (inputTileEq.symm.trans (congrArg Prod.snd move))
  subst inputTile
  obtain ⟨past,out,step,origin⟩ := steps_get (code := code) (resetBase root.fanWord.bits.length)
    route r.index.val (reset_steps root.fanParity root.fanWord.bits.length
      (Tile.Construction.Passes.Fan.Links.fanWord_length_pos root)) nextBound
  rw [List.getElem_append_left bound] at step
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side) d = e :=
    Equiv.apply_symm_apply _ _
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input
      (native[r.index.val]'bound).2 := by
    intro equal
    apply fresh
    rw [position,← de,equal]
    exact inputBlocked
  have currentStock : Dispatch.fanTile root.side (native[r.index.val]'bound).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    have h := history.placement_mem a
    have node := congrArg Prod.snd (T.1 a haN).node_eq
    rw [reg] at node
    change r.tile = (history.placement a).tile at node
    rw [← node] at h
    change r.localMove.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock
        at h
    rw [congrArg Prod.snd move] at h
    exact h
  have nativePositive := positive
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.localMove.2
    (history.placement c).tile e at nativePositive
  rw [congrArg Prod.snd move,← de] at nativePositive
  have classification := checked_contact root.side native[r.index.val] route[r.index.val+1]
    owned noLaunch currentStock past out step (history.placement c).tile d stock nativePositive
        notInput
  have frame : r.frame = root.fanFrame := congrArg Dispatch.SourcePiece.frame source
  have direction : r.frame.direction d = e :=
    (native_direction ancestor d).trans de
  have placed : (history.placement c).position =
      r.frame.place (nbr (native[r.index.val]'bound).1 d) := by
    have oldPosition := congrArg (fun m : StringMove => r.frame.place m.1) move
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [oldPosition,← direction]
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr _ _ _
  rcases classification with ⟨forward,childTile⟩ | blocked
  · obtain ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,afterMove⟩ :=
      reset_target root live r source (.birth (history.rank c))
    have childPosition : (history.placement c).position = after.position := by
      rw [placed,forward,step.1]
      exact (congrArg (fun m : StringMove => r.frame.place m.1) afterMove).symm.trans
        (by change r.frame.place after.localMove.1 = after.frame.place after.localMove.1
            rw [afterFrame])
    have childTile' : (history.placement c).tile = after.tile :=
      childTile.trans (congrArg Prod.snd afterMove).symm
    have incoming : after.inputFace = e.opposite := by
      have reverse : nbr (route[r.index.val+1]'nextBound).1 out.opposite =
          (native[r.index.val]'bound).1 := by
        rw [← step.1,nbr_nbr_opposite]
      change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
      rw [afterFrame,afterMove,predecessor,move,
        Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
      have turn : r.frame.direction out.opposite =
          Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
              root.side) out.opposite :=
        native_direction ancestor out.opposite
      rw [turn,Tile.Construction.Family.OwnedFrame.turnJ_opp,← forward,de]
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨graph,hparent,?_,?_,?_⟩
      · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
        rw [afterFrame,predecessor]
      · rw [incoming,← childPosition,position,nbr_nbr_opposite]
      · obtain ⟨label,parentFace,childFace⟩ :=
          Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
        refine ⟨label,?_,?_⟩
        · rw [incoming,← childTile']
          exact childFace
        · rw [incoming,Direction.opposite_opposite]
          exact parentFace
    exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile'⟩
  · rcases origin _ blocked with fixed | prior
    · apply False.elim
      apply base_not_birth T c a haN ha r reg root live source _ fixed
      rw [← frame]
      exact placed.symm
    · have prior' : nbr (native[r.index.val]'bound).1 d ∈
          (native.take r.index.val).map Prod.fst := by
        rw [List.take_append_of_le_length (by omega : r.index.val ≤ native.length)] at prior
        exact prior
      apply False.elim
      apply fresh
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      let index : Nat := r.index.val
      change _ ∈ (r.source.moves.take index).map (fun m => r.frame.place m.1)
      rw [native_moves ancestor,← List.map_take,List.map_map]
      obtain ⟨m,member,point⟩ := List.mem_map.mp prior'
      exact List.mem_map.mpr ⟨m,by simpa only [source,nativeSource] using member,
        (congrArg r.frame.place point).trans placed.symm⟩

/-- Whole original `fanReset` parent branch, without input, geometry,
receiver-classification, or future-readiness assumptions. -/
theorem raw_fan_reset_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
    raw_fan_reset_node T c hc a ha parent r registered root live source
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

#print axioms native_partner
#print axioms registered_input
#print axioms reset_steps
#print axioms base_not_birth

end
end Tile.Construction.Passes.Fan.Registration

#check @Tile.Construction.Passes.Fan.Registration.raw_fan_reset_node
#check @Tile.Construction.Passes.Fan.Registration.raw_fan_reset_admitted
#print axioms Tile.Construction.Passes.Fan.Registration.raw_fan_reset_node
#print axioms Tile.Construction.Passes.Fan.Registration.raw_fan_reset_admitted
