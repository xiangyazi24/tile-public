/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fan.Registration

/-! Original FAN station-parent registration. The checked station route covers
all internal ordinals. At its final fork the actual occupied strip selects the
next column or forces the live reset key; no final-state premise is carried. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.Driver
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

private abbrev FMove := PhysicalMove 3 Label
private def native (root : Dispatch.Root) (col : Fin root.fanWord.bits.length) : List FMove :=
  stationPiece root.fanParity (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt)
private def offset (col : Nat) : Position 3 := pos (32*(col : Int)) 0 0
private def renderMove (root : Dispatch.Root) (col : Nat) (m : FMove) : StringMove :=
  (Position.translate (offset col) m.1,Dispatch.fanTile root.side m.2)

private theorem station_moves (root : Dispatch.Root) (col : Fin root.fanWord.bits.length) :
    (Dispatch.SourcePiece.fanStation root col).moves =
        (native root col).map (renderMove root col.val) := by
  simp only [Dispatch.SourcePiece.moves]
  rw [Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
  rfl

private theorem station_length (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) :
    r.source.moves.length = (native root col).length := by
  exact (congrArg (fun s : Dispatch.SourcePiece => s.moves.length) source).trans
    (by rw [station_moves,List.length_map])

private theorem station_move (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) :
    r.localMove = renderMove root col.val ((native root col)[r.index.val]'(by
      exact lt_of_lt_of_eq r.index.isLt (station_length root col r source))) := by
  unfold Dispatch.Occurrence.localMove
  simp only [source,station_moves,List.getElem_map]

private theorem station_frame (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) : r.frame =
        root.fanFrame :=
  congrArg Dispatch.SourcePiece.frame source

private theorem station_direction (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) (d : Direction 3) :
    r.frame.direction d = Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame root.side) d := by
  rw [station_frame root col r source]
  change Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn d = _
  rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn root]

private theorem native_nonempty (root : Dispatch.Root) (col : Fin root.fanWord.bits.length) :
    0 < (native root col).length := by
  simp only [native,stationPiece,List.length_append,List.length_singleton]
  omega

private theorem native_head (root : Dispatch.Root) (col : Fin root.fanWord.bits.length) :
    (native root col)[0]'(native_nonempty root col) =
      (pos (-1) 1 1,Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
          (root.fanStateAt col.val) false .lu) := by
  have head := Tile.Construction.Passes.Fan.Driver.template_head root.fanParity
      (root.fanStateAt col.val)
    (root.fanWord.bits[col.val]'col.isLt)
  change (native root col).head? = some _ at head
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (native_nonempty root col),Option.some.injEq]
      at head
  exact head

private theorem native_last (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (j : Nat) (bound : j < (native root col).length) (last : j+1 = (native root col).length) :
    (native root col)[j] =
      (pos 31 1 0,forkTile root.fanParity (root.fanStateAt col.val)
          (root.fanWord.bits[col.val]'col.isLt)) := by
  have endpoint : (native root col).getLast? = some
      (pos 31 1 0,forkTile root.fanParity (root.fanStateAt col.val)
          (root.fanWord.bits[col.val]'col.isLt)) := by
    simp only [native,stationPiece,List.getLast?_append,List.getLast?_singleton,Option.some_or]
  rw [List.getLast?_eq_getElem?,show (native root col).length-1 = j by omega,
    List.getElem?_eq_getElem bound,Option.some.injEq] at endpoint
  exact endpoint

/-- Extract the existing native route certificate at an arbitrary ordinal;
its blockers remain the original reader base or the literal earlier prefix. -/
private theorem route_get (base : Finset (Position 3)) (route : List FMove)
    (checked : RouteOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet) base route)
    (i : Nat) (bound : i+1 < route.length) :
    ∃ past out, LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      past ⟨route[i]'(by omega),out,route[i+1]'bound⟩ ∧
      ∀ q ∈ past, q ∈ base ∨ q ∈ (route.take i).map Prod.fst := by
  induction route generalizing base i with
  | nil => simp at bound
  | cons current rest ih =>
    cases rest with
    | nil => simp only [List.length_cons,List.length_nil] at bound; omega
    | cons next rest =>
      cases i with
      | zero =>
        obtain ⟨⟨out,step⟩,tail⟩ := checked
        exact ⟨base,out,step,fun q member => Or.inl member⟩
      | succ i =>
        obtain ⟨past,out,step,origin⟩ := ih (insert current.1 base) checked.2 i
          (by simp only [List.length_cons] at bound ⊢; omega)
        refine ⟨past,out,step,?_⟩
        intro q member
        rcases origin q member with initial | prior
        · rcases Finset.mem_insert.mp initial with equal | initial
          · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
          · exact Or.inl initial
        · exact Or.inr (List.mem_cons_of_mem _ prior)

private theorem station_owned (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (m : FMove) (member : m ∈ native root col) :
    m.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock ∧
        Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  refine ⟨?_,?_⟩
  · rw [Tile.Construction.Passes.Fan.String.ownFamily,Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact (mem_stationFamily_stock_iff m.2).mpr
      ⟨root.fanParity,root.fanStateAt col.val,root.fanWord.bits[col.val],m.1,member⟩
  · intro d p face
    rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry root.fanParity
      (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt) m member d (.bfLaunch p) face
          with
      privateFace | ⟨_,_,_,impossible⟩
    · exact privateFace trivial
    · cases impossible

private theorem render_inj (side : Fin 4) : Function.Injective (Dispatch.fanTile side) := by
  intro a b equal
  exact GlueLift.liftTile_injective (Tile.Construction.Passes.Fan.String.labelName side)
    (Tile.Construction.Passes.Fan.SpellInj.labelName_injective side)
        (Tile.Construction.Frames.Frozen.tile_injective _ equal)

private theorem choice_none (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) : r.choice = none := by
  have h := r.choice_eq
  have zero : r.source.choiceReached r.index.val = false := by
    generalize r.index.val = j
    rw [source]
    rfl
  rw [zero] at h
  cases chosen : r.choice with
  | none => rfl
  | some v => rw [chosen] at h; cases h

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

private theorem strip_blocked (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col)
    (need : Need) (member : need ∈ strip root.fanWord root.fanFrame) :
    need.position ∈ (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp only [stage,source,Option.elim_some,needs]
  exact List.mem_map.mpr ⟨need,member,rfl⟩

private theorem read_blocked (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) :
    root.fanFrame.place (Position.translate (offset col.val)
      (Tile.Construction.Passes.Fan.Driver.readGuard (root.fanWord.bits[col.val]'col.isLt))) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  have member : (⟨.read col.val (root.fanWord.bits[col.val]'col.isLt),root.fanFrame.place
      (Position.translate (columnOrigin root.fanWord.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (root.fanWord.bits[col.val]'col.isLt)))⟩ :
            Need) ∈
      strip root.fanWord root.fanFrame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  have blocked := strip_blocked (code := code) (hcode := hcode) (hseed := hseed) root col r source _
      member
  rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt] at blocked
  exact blocked

private theorem fork_guard_blocked (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) :
    root.fanFrame.place (Position.translate (offset col.val)
      (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
          (col.val+1 = root.fanWord.bits.length)))) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  have member : (⟨.exit col.val (decide (col.val+1 = root.fanWord.bits.length)),root.fanFrame.place
      (Position.translate (columnOrigin root.fanWord.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (col.val+1 = root.fanWord.bits.length))))⟩ : Need) ∈
      strip root.fanWord root.fanFrame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  have blocked := strip_blocked (code := code) (hcode := hcode) (hseed := hseed) root col r source _
      member
  rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt] at blocked
  exact blocked

/-- A later column's producer is the actual earlier completed fork. It is
not assumed to lie in the current column's local blocked list. -/
private theorem producer_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (source : r.source = .fanStation root col)
    (fresh : (history.placement c).position ∉ (AuthSource.dispatch r :
        AuthSource code hcode hseed).Blk) :
    root.fanFrame.place (Position.translate (offset col.val) (pos (-1) 1 0)) ≠
      (history.placement c).position := by
  by_cases first : col.val = 0
  · intro equal
    apply fresh
    rw [← equal,first]
    have blocked := strip_blocked (code := code) (hcode := hcode) (hseed := hseed) root col r source
      ⟨.parent,root.fanFrame.place (pos (-1) 1 0)⟩ (by simp [strip])
    have zero : Position.translate (offset 0) (pos (-1) 1 0) = pos (-1) 1 0 := by
      funext axis
      fin_cases axis <;> simp [offset,Position.translate,pos]
    rw [zero]
    exact blocked
  · let previous : Fin root.fanWord.bits.length := ⟨col.val-1,by omega⟩
    obtain ⟨b,hb,before,beforeRank,beforeReg,beforeSource,last⟩ :=
      Tile.Construction.Passes.Fan.OutReadStopCover.fanStation_earlier_column T _ a ha rfl r
          registered root col previous source (by dsimp [previous]; omega)
    have move := station_move root previous before beforeSource
    have bound := lt_of_lt_of_eq before.index.isLt (station_length root previous before
        beforeSource)
    have terminal : before.index.val+1 = (native root previous).length :=
      last.trans (station_length root previous before beforeSource)
    rw [native_last root previous before.index.val bound terminal] at move
    have point : before.position = root.fanFrame.place
        (Position.translate (offset col.val) (pos (-1) 1 0)) := by
      change before.frame.place before.localMove.1 = _
      rw [station_frame root previous before beforeSource,move]
      apply congrArg root.fanFrame.place
      funext axis
      fin_cases axis <;> simp [renderMove,offset,Position.translate,pos,previous] <;> omega
    intro equal
    apply Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b
        (lt_trans beforeRank earlier)
    have node := congrArg Prod.fst (T.1 b hb).node_eq
    rw [beforeReg] at node
    exact node.symm.trans (point.trans equal)

private theorem base_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (source : r.source = .fanStation root col)
    (fresh : (history.placement c).position ∉ (AuthSource.dispatch r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (member : q ∈ Tile.Construction.Passes.Fan.ReaderJoint.readerInitial
        (root.fanWord.bits[col.val]'col.isLt)) :
    root.fanFrame.place (Position.translate (offset col.val) q) ≠
        (history.placement c).position := by
  simp only [Tile.Construction.Passes.Fan.ReaderJoint.readerInitial,Finset.mem_insert,
      Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact producer_not_birth T c a ha earlier r registered root col source fresh
  · intro equal
    apply fresh
    rw [← equal]
    exact read_blocked root col r source

private theorem past_blocked (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col)
    (q : Position 3) (member : q ∈ ((native root col).take r.index.val).map Prod.fst) :
    root.fanFrame.place (Position.translate (offset col.val) q) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change _ ∈ (r.source.moves.take r.index.val).map (fun m => r.frame.place m.1)
  have moves : r.source.moves = (native root col).map (renderMove root col.val) := source ▸
      station_moves root col
  generalize index : r.index.val = k at member ⊢
  rw [moves,← List.map_take,List.map_map]
  obtain ⟨m,member,point⟩ := List.mem_map.mp member
  refine List.mem_map.mpr ⟨m,member,?_⟩
  rw [station_frame root col r source]
  exact congrArg (fun q => root.fanFrame.place (Position.translate (offset col.val) q)) point

/-- Source constructors retain the current physical predecessor while the
word and native control state advance only through the original driver. -/
private theorem serial_target (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) (ref : EntryRef)
    (more : r.index.val+1 < r.source.moves.length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove = r.source.moves[r.index.val+1] := by
  let after : Dispatch.Occurrence := ⟨ref,r.ref,r.source,⟨r.index.val+1,more⟩,none,
    by simp only [Option.isSome_none,source,Dispatch.SourcePiece.choiceReached]⟩
  refine ⟨after,Dispatch.SourceGraph.serial r after rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · unfold Dispatch.ChoiceStep
    rw [choice_none root col r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1 = 0 then r.source.producer else
        (r.source.moves[r.index.val+1-1]'(by omega)).1) = _
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl

private theorem next_target (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) (ref : EntryRef)
    (last : r.index.val+1 = r.source.moves.length) (more : col.val+1 < root.fanWord.bits.length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove =
        renderMove root col.val (pos 31 1 1,Tile.Construction.Passes.Fan.StructuralReader.readerTile
            root.fanParity
          (nextState (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt))
              false .lu) := by
  let next : Fin root.fanWord.bits.length := ⟨col.val+1,more⟩
  have bound : 0 < (Dispatch.SourcePiece.fanStation root next).moves.length := by
    rw [station_moves,List.length_map]
    exact native_nonempty root next
  let after : Dispatch.Occurrence := ⟨ref,r.ref,.fanStation root next,⟨0,bound⟩,none,rfl⟩
  have move := station_move root col r source
  have oldBound := lt_of_lt_of_eq r.index.isLt (station_length root col r source)
  rw [native_last root col r.index.val oldBound (last.trans (station_length root col r source))]
      at move
  refine ⟨after,Dispatch.SourceGraph.join r after (source ▸
      Dispatch.PieceJoin.fanNext root col next rfl) last rfl
      (by unfold Dispatch.JoinChoice; rw [source]),
    rfl,rfl,rfl,(station_frame root col r source).symm,?_,?_⟩
  · rw [move]
    change Position.translate (stationOrigin (fanDriver root.fanParity) root.fanWord.bits.length
        next.val)
      (pos (-1) 1 0) = Position.translate (offset col.val) (pos 31 1 0)
    rw [Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl next.isLt]
    funext axis
    fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
  · have newMove := station_move root next after rfl
    rw [native_head] at newMove
    rw [newMove]
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [renderMove,offset,Position.translate,pos,next] <;> ring
    · change Dispatch.fanTile root.side (Tile.Construction.Passes.Fan.StructuralReader.readerTile
        root.fanParity
        (root.fanStateAt (col.val+1)) false .lu) = _
      rw [Tile.Construction.Passes.Fan.Links.fanStateAt_succ root col.val col.isLt]
      rfl

private theorem reset_first (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (bound : 0 < (Dispatch.SourcePiece.fanReset root live).moves.length) :
    (Dispatch.SourcePiece.fanReset root live).moves[0] =
      (Position.translate (offset (root.fanWord.bits.length-1)) (pos 31 2 0),
        Dispatch.fanTile root.side (resetHeadTile root.fanParity)) := by
  have first : (Dispatch.SourcePiece.fanReset root live).moves.head? = some
      (Position.translate (offset (root.fanWord.bits.length-1)) (pos 31 2 0),
        Dispatch.fanTile root.side (resetHeadTile root.fanParity)) := by
    simp only [Dispatch.SourcePiece.moves,Dispatch.fanReset,List.head?_map,List.head?_append]
    rw [Tile.Construction.Passes.Fan.Links.tail_piece_shift root.fanParity
        (32*((root.fanWord.bits.length-1 : Nat) : Int)+31)]
    simp only [List.head?_map,Tile.Construction.Passes.Fan.ReleaseHandoff.resetHead_tailFirst,
      Option.map_some,Option.some_or]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [translateMove,offset,Position.translate,pos] <;> ring
    · rfl
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem bound,Option.some.injEq] at first
  exact first

private theorem reset_target (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (r : Dispatch.Occurrence) (source : r.source = .fanStation root col) (ref : EntryRef)
    (last : r.index.val+1 = r.source.moves.length) (terminal : col.val+1 = root.fanWord.bits.length)
    (done : nextState (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt) = .done) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove = renderMove root col.val
        (pos 31 2 0,resetHeadTile root.fanParity) := by
  have live : root.fanFinalState = .done := by
    rw [Tile.Construction.Passes.Fan.Links.fanFinal_eq,← terminal,
        Tile.Construction.Passes.Fan.Links.fanStateAt_succ root col.val col.isLt]
    exact done
  let piece := Dispatch.SourcePiece.fanReset root live
  have bound : 0 < piece.moves.length := by
    simp only [piece,Dispatch.SourcePiece.moves,Dispatch.fanReset,List.length_map,
        List.length_append,
      List.length_singleton]
    omega
  let after : Dispatch.Occurrence := ⟨ref,r.ref,piece,⟨0,bound⟩,none,rfl⟩
  have move := station_move root col r source
  have oldBound := lt_of_lt_of_eq r.index.isLt (station_length root col r source)
  rw [native_last root col r.index.val oldBound (last.trans (station_length root col r source))]
      at move
  refine ⟨after,Dispatch.SourceGraph.join r after
    (source ▸ Dispatch.PieceJoin.fanReset root col terminal live) last rfl
        (by unfold Dispatch.JoinChoice; rw [source]),
    rfl,rfl,rfl,(station_frame root col r source).symm,?_,?_⟩
  · rw [move]
    change Position.translate (columnOrigin root.fanWord.bits.length (root.fanWord.bits.length-1))
      (pos 31 1 0) = Position.translate (offset col.val) (pos 31 1 0)
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl (by omega)]
    have h : root.fanWord.bits.length-1 = col.val := by omega
    rw [h]
    rfl
  · change piece.moves[0] = _
    rw [reset_first]
    have h : root.fanWord.bits.length-1 = col.val := by omega
    rw [h]
    rfl

/-- Every original station column and ordinal is handled under the original
raw binders. Observing a final reset contact proves the final done state. -/
theorem raw_fan_station_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (source : r.source = .fanStation root col) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  have frame := station_frame root col r source
  have move := station_move root col r source
  have bound := lt_of_lt_of_eq r.index.isLt (station_length root col r source)
  let current : FMove := (native root col)[r.index.val]'bound
  have nativeMove : r.localMove = renderMove root col.val current := move
  obtain ⟨owned,noLaunch⟩ := station_owned root col current (List.getElem_mem bound)
  obtain ⟨inputTile,inputOwned,inputTileEq,inputBlocked⟩ :=
    Tile.Construction.Passes.Fan.Registration.registered_input T _ a haN rfl r reg root
      (source ▸ Tile.Construction.Passes.Fan.Registration.ResetAncestor.station col)
  have tile : r.tile = Dispatch.fanTile root.side current.2 := congrArg Prod.snd nativeMove
  have inputEq : inputTile = current.2 := render_inj root.side (inputTileEq.symm.trans tile)
  subst inputTile
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side) d = e := Equiv.apply_symm_apply _ _
  have direction : r.frame.direction d = e := (station_direction root col r source d).trans de
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have placed : (history.placement c).position = root.fanFrame.place
      (Position.translate (offset col.val) (nbr current.1 d)) := by
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [nativeMove,← direction]
    change nbr (r.frame.place (Position.translate (offset col.val) current.1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,route_nbr_translate,frame]
  have notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input current.2 := by
    intro equal
    apply fresh
    rw [position,← de,equal]
    exact inputBlocked
  have currentStock : Dispatch.fanTile root.side current.2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    have member := history.placement_mem a
    have node := congrArg Prod.snd (T.1 a haN).node_eq
    rw [reg] at node
    change r.tile = (history.placement a).tile at node
    rw [← node,tile] at member
    exact member
  have nativePositive := positive
  rw [tile,← de] at nativePositive
  have target : ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (Position.translate (offset col.val) (nbr current.1 d),
          (history.placement c).tile) := by
    by_cases more : r.index.val+1 < r.source.moves.length
    · have nextBound : r.index.val+1 < (native root col).length :=
        lt_of_lt_of_eq more (station_length root col r source)
      have route := Tile.Construction.Passes.Fan.GuideCompose.stationPiece_route
          Tile.Construction.Passes.Fan.Links.refS
        Tile.Construction.Passes.Fan.Links.refS_stock Tile.Construction.Passes.Fan.Links.refS_pos
            root.fanParity
        (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt)
      obtain ⟨past,out,step,origin⟩ := route_get _ (native root col) route r.index.val nextBound
      have contact := Tile.Construction.Passes.Fan.Registration.checked_contact root.side current
        (native root col)[r.index.val+1] owned noLaunch currentStock past out step
        (history.placement c).tile d stock nativePositive notInput
      rcases contact with ⟨forward,childTile⟩ | blocked
      · obtain ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,afterMove⟩ :=
          serial_target root col r source (.birth (history.rank c)) more
        refine ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,?_⟩
        rw [afterMove]
        have moves : r.source.moves = (native root col).map (renderMove root col.val) := source ▸
            station_moves root col
        simp only [moves,List.getElem_map]
        change renderMove root col.val (native root col)[r.index.val+1] = _
        rw [childTile,forward,step.1]
        rfl
      · rcases origin _ blocked with initial | prior
        · exact False.elim ((base_not_birth T c a haN ha r reg root col source fresh _ initial)
            placed.symm)
        · exact False.elim (fresh (by rw [placed]; exact past_blocked root col r source _ prior))
    · have last : r.index.val+1 = r.source.moves.length := by have := r.index.isLt; omega
      have terminal : r.index.val+1 = (native root col).length :=
          last.trans (station_length root col r source)
      have currentEq := native_last root col r.index.val bound terminal
      change current = _ at currentEq
      obtain ⟨child,childOwned,childTile,g,parentFace,childFace⟩ :=
          Tile.Construction.Passes.Fan.Registration.native_partner
        root.side current.2 owned noLaunch currentStock (history.placement c).tile d stock
            nativePositive notInput
      have canonical : child ∈ Tile.Construction.Passes.Fan.Links.refS.tileSet := by
        rw [Tile.Construction.Passes.Fan.Links.refS_stock,
            Tile.Construction.Passes.Fan.String.own_stock_union_launchers]
        exact Finset.mem_union_left _ childOwned
      have receives : child ∈ incomingTiles Tile.Construction.Passes.Fan.Links.refS current.2
          d := by
        rw [mem_incomingTiles]
        refine ⟨canonical,?_⟩
        rw [parentFace,childFace]
        exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨g,rfl,rfl,
            Tile.Construction.Passes.Fan.Links.refS_pos g⟩
      have input : Tile.Construction.Passes.Fan.Orientation.input current.2 = xm := by
        obtain ⟨g,face,recv⟩ := (Tile.Construction.Passes.Fan.Orientation.fork_oriented
            root.fanParity
          (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt)).1
        rw [currentEq]
        have owned' : forkTile root.fanParity (root.fanStateAt col.val)
            (root.fanWord.bits[col.val]'col.isLt) ∈
                Tile.Construction.Passes.Fan.String.ownFamily.stock := by
          simpa only [currentEq] using owned
        exact (Tile.Construction.Passes.Fan.Orientation.input_of_recv owned' face recv).symm
      have directions : d = zp ∨ d = yp := by
        have hd : d ≠ xm := input ▸ notInput
        rw [currentEq] at parentFace
        simp only [forkTile,if_neg hd] at parentFace
        by_cases hz : d = zp
        · exact Or.inl hz
        · simp only [if_neg hz] at parentFace
          split at parentFace
          next hy => exact Or.inr hy
          next => cases parentFace
      rcases directions with forward | forward
      · have full : child = Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
          (nextState (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt))
              false .lu := by
          rw [currentEq,forward] at receives
          exact (Tile.Construction.Passes.Fan.StationRoute.nextLU_receiver_iff
              Tile.Construction.Passes.Fan.Links.refS
            Tile.Construction.Passes.Fan.Links.refS_stock
                Tile.Construction.Passes.Fan.Links.refS_pos _ _ _ child).mp receives
        by_cases next : col.val+1 < root.fanWord.bits.length
        · obtain ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,afterMove⟩ :=
            next_target root col r source (.birth (history.rank c)) last next
          refine ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,?_⟩
          rw [afterMove,childTile,full,forward,currentEq]
          apply Prod.ext
          · apply congrArg (Position.translate (offset col.val))
            change pos 31 1 1 = nbr (pos 31 1 0) zp
            decide
          · rfl
        · have lastCol : col.val+1 = root.fanWord.bits.length := by have := col.isLt; omega
          have blocked := fork_guard_blocked (code := code) (hcode := hcode) (hseed := hseed) root
              col r source
          simp only [lastCol,decide_true,Tile.Construction.Passes.Delay.Driver.exitGuard,ite_true]
              at blocked
          apply False.elim
          apply fresh
          rw [placed,forward,currentEq]
          change root.fanFrame.place (Position.translate (offset col.val) (nbr (pos 31 1 0) zp)) ∈ _
          rw [show nbr (pos 31 1 0) zp = pos 31 1 1 from by decide]
          exact blocked
      · have done :
          nextState (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt) = .done := by
          by_contra notDone
          rw [currentEq,forward,
              Tile.Construction.Passes.Fan.StationRoute.dormantReset_incoming_empty
            Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock _
                _ _ notDone] at receives
          exact Finset.notMem_empty _ receives
        have full : child = resetHeadTile root.fanParity := by
          rw [currentEq,forward] at receives
          exact (Tile.Construction.Passes.Fan.StationRoute.resetHead_receiver_iff
              Tile.Construction.Passes.Fan.Links.refS
            Tile.Construction.Passes.Fan.Links.refS_stock
                Tile.Construction.Passes.Fan.Links.refS_pos _ _ _ done child).mp receives
        by_cases next : col.val+1 < root.fanWord.bits.length
        · have notLast : col.val+1 ≠ root.fanWord.bits.length := by omega
          have blocked := fork_guard_blocked (code := code) (hcode := hcode) (hseed := hseed) root
              col r source
          simp only [notLast,decide_false,Tile.Construction.Passes.Delay.Driver.exitGuard,ite_false]
              at blocked
          apply False.elim
          apply fresh
          rw [placed,forward,currentEq]
          change root.fanFrame.place (Position.translate (offset col.val) (nbr (pos 31 1 0) yp)) ∈ _
          rw [show nbr (pos 31 1 0) yp = pos 31 2 0 from by decide]
          simpa only [Bool.false_eq_true,ite_false] using blocked
        · have lastCol : col.val+1 = root.fanWord.bits.length := by have := col.isLt; omega
          obtain ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,afterMove⟩ :=
            reset_target root col r source (.birth (history.rank c)) last lastCol done
          refine ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,?_⟩
          rw [afterMove,childTile,full,forward,currentEq]
          apply Prod.ext
          · apply congrArg (Position.translate (offset col.val))
            change pos 31 2 0 = nbr (pos 31 1 0) yp
            decide
          · rfl
  obtain ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,afterMove⟩ := target
  have childPosition : (history.placement c).position = after.position := by
    rw [placed]
    change _ = after.frame.place after.localMove.1
    rw [afterFrame,afterMove,frame]
  have childTile : (history.placement c).tile = after.tile := (congrArg Prod.snd afterMove).symm
  have incoming : after.inputFace = e.opposite := by
    have reverse : nbr (Position.translate (offset col.val) (nbr current.1 d)) d.opposite =
        Position.translate (offset col.val) current.1 := by
      rw [route_nbr_translate,nbr_nbr_opposite]
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
    rw [afterFrame,afterMove,predecessor,nativeMove]
    change r.frame.direction (Tile.Construction.Select.Select.routeDirection
      (Position.translate (offset col.val) (nbr current.1 d))
      (Position.translate (offset col.val) current.1)) = _
    rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
    rw [station_direction root col r source,Tile.Construction.Family.OwnedFrame.turnJ_opp,de]
  have successor : Dispatch.SourceSuccessor r after := by
    refine ⟨graph,hparent,?_,?_,?_⟩
    · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
      rw [afterFrame,predecessor]
    · rw [incoming,← childPosition,position,nbr_nbr_opposite]
    · obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces
        _ _ _ positive
      refine ⟨label,?_,?_⟩
      · rw [incoming,← childTile]; exact childFace
      · rw [incoming,Direction.opposite_opposite]; exact parentFace
  exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile⟩

/-- The complete original FAN station-parent group, across all columns and
ordinals, consumes no live state, receiver or geometry assumption. -/
theorem raw_fan_station_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (col : Fin root.fanWord.bits.length)
    (source : r.source = .fanStation root col) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
    raw_fan_station_node T c hc a ha parent r registered root col source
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
end Tile.Construction.Passes.Fan.StationRegistration

#check @Tile.Construction.Passes.Fan.StationRegistration.raw_fan_station_node
#check @Tile.Construction.Passes.Fan.StationRegistration.raw_fan_station_admitted
#print axioms Tile.Construction.Passes.Fan.StationRegistration.raw_fan_station_node
#print axioms Tile.Construction.Passes.Fan.StationRegistration.raw_fan_station_admitted
