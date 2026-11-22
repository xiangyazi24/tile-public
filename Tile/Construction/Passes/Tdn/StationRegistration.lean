/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.StationRegistration
import Tile.Construction.Passes.Tdn.StripWriters
import Tile.Construction.Passes.Tdn.InternalStationReceiver
import Tile.Construction.Passes.Tdn.RouteReceiving
import Tile.Construction.Passes.Tdn.StationNoninitial

/-! Original TDN station source geometry and actual strict-past material.
Receiving ownership is not inferred from the local source check. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Tdn.StationRegistration
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
namespace SourceRoute
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC
    exitDir exitCell exitLab)
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)
open Tile.Simulation
open Tile.Construction.Passes.Tdn.StructJ (entsN allShapesN)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

private def previous (pred : Pt) (xs : List Ent) (i : Nat) : Pt :=
  match i with
  | 0 => pred
  | k+1 => ((xs[k]?).map Ent.c).getD pred

private theorem checked_at (p b final : Bool) (pred : Pt) (xs : List Ent)
    (checked : stationCk (Tile.Construction.Passes.Tdn.StructJ.par p) b final pred xs = true)
    (i : Nat) (en : Ent) (current : xs[i]? = some en) :
    (∃ next, xs[i+1]? = some next ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        next.ind.opposite next.c (inLab next) = true) ∨
    (xs[i+1]? = none ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        (exitDir final) (exitCell final) (exitLab final) = true) := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        simp only [stationCk,Bool.and_eq_true] at checked
        exact Or.inr ⟨rfl,checked.2⟩
      | succ i => simp at current
    | cons second rest =>
      simp only [stationCk,Bool.and_eq_true] at checked
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        exact Or.inl ⟨second,rfl,checked.1.2⟩
      | succ i =>
        have same : previous pred (first::second::rest) (i+1) =
            previous first.c (second::rest) i := by
          cases i with
          | zero => rfl
          | succ n =>
            have bound : n < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        simpa only [List.getElem?_cons_succ,same] using
          ih first.c checked.2 i current

private def offset (c : Nat) : Position 3 := pos (32*(c : Int)) 0 0
private def renderEntry (f : NativeFrame) (word : WordVersion)
    (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (en : Ent) : StringMove :=
  (Position.translate (offset col.val) (P en.c),
    Tile.Construction.Frames.Frozen.tile f.turn
      (Tile.Construction.Passes.Tdn.StationOrient.strTile jm p (word.bits[col.val]'col.isLt) en))

private theorem station_moves (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (f : Fin 4) :
    (SourcePiece.tdnStation word jm p col).moves f =
      (entsN p (word.bits[col.val]'col.isLt)).map (fun en =>
        (Position.translate (offset col.val) (P en.c),
          Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
              jm p (word.bits[col.val]'col.isLt) en))) := by
  simp only [SourcePiece.moves,shiftMoves,List.map_map,plainTile_eq]
  rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map]
  rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
  rfl

private theorem station_length (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) :
    (r.source.moves r.frame.turn).length = (entsN p (word.bits[col.val]'col.isLt)).length := by
  rw [source,station_moves,List.length_map]

private theorem station_move (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) :
    r.localMove = renderEntry r.frame word jm p col
      ((entsN p (word.bits[col.val]'col.isLt))[r.index.val]'(lt_of_lt_of_eq r.index.isLt
        (station_length word jm p col r source))) := by
  unfold Occurrence.localMove
  simp only [source,station_moves,List.getElem_map]
  rfl

/-- Read the original previous tile with an independent natural index.
The explicit source bound avoids rewriting the type of a retained Fin. -/
private theorem previous_source (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col)
    (k : Nat) (hk : k < (r.source.moves r.frame.turn).length) (nonzero : k ≠ 0) :
    ((r.source.moves r.frame.turn)[k-1]'(by omega)).1 = Position.translate (offset col.val)
      (P (previous Tile.Construction.Passes.Lift.Lift1J.parentC
          (entsN p (word.bits[col.val]'col.isLt)) k)) := by
  have bound : k-1 < (entsN p (word.bits[col.val]'col.isLt)).length := by
    have eq := station_length word jm p col r source
    omega
  have moves : r.source.moves r.frame.turn =
      (entsN p (word.bits[col.val]'col.isLt)).map (fun en =>
        (Position.translate (offset col.val) (P en.c),Tile.Construction.Frames.Frozen.tile
            r.frame.turn
          (Tile.Construction.Passes.Tdn.StationOrient.strTile jm p (word.bits[col.val]'col.isLt)
              en))) :=
    source ▸ station_moves word jm p col r.frame.turn
  have oldBound : k-1 < (r.source.moves r.frame.turn).length := by omega
  have mapped := congrArg (fun ys : List StringMove => ys[k-1]?) moves
  simp only [List.getElem?_map,List.getElem?_eq_getElem oldBound,
    List.getElem?_eq_getElem bound,Option.map_some,Option.some.injEq] at mapped
  rw [mapped]
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have kb : k < (entsN p (word.bits[col.val]'col.isLt)).length := by omega
    simp only [previous,Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem kb]
    rfl

private theorem predecessor (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) :
    r.predecessorLocal = Position.translate (offset col.val)
      (P (previous Tile.Construction.Passes.Lift.Lift1J.parentC
          (entsN p (word.bits[col.val]'col.isLt)) r.index.val)) := by
  unfold Occurrence.predecessorLocal
  split
  next zero =>
    simp only [zero,previous,source,SourcePiece.producer]
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  next nonzero =>
    exact previous_source word jm p col r source r.index.val r.index.isLt nonzero

private theorem choice_none (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) : r.choice = none := by
  have h := r.choice_eq
  have zero : r.source.choiceReached r.index.val = false := by
    generalize r.index.val = k
    rw [source]
    rfl
  rw [zero] at h
  cases chosen : r.choice with
  | none => rfl
  | some v => rw [chosen] at h; cases h

private theorem serial_target (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (ref : EntryRef)
    (more : r.index.val+1 < (r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (r.source.moves r.frame.turn)[r.index.val+1] := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
      ⟨r.index.val+1,more⟩,none,
    by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · unfold ChoiceStep
    rw [choice_none word jm p col r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1 = 0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1) = _
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl

private theorem head_entry (p b : Bool) :
    ∃ en, (entsN p b).head? = some en ∧ en.c = (-1,1,1) ∧
      en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu ∧ en.ind = zm := by
  obtain ⟨en,hh,hc,ht⟩ := (allShapesN p b).head
  refine ⟨en,hh,hc,ht,?_⟩
  cases station : Tile.Construction.Passes.Tdn.StructJ.stationN p b with
  | nil => simp [Tile.Construction.Passes.Tdn.StructJ.entsN,station,
              Tile.Construction.Passes.Lift.Lift1J.annotate] at hh
  | cons m rest =>
    simp only [Tile.Construction.Passes.Tdn.StructJ.entsN,station,
        Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,
      Option.some.injEq] at hh
    subst en
    change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3 m.1)
        Tile.Construction.Passes.Lift.Lift1J.parentC = zm
    change Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = (-1,1,1) at hc
    rw [hc]
    rfl

private theorem station_head (f : NativeFrame) (word : WordVersion)
    (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) :
    ((SourcePiece.tdnStation word jm p col).moves f.turn).head? = some
      (Position.translate (offset col.val) (pos (-1) 1 1),
          Tile.Construction.Frames.Frozen.tile f.turn
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
            jm p false)
          (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  rw [station_moves,List.head?_map]
  obtain ⟨en,hh,hc,ht,hi⟩ := head_entry p (word.bits[col.val]'col.isLt)
  rw [hh]
  have reader : Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Tdn.StructJ.spellN jm p (word.bits[col.val]'col.isLt))
      (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu) =
      Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN jm p
          false) (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu) := by
    funext d
    rcases d with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;> rfl
  simp only [Option.map_some,hc,Tile.Construction.Passes.Tdn.StationOrient.strTile,ht,reader]
  rfl

private theorem station_last (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.localMove = (Position.translate (offset col.val) (pos 31 1 0),
      Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdn.GuideFork.forkTile jm p)) := by
  have endpoint : ((r.source.moves r.frame.turn)).getLast? = some
      (Position.translate (offset col.val) (pos 31 1 0),
        Tile.Construction.Frames.Frozen.tile r.frame.turn
            (Tile.Construction.Passes.Tdn.GuideFork.forkTile jm p)) := by
    rw [source]
    simp only [SourcePiece.moves,shiftMoves,List.getLast?_map]
    rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_last]
    simp only [plainTile_eq]
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt,Option.some.injEq] at endpoint
  exact endpoint

private theorem next_target (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (more : col.val+1 < word.bits.length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove =
        (Position.translate (offset col.val) (pos 31 1 1),
            Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
              jm p false)
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  let next : Fin word.bits.length := ⟨col.val+1,more⟩
  have nonempty : 0 < ((SourcePiece.tdnStation word jm p next).moves r.frame.turn).length := by
    have h := station_head r.frame word jm p next
    cases xs : ((SourcePiece.tdnStation word jm p next).moves r.frame.turn) with
    | nil => simp [xs] at h
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,.tdnStation word jm p next,r.frame,by trivial,
    by simpa only [source,SourcePiece.context] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.tdnNext word jm p col next rfl) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word jm p col r source).symm),rfl,rfl,
        rfl,
    rfl,?_,?_⟩
  · rw [station_last word jm p col r source last]
    change Position.translate (columnOrigin word.bits.length next.val) (pos (-1) 1 0) = _
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl next.isLt]
    funext axis
    fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
  · have first := station_head r.frame word jm p next
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    change ((SourcePiece.tdnStation word jm p next).moves r.frame.turn)[0] = _
    rw [first]
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
    · rfl

private theorem reset_target (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (terminal : col.val+1 = word.bits.length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove =
        (Position.translate (offset col.val) (pos 31 2 0),
            Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdn.RouteOrient.rTile jm p
              (Tile.Construction.Passes.Tdn.RouteJ.headE
              Tile.Construction.Passes.Tdn.RouteJ.eT))) := by
  let piece := SourcePiece.tdnRoute word jm p
  have first : (piece.moves r.frame.turn).head? = some
      (Position.translate (offset col.val) (pos 31 2 0),
          Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdn.RouteOrient.rTile jm p
            (Tile.Construction.Passes.Tdn.RouteJ.headE
            Tile.Construction.Passes.Tdn.RouteJ.eT))) := by
    simp only [piece,SourcePiece.moves,List.head?_map]
    rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head]
    simp only [Option.map_some,Tile.Construction.Passes.Tdn.RouteOrient.rTile,plainTile_eq]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,
                          Tile.Construction.Passes.Out.BtermLiftJ.P,offset,Position.translate,
                          pos] <;> omega
    · rfl
  have nonempty : 0 < (piece.moves r.frame.turn).length := by
    cases xs : piece.moves r.frame.turn with
    | nil => simp [xs] at first
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,piece,r.frame,by trivial,
    by simpa only [source,SourcePiece.context,piece] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.tdnReset word jm p col terminal) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word jm p col r source).symm),rfl,rfl,
        rfl,
    rfl,?_,?_⟩
  · rw [station_last word jm p col r source last]
    change Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 0) = _
    have eq : word.bits.length-1=col.val := by omega
    rw [eq,columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  · change (piece.moves r.frame.turn)[0] = _
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    exact first


variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

private theorem guard_blocked (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (q : Pt)
    (member : q ∈ [readGuardC (word.bits[col.val]'col.isLt),
      exitGuardC (decide (col.val+1 = word.bits.length))]) :
    r.frame.place (Position.translate (offset col.val) (P q)) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp only [stage,source,SourcePiece.context,Option.elim_some,needs]
  have read : (⟨.read col.val (word.bits[col.val]'col.isLt),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits[col.val]'col.isLt)))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  have stop : (⟨.exit col.val (decide (col.val+1 = word.bits.length)),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (col.val+1 = word.bits.length))))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · refine List.mem_map.mpr ⟨_,read,?_⟩
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    cases word.bits[col.val] <;> rfl
  · refine List.mem_map.mpr ⟨_,stop,?_⟩
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    cases decide (col.val+1 = word.bits.length) <;> rfl



/-- The original raw child selects the checked forward station step.
Both strict predecessor and real read/exit blockers are supplied from the
actual source; no station receiver ownership is assumed. -/
theorem raw_station_query (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c=N) (a : history.NonseedOccurrence)
    (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (source : r.source=.tdnStation word jm p col) :
    let b := word.bits[col.val]'col.isLt
    let final := decide (col.val+1=word.bits.length)
    ∃ en∈entsN p b,r.localMove=renderEntry r.frame word jm p col en ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      ((∃ next∈entsN p b,(entsN p b)[r.index.val+1]?=some next ∧
          (history.placement c).position=r.frame.place
            (Position.translate (offset col.val) (P next.c)) ∧
          (history.placement c).tile (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn
              next.ind)=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.StructJ.spellN jm p b (inLab next)))) ∨
        (r.index.val+1=(r.source.moves r.frame.turn).length ∧
          (history.placement c).position=r.frame.place
            (Position.translate (offset col.val) (P (exitCell final))) ∧
          (history.placement c).tile
            (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn
                (exitDir final).opposite)=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.StructJ.spellN jm p b (exitLab final))))) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let b := word.bits[col.val]'col.isLt
  let xs := entsN p b
  have bound : r.index.val < xs.length := lt_of_lt_of_eq r.index.isLt
      (station_length word jm p col r source)
  let en := xs[r.index.val]'bound
  have member : en ∈ entsN p b := List.getElem_mem bound
  have move : r.localMove = renderEntry r.frame word jm p col en :=
      station_move word jm p col r source
  have tile : r.tile = Tile.Construction.Frames.Frozen.tile r.frame.turn
      (Tile.Construction.Passes.Tdn.StationOrient.strTile jm p b en) := congrArg Prod.snd move
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d = e :=
      Equiv.apply_symm_apply _ _
  have direction : r.frame.direction d = e := by exact de
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have placed : (history.placement c).position = r.frame.place
      (Position.translate (offset col.val) (nbr (P en.c) d)) := by
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [move,←direction]
    change nbr (r.frame.place (Position.translate (offset col.val) (P en.c)))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,route_nbr_translate]
  have selected := checked_at p b (decide (col.val+1=word.bits.length))
      Tile.Construction.Passes.Lift.Lift1J.parentC xs
    ((allShapesN p b).ck _) r.index.val en (List.getElem?_eq_getElem bound)
  have choose (out : Direction 3) (nextC : Pt) (lab : LL)
      (checked : stepOK [readGuardC b,exitGuardC (decide (col.val+1=word.bits.length))]
        (previous Tile.Construction.Passes.Lift.Lift1J.parentC xs r.index.val) en out nextC lab =
            true) :
      d = out ∧ mv en.c out = nextC ∧ en.t out = some lab := by
    simp only [stepOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨nextCell,parentFace⟩,notInput⟩,all⟩ := checked
    have alternatives := all d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,ne_eq,
      Option.isNone_iff_eq_none,List.contains_cons,List.contains_nil,Bool.or_false] at alternatives
    refine ⟨?_,nextCell,parentFace⟩
    rcases alternatives with ((forward | ⟨input,back⟩) | ⟨notInput,blank⟩) | guarded
    · exact forward
    · apply False.elim
      apply fresh
      have same : (history.placement c).position = r.predecessorPosition := by
        rw [placed,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,back]
        change _ = r.frame.place r.predecessorLocal
        rw [predecessor word jm p col r source]
      rw [same]
      exact List.mem_cons_self
    · obtain ⟨label,parentFace,_⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _
        positive
      rw [tile,←de,Tile.Construction.Frames.Frozen.tile_apply] at parentFace
      simp only [Tile.Construction.Passes.Tdn.StationOrient.strTile,
          Tile.Construction.Passes.Lift.Lift1J.relabel,
        Equiv.symm_apply_apply,blank,Option.map_none] at parentFace
      cases parentFace
    · apply False.elim
      apply fresh
      rw [placed,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      apply guard_blocked word jm p col r source
      simpa only [b,List.mem_cons,List.not_mem_nil,or_false] using guarded
  have receiving (out : Direction 3) (lab : LL) (forward : d=out)
      (face : en.t out = some lab) :
      (history.placement c).tile (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn
          out.opposite) =
        some (Tile.Construction.Frames.Frozen.label r.frame.turn
            (Tile.Construction.Passes.Tdn.StructJ.spellN jm p b lab)) := by
    obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _
        _ _ positive
    rw [tile,←de,forward,Tile.Construction.Frames.Frozen.tile_apply] at parentFace
    simp only [Tile.Construction.Passes.Tdn.StationOrient.strTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,
      Equiv.symm_apply_apply,face,Option.map_some] at parentFace
    have labels := Option.some.inj parentFace
    rw [←labels] at childFace
    change (history.placement c).tile
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out.opposite) = _
    rw [Tile.Construction.Family.OwnedFrame.turnJ_opp,←forward,de]
    exact childFace

  refine ⟨en,member,move,stock,?_⟩
  rcases selected with ⟨next,get,checked⟩ | ⟨get,checked⟩
  · obtain ⟨forward,cell,face⟩ := choose next.ind.opposite next.c (inLab next) checked
    have required := receiving _ _ forward face
    rw [Direction.opposite_opposite] at required
    refine Or.inl ⟨next,List.mem_of_getElem? get,get,?_,required⟩
    rw [placed,forward,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,cell]
  · obtain ⟨forward,cell,face⟩ := choose (exitDir (decide (col.val+1=word.bits.length)))
      (exitCell (decide (col.val+1=word.bits.length)))
      (exitLab (decide (col.val+1=word.bits.length))) checked
    have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
      have lower := List.getElem?_eq_none_iff.mp get
      have upper := r.index.isLt
      have length := station_length word jm p col r source
      change (entsN p (word.bits[col.val]'col.isLt)).length ≤ r.index.val+1 at lower
      omega
    refine Or.inr ⟨last,?_,receiving _ _ forward face⟩
    rw [placed,forward,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,cell]

end
end SourceRoute
end Tile.Construction.Passes.Tdn.StationRegistration

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.checked_at
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.checked_at

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.station_moves
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.station_moves

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.predecessor
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.predecessor

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.serial_target
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.serial_target

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.next_target
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.next_target

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.reset_target
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.reset_target

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.guard_blocked
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.guard_blocked

#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_station_query
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_station_query


namespace Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm)
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab exitDir exitCell exitLab)
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

private theorem tag_lo3_source (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL)
    (same : Tile.Construction.Passes.Tdn.StructJ.tag j p b l = .rdr j p (.lo false 3)) :
    ∃ q, l = .lo q 3 := by
  cases l with
  | lo q n =>
    have level : n=3 := by simpa [Tile.Construction.Passes.Tdn.StructJ.tag] using same
    subst n
    exact ⟨q,rfl⟩
  | _ => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at same

private theorem internal_next_query (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (i : Nat) (next : Ent) (get : (Tile.Construction.Passes.Tdn.StructJ.entsN p b)[i+1]?=some
        next) :
    Tile.Construction.Passes.Tdn.StructJ.spellN j p b (inLab next) ≠
        Tile.Construction.Passes.Tdn.Core.lo j p 3 := by
  intro same
  have member := List.mem_of_getElem? get
  have labels : Tile.Construction.Passes.Tdn.StructJ.spellG
      (Tile.Construction.Passes.Tdn.StructJ.tag j p b (inLab next)) =
      Tile.Construction.Passes.Tdn.StructJ.spellG (.rdr j p (.lo false 3)) := by
    rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag]
    exact same
  have tagged := Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _
    (NativeReceiver.input_canon j p b next member) rfl labels
  obtain ⟨q,input⟩ := tag_lo3_source j p b (inLab next) tagged
  exact Tile.Construction.Passes.Tdn.StationNoninitial.station_noninitial_ne_lo3 p b (i+1)
    (by omega) next get q input

private theorem place_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b equal
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel equal

private theorem input_of_neighbor (r : Occurrence) (e : Direction 3)
    (edge : nbr r.position e=r.predecessorPosition) : r.inputFace=e := by
  let d := (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have dir : r.frame.direction d=e := by
    change (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn)
        ((Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have native : nbr r.localMove.1 d=r.predecessorLocal := by
    apply place_injective r.frame
    rw [←Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [dir]
    exact edge
  change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=e
  rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ native]
  exact dir

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- All original station cells and columns select their exact original child.
The internal, next-column LO3 and final reset receivers are derived from the
same complete physical stock, with no caller-owned receiver premise. -/
theorem raw_tdn_station_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c=N) (a : history.NonseedOccurrence)
    (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (source : r.source=.tdnStation word jm p col) :
    ∃ after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨en,member,move,stock,selected⟩ :=
    raw_station_query T c hc a ha parent r registered word jm p col source
  let b := word.bits[col.val]'col.isLt
  have target : ∃ after : Occurrence, SourceGraph r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      (history.placement c).position=after.position ∧ (history.placement c).tile=after.tile := by
    rcases selected with ⟨next,nextMember,get,position,required⟩ | ⟨last,position,required⟩
    · have whole := NativeReceiver.star_station_internal jm p b next nextMember
        (internal_next_query jm p b r.index.val next get) r.frame.turn
        (history.placement c).tile stock required
      obtain ⟨nextBound,nextEq⟩ := List.getElem?_eq_some_iff.mp get
      have more : r.index.val+1 < (r.source.moves r.frame.turn).length :=
        lt_of_lt_of_eq nextBound (station_length word jm p col r source).symm
      obtain ⟨after,graph,ref,parentEq,none,frame,pred,afterMove⟩ :=
        serial_target word jm p col r source (.birth (history.rank c)) more
      have rendered : after.localMove=renderEntry r.frame word jm p col next := by
        have moves : r.source.moves r.frame.turn =
            (Tile.Construction.Passes.Tdn.StructJ.entsN p b).map
                (fun entry => renderEntry r.frame word jm p col entry) := by
          rw [source,station_moves]
          rfl
        have lookup : (r.source.moves r.frame.turn)[r.index.val+1]? =
            some (renderEntry r.frame word jm p col next) := by
          have mapped (i : Nat) (entry : (Tile.Construction.Passes.Tdn.StructJ.entsN p b)[i]?=some
              next) :
              ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).map
                (fun item => renderEntry r.frame word jm p col item))[i]? =
                some (renderEntry r.frame word jm p col next) := by
            rw [List.getElem?_map,entry]
            rfl
          exact (congrArg (fun xs : List StringMove => xs[r.index.val+1]?) moves).trans
            (mapped (r.index.val+1) get)
        exact afterMove.trans (Option.some.inj ((List.getElem?_eq_getElem more).symm.trans lookup))
      refine ⟨after,graph,ref,parentEq,none,frame,pred,?_,?_⟩
      · change _=after.frame.place after.localMove.1
        rw [frame,rendered]
        exact position
      · change _=after.localMove.2
        rw [rendered]
        exact whole
    · by_cases terminal : col.val+1=word.bits.length
      · simp only [terminal,decide_true,exitDir,exitCell,exitLab,ite_true] at position required
        let first := Tile.Construction.Passes.Tdn.RouteJ.headE
                    Tile.Construction.Passes.Tdn.RouteJ.eT
        have firstMember : first ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE := by
          simp only [Tile.Construction.Passes.Tdn.RouteReceiving.actualE,List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl
            (List.mem_of_head? (show Tile.Construction.Passes.Tdn.RouteJ.eT.head?=some first
                from rfl)))))
        have receives : (history.placement c).tile
            (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn first.ind)=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.RouteJ.spellT jm p
                (Tile.Construction.Passes.Tdn.RouteJ.inLabR first))) := by
          exact required
        have whole := Tile.Construction.Passes.Tdn.RouteReceiving.star_route jm p first firstMember
          r.frame.turn (history.placement c).tile stock receives
        obtain ⟨after,graph,ref,parentEq,none,frame,pred,afterMove⟩ :=
          reset_target word jm p col r source (.birth (history.rank c)) last terminal
        refine ⟨after,graph,ref,parentEq,none,frame,pred,?_,?_⟩
        · change _=after.frame.place after.localMove.1
          rw [frame,afterMove]
          exact position
        · change _=after.localMove.2
          rw [afterMove]
          exact whole
      · simp only [terminal,decide_false,exitDir,exitCell,exitLab,
          Bool.false_eq_true,ite_false] at position required
        have receives : (history.placement c).tile zm=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.Core.lo jm p 3)) := by
          have vertical : Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn zm=zm := by
            generalize r.frame.turn=f
            fin_cases f <;> rfl
          change (history.placement c).tile (Tile.Construction.Travel.TrvStationOrient.rot
              r.frame.turn zm)=
            some (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.Core.lo jm p 3)) at required
          rw [vertical] at required
          exact required
        have whole := Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3 jm p r.frame.turn
          (history.placement c).tile stock receives
        have more : col.val+1<word.bits.length := by have bound:=col.isLt; omega
        obtain ⟨after,graph,ref,parentEq,none,frame,pred,afterMove⟩ :=
          next_target word jm p col r source (.birth (history.rank c)) last more
        have lu : Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Tdn.StructJ.spellN jm p false)
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL
                false .lu)=Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 jm p := by
          funext d
          rcases d with ⟨axis,sign⟩
          fin_cases axis <;> cases sign <;> rfl
        refine ⟨after,graph,ref,parentEq,none,frame,pred,?_,?_⟩
        · change _=after.frame.place after.localMove.1
          rw [frame,afterMove]
          exact position
        · change _=after.localMove.2
          rw [afterMove,lu]
          exact whole
  obtain ⟨after,graph,ref,parentEq,none,frame,pred,position,tile⟩ := target
  obtain ⟨placed,_,positive,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha
      parent
  rw [registered] at placed positive
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at placed
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have incoming : after.inputFace=e.opposite := by
    apply input_of_neighbor
    rw [predecessor,←position,placed,nbr_nbr_opposite]
  have successor : SourceSuccessor r after := by
    refine ⟨graph,parentEq,predecessor.symm,?_,?_⟩
    · rw [incoming,←position,placed,nbr_nbr_opposite]
    · obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces
        _ _ _ positive
      refine ⟨label,?_,?_⟩
      · rw [incoming,←tile]
        exact childFace
      · rw [incoming,Direction.opposite_opposite]
        exact parentFace
  exact ⟨after,successor,ref,parentEq,none,Prod.ext position tile⟩

/-- Complete original TDN station registration from the actual raw parent,
strict earlier Tower and original source word, pass, parity and column. -/
theorem raw_tdn_station_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (source : r.source=.tdnStation word jm p col) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,ref,parentEq,none,node⟩ :=
    raw_tdn_station_node T c hc a ha parent r registered word jm p col source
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
end
end Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute
#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_tdn_station_node
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_tdn_station_node
#check @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_tdn_station_admitted
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_tdn_station_admitted
