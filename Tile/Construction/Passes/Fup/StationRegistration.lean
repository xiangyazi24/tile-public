/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fup.Registration
import Tile.Construction.Select.PhaseZeroReturnCover

/-! Complete original FUP station-parent registration for all nine passes,
all actual word columns and all local ordinals. The original checked station
stationRoute supplies a full receiver; actual earlier Tower material supplies its
read/exit blockers. Counterfactual finality is used only to identify the
immutable station endpoint, never as an extra physical occupied guard.
Source paper: the source analysis-1029e3da, original pin 48506c2f. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StationRegistration.Route

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section
variable {code : CanonicalTargetCode 2}

/-- The two original station exit cells have exactly these common neighbours.
Only the six lattice directions are split; source parameters stay symbolic. -/
theorem station_exit_neighbours (q : Cell) (dn dr : Direction 3)
    (hn : nbr (cellPos q) dn = cellPos ((31 : ℤ), (1 : ℤ), (1 : ℤ)))
    (hr : nbr (cellPos q) dr = cellPos ((31 : ℤ), (2 : ℤ), (0 : ℤ))) :
    q = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨
      q = ((31 : ℤ), (2 : ℤ), (1 : ℤ)) := by
  have hn0 := congrFun hn (0 : Fin 3)
  have hn1 := congrFun hn (1 : Fin 3)
  have hn2 := congrFun hn (2 : Fin 3)
  have hr0 := congrFun hr (0 : Fin 3)
  have hr1 := congrFun hr (1 : Fin 3)
  have hr2 := congrFun hr (2 : Fin 3)
  rcases q with ⟨x,y,z⟩
  rcases dn with ⟨an,sn⟩
  rcases dr with ⟨ar,sr⟩
  fin_cases an <;> cases sn <;> fin_cases ar <;> cases sr <;>
    simp [nbr, Position.translate_apply, Direction.step, AxisSign.coefficient,
      cellPos, Tile.Construction.Passes.Fup.PieceGenerated.pos, Prod.mk.injEq] at * <;> omega

/-- Last-entry position is derived from both original checked routes and
the checked station hi-face predicate. Membership of a fork alone is not
used as a last-entry assertion. -/
theorem station_terminal_cell {code : CanonicalTargetCode 2} (j : Fin 9) (p b : Bool)
    (i : Nat) (hi : i < (Tile.Construction.Passes.Fup.Tables.stationTable j p b).length)
    (last : i+1 = (Tile.Construction.Passes.Fup.Tables.stationTable j p b).length) :
    ((Tile.Construction.Passes.Fup.Tables.stationTable j p b)[i]'hi).cell =
      ((31 : ℤ), (1 : ℤ), (0 : ℤ)) := by
  let es := Tile.Construction.Passes.Fup.Tables.stationTable j p b
  change i < es.length at hi
  change i+1 = es.length at last
  have hn : i+1 < (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p false]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hr : i+1 < (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p true]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  obtain ⟨pastN,dn,stepN,_⟩ :=
    Tile.Construction.Passes.Fup.Registration.checked_step (code := code) i
      [Tile.Construction.Passes.Fup.Fup.readGuardCell b,
          Tile.Construction.Passes.Fup.Fup.exitGuardCell false, (-1,1,0)]
      (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p false])
      (Tile.Construction.Passes.Fup.All.stationTable_route j p b false) hn
  obtain ⟨pastR,dr,stepR,_⟩ :=
    Tile.Construction.Passes.Fup.Registration.checked_step (code := code) i
      [Tile.Construction.Passes.Fup.Fup.readGuardCell b,
          Tile.Construction.Passes.Fup.Fup.exitGuardCell true, (-1,1,0)]
      (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p true])
      (Tile.Construction.Passes.Fup.All.stationTable_route j p b true) hr
  have endN : (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p false])[i+1]'hn =
      Tile.Construction.Passes.Fup.Tables.exitTable j p false := by
    rw [List.getElem_append_right (by omega)]
    simp [last, es]
  have endR : (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p true])[i+1]'hr =
      Tile.Construction.Passes.Fup.Tables.exitTable j p true := by
    rw [List.getElem_append_right (by omega)]
    simp [last, es]
  rw [List.getElem_append_left hi, endN] at stepN
  rw [List.getElem_append_left hi, endR] at stepR
  have adjN : nbr (cellPos (es[i]'hi).cell) dn = cellPos ((31 : ℤ),1,1) := stepN.1
  have adjR : nbr (cellPos (es[i]'hi).cell) dr = cellPos ((31 : ℤ),2,0) := stepR.1
  rcases station_exit_neighbours _ dn dr adjN adjR with fork | bad
  · exact fork
  · have hiFace := Tile.Construction.Passes.Fup.Tables.stationTable_hi_face j p b
      (es[i]'hi) (List.getElem_mem hi) (by rw [bad])
    rw [bad] at hiFace
    norm_num at hiFace

private theorem head_mem {α : Type} {l : List α} {a : α}
    (head : l.head? = some a) : a ∈ l := by
  cases l <;> simp_all

/-- Both appended exit tiles are owned by original source pieces. The
nonfinal exit is a station head; the final exit is a reset-prefix head. -/
theorem station_exit_owned (j : Fin 9) (p final : Bool) :
    (decodeEntry (Tile.Construction.Passes.Fup.Tables.exitTable j p final)).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  cases final
  · have head := Tile.Construction.Passes.Fup.Tables.stationTable_head j p false
    have member : ((-1 : ℤ),1,1,Tile.Construction.Passes.Fup.Tables.launchRow j p) ∈
        Tile.Construction.Passes.Fup.Tables.stationTable j p false := by
      exact head_mem head
    simpa only [Tile.Construction.Passes.Fup.Tables.exitTable,Bool.false_eq_true,if_false,
        decodeEntry,Entry.row] using
      Tile.Construction.Passes.Fup.PieceOwned.station_owned j p false _ member
  · have head := Tile.Construction.Passes.Fup.RouteTables.prefixTable_head j p
    have member : ((31 : ℤ),2,0,Tile.Construction.Passes.Fup.Tables.resetRow j p) ∈
        Tile.Construction.Passes.Fup.RouteTables.prefixTable j p := by
      exact head_mem head
    exact Tile.Construction.Passes.Fup.PieceOwned.prefix_owned j p _ member

def entries (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : List Entry :=
  Tile.Construction.Passes.Fup.Tables.stationTable pass (root.fupParity pass)
    ((root.fupWord pass).bits[column.val]'column.isLt)

def offset (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : Position 3 :=
  stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
    (root.fupWord pass).bits.length column.val

def finality (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : Bool :=
  decide (column.val+1 = (root.fupWord pass).bits.length)

def exit (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : Entry :=
  Tile.Construction.Passes.Fup.Tables.exitTable pass (root.fupParity pass)
      (finality root pass column)

abbrev stationRoute (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : List Entry :=
  entries root pass column ++ [exit root pass column]

def blockers (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : List Cell :=
  [Tile.Construction.Passes.Fup.Fup.readGuardCell ((root.fupWord
      pass).bits[column.val]'column.isLt),
   Tile.Construction.Passes.Fup.Fup.exitGuardCell (finality root pass column), (-1,1,0)]

def move (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (entry : Entry) : StringMove :=
  (Position.translate (offset root pass column) (decodeEntry entry).1,
   Dispatch.fupTile root.side (decodeEntry entry).2)

theorem source_moves (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupStation root pass column).moves =
      (entries root pass column).map (move root pass column) := by
  simp only [Dispatch.SourcePiece.moves, Dispatch.fupMoves, entries, move, offset,
    List.map_inj_left, implies_true]

theorem source_length (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupStation root pass column).moves.length =
      (entries root pass column).length := by
  rw [source_moves, List.length_map]

theorem source_get (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (Dispatch.SourcePiece.fupStation root pass column).moves.length) :
    (Dispatch.SourcePiece.fupStation root pass column).moves[i]'hi =
      move root pass column ((entries root pass column)[i]'(by
        rwa [← source_length root pass column])) := by
  simp only [source_moves, List.getElem_map]

theorem offset_eq (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    offset root pass column = Tile.Checker.TreeStock.pos (32 * (column.val : ℤ)) 0 0 :=
  Tile.Construction.Passes.Fup.Links.fupStationOrigin (root.fupParity pass) column.isLt

theorem route_bound (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (entries root pass column).length) :
    i+1 < (stationRoute root pass column).length := by
  simp only [stationRoute, List.length_append, List.length_singleton]
  omega

theorem route_check (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    rawRouteCheck (blockers root pass column) (stationRoute root pass column) = true :=
  Tile.Construction.Passes.Fup.All.stationTable_route pass (root.fupParity pass)
    ((root.fupWord pass).bits[column.val]'column.isLt) (finality root pass column)

theorem route_next_owned (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (entries root pass column).length) :
    (decodeEntry ((stationRoute root pass column)[i+1]'(route_bound root pass column i hi))).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  by_cases hn : i+1 < (entries root pass column).length
  · dsimp only [stationRoute]
    rw [List.getElem_append_left hn]
    exact Tile.Construction.Passes.Fup.PieceOwned.station_owned pass (root.fupParity pass)
      ((root.fupWord pass).bits[column.val]'column.isLt) _ (List.getElem_mem hn)
  · have last : i+1 = (entries root pass column).length := by omega
    dsimp only [stationRoute]
    rw [List.getElem_append_right (by omega)]
    have sub : i+1 - (entries root pass column).length = 0 := by omega
    simp only [sub, List.getElem_cons_zero]
    exact station_exit_owned pass (root.fupParity pass) (finality root pass column)

theorem route_step {code : CanonicalTargetCode 2} (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (entries root pass column).length) :
    ∃ (past : Finset (Position 3)) (out : Direction 3),
      LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex past
        ⟨decodeEntry ((entries root pass column)[i]'hi), out,
         decodeEntry ((stationRoute root pass column)[i+1]'(route_bound root pass column i hi))⟩ ∧
      ∀ q ∈ past, q ∈ (blockers root pass column).map cellPos ∨
        q ∈ ((entries root pass column).take i).map (fun e => cellPos e.cell) := by
  obtain ⟨past,out,step,origin⟩ :=
    Tile.Construction.Passes.Fup.Registration.checked_step (code := code) i
      (blockers root pass column) (stationRoute root pass column)
      (route_check root pass column) (route_bound root pass column i hi)
  dsimp only [stationRoute] at step
  rw [List.getElem_append_left hi] at step
  refine ⟨past,out,step,?_⟩
  intro q hq
  rcases origin q hq with fixed | prior
  · exact Or.inl fixed
  · exact Or.inr (by
      simpa only [stationRoute, List.take_append_of_le_length (Nat.le_of_lt hi)] using prior)

theorem prior_map (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat) (frame : NativeFrame) :
    ((Dispatch.SourcePiece.fupStation root pass column).moves.take i).map
        (fun m => frame.place m.1) =
      ((entries root pass column).take i).map
        (fun e => frame.place (Position.translate (offset root pass column) (cellPos e.cell))) := by
  rw [source_moves]
  simp only [← List.map_take, List.map_map, Function.comp_def]
  rfl

private theorem length_pos_of_head {α : Type} {l : List α} {a : α}
    (head : l.head? = some a) : 0 < l.length := by
  cases l <;> simp_all

private theorem zero_of_head {α : Type} {l : List α} {a : α}
    (head : l.head? = some a) (h : 0 < l.length) : l[0]'h = a := by
  cases l <;> simp_all

theorem next_column_head (root : Dispatch.Root) (pass : Fin 9)
    (column next : Fin (root.fupWord pass).bits.length)
    (successor : next.val = column.val+1) :
    (Dispatch.SourcePiece.fupStation root pass next).moves.head? =
      some (move root pass column (exit root pass column)) := by
  have nonfinal : finality root pass column = false := by
    simp only [finality, decide_eq_false_iff_not]
    have := next.isLt
    omega
  rw [source_moves, List.head?_map]
  change Option.map (move root pass next)
      ((Tile.Construction.Passes.Fup.Tables.stationTable pass (root.fupParity pass)
        ((root.fupWord pass).bits[next.val]'next.isLt)).head?) = _
  rw [Tile.Construction.Passes.Fup.Tables.stationTable_head]
  simp only [Option.map_some]
  apply congrArg some
  rw [exit, nonfinal]
  simp only [Tile.Construction.Passes.Fup.Tables.exitTable,Bool.false_eq_true,if_false]
  apply Prod.ext
  · simp only [move, offset_eq, decodeEntry, Entry.cell]
    funext a
    fin_cases a <;>
      simp [cellPos, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
          Position.translate_apply,
        successor] <;> push_cast <;> ring
  · rfl

theorem next_column_producer (root : Dispatch.Root) (pass : Fin 9)
    (column next : Fin (root.fupWord pass).bits.length)
    (successor : next.val = column.val+1) :
    (Dispatch.SourcePiece.fupStation root pass next).producer =
      Position.translate (offset root pass column) (cellPos ((31 : ℤ),1,0)) := by
  change Position.translate (offset root pass next) (Tile.Checker.TreeStock.pos (-1) 1 0) = _
  rw [offset_eq, offset_eq]
  funext a
  fin_cases a <;>
    simp [cellPos, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
        Position.translate_apply,
      successor] <;> push_cast <;> ring

theorem last_column_offset (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (last : column.val+1 = (root.fupWord pass).bits.length) :
    columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1) =
      offset root pass column := by
  have hc : (root.fupWord pass).bits.length-1 = column.val := by omega
  calc
    columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1) =
        columnOrigin (root.fupWord pass).bits.length column.val :=
      congrArg (columnOrigin (root.fupWord pass).bits.length) hc
    _ = offset root pass column :=
      (Tile.Construction.Passes.Fup.FanReadGeometry.fup_stationOrigin_eq_columnOrigin
        (root.fupParity pass) (root.fupWord pass).bits.length column.val).symm

theorem reset_head (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (last : column.val+1 = (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupPrefix root pass).moves.head? =
      some (move root pass column (exit root pass column)) := by
  have final : finality root pass column = true := by simp [finality, last]
  change (Dispatch.fupMoves root.side _ _).head? = _
  rw [Dispatch.fupMoves, List.head?_map, Tile.Construction.Passes.Fup.RouteTables.prefixTable_head]
  rw [last_column_offset root pass column last]
  simp only [Option.map_some]
  simpa only [exit, final, Tile.Construction.Passes.Fup.Tables.exitTable, move,ite_true]

theorem reset_producer (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (last : column.val+1 = (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupPrefix root pass).producer =
      Position.translate (offset root pass column) (cellPos ((31 : ℤ),1,0)) := by
  change Position.translate (columnOrigin _ _) (Tile.Checker.TreeStock.pos 31 1 0) = _
  simpa only [last_column_offset root pass column last,cellPos,
    Tile.Construction.Passes.Fup.PieceGenerated.pos,Tile.Checker.TreeStock.pos]

/-- Original source continuation at every local ordinal. No geometry,
next tile, selected row, output, or caller classification is assumed.
The exact next numeric entry remains tied to the actual original word. -/
theorem station_next {code : CanonicalTargetCode 2} (r : Dispatch.Occurrence) (newRef : EntryRef)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column) :
    ∃ (after : Dispatch.Occurrence),
      after.ref = newRef ∧ after.parent = r.ref ∧ after.choice = none ∧
      Dispatch.SourceGraph r after ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = move root pass column
        ((stationRoute root pass column)[r.index.val+1]'(route_bound root pass column r.index.val
          (by simpa only [← source_length root pass column, ← source] using r.index.isLt))) := by
  let ordinal : Nat := r.index.val
  have hi : ordinal < (entries root pass column).length := by
    simpa only [← source_length root pass column, ← source] using r.index.isLt
  have oldMove : r.localMove =
      move root pass column ((entries root pass column)[ordinal]'hi) := by
    have bound : ordinal < (Dispatch.SourcePiece.fupStation root pass column).moves.length := by
      simpa only [source] using r.index.isLt
    simpa only [Dispatch.Occurrence.localMove,source] using
      source_get root pass column ordinal bound
  have oldNone : r.choice = none := by
    have h := r.choice_eq
    have zero : r.source.choiceReached ordinal = false := by
      rw [source]
      rfl
    change r.choice.isSome = r.source.choiceReached ordinal at h
    rw [zero] at h
    cases choice : r.choice with
    | none => rfl
    | some ref => rw [choice] at h; cases h
  by_cases internal : ordinal+1 < (entries root pass column).length
  · have hn : ordinal+1 < r.source.moves.length := by
      rw [source, source_length]
      exact internal
    let after : Dispatch.Occurrence :=
      ⟨newRef,r.ref,r.source,⟨ordinal+1,hn⟩,none,by
        simp only [Option.isSome_none, source, Dispatch.SourcePiece.choiceReached]⟩
    refine ⟨after,rfl,rfl,rfl,?_,rfl,?_,?_⟩
    · apply Dispatch.SourceGraph.serial r after rfl rfl
      unfold Dispatch.ChoiceStep
      rw [oldNone]
      exact Or.inl rfl
    · change (if h : ordinal+1 = 0 then r.source.producer else
        (r.source.moves[ordinal+1-1]'(by omega)).1) = _
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl
    · have bound : ordinal+1 < (Dispatch.SourcePiece.fupStation root pass column).moves.length := by
        simpa only [source] using hn
      dsimp only [stationRoute]
      rw [List.getElem_append_left internal]
      simpa only [after,Dispatch.Occurrence.localMove,source] using
        source_get root pass column (ordinal+1) bound
  · have last : ordinal+1 = (entries root pass column).length := by omega
    have sourceLast : ordinal+1 = r.source.moves.length := by
      rw [source, source_length]
      exact last
    have oldCell := station_terminal_cell (code := code) pass (root.fupParity pass)
      ((root.fupWord pass).bits[column.val]'column.isLt) ordinal hi last
    change ((entries root pass column)[ordinal]'hi).cell = ((31 : Int),1,0) at oldCell
    have oldPosition : r.localMove.1 =
        Position.translate (offset root pass column) (cellPos ((31 : ℤ),1,0)) := by
      rw [oldMove]
      change Position.translate _ (cellPos _) = _
      rw [oldCell]
    have nextEntry : (stationRoute root pass column)[ordinal+1]'(route_bound root pass column _
        hi) =
        exit root pass column := by
      dsimp only [stationRoute]
      rw [List.getElem_append_right (by omega)]
      simp only [last, Nat.sub_self, List.getElem_cons_zero]
    by_cases lastColumn : column.val+1 = (root.fupWord pass).bits.length
    · let s : Dispatch.SourcePiece := .fupPrefix root pass
      have head : s.moves.head? = some (move root pass column (exit root pass column)) :=
        reset_head root pass column lastColumn
      have positive : 0 < s.moves.length := length_pos_of_head head
      let after : Dispatch.Occurrence :=
        ⟨newRef,r.ref,s,⟨0,positive⟩,none,rfl⟩
      refine ⟨after,rfl,rfl,rfl,?_,?_,?_,?_⟩
      · refine Dispatch.SourceGraph.join r after ?_ sourceLast rfl ?_
        · change Dispatch.PieceJoin r.source s
          rw [source]
          exact Dispatch.PieceJoin.fupReset root pass column lastColumn
        · simp only [Dispatch.JoinChoice, source, after, s]
      · change (root.fupFrame pass) = r.source.frame
        simp only [source, Dispatch.SourcePiece.frame]
      · change s.producer = r.localMove.1
        rw [oldPosition]
        exact reset_producer root pass column lastColumn
      · rw [nextEntry]
        exact zero_of_head head positive
    · have nextBound : column.val+1 < (root.fupWord pass).bits.length := by
        have := column.isLt
        omega
      let next : Fin (root.fupWord pass).bits.length := ⟨column.val+1,nextBound⟩
      let s : Dispatch.SourcePiece := .fupStation root pass next
      have head : s.moves.head? = some (move root pass column (exit root pass column)) :=
        next_column_head root pass column next rfl
      have positive : 0 < s.moves.length := length_pos_of_head head
      let after : Dispatch.Occurrence :=
        ⟨newRef,r.ref,s,⟨0,positive⟩,none,rfl⟩
      refine ⟨after,rfl,rfl,rfl,?_,?_,?_,?_⟩
      · refine Dispatch.SourceGraph.join r after ?_ sourceLast rfl ?_
        · change Dispatch.PieceJoin r.source s
          rw [source]
          exact Dispatch.PieceJoin.fupNext root pass column next rfl
        · simp only [Dispatch.JoinChoice, source, after, s]
      · change (root.fupFrame pass) = r.source.frame
        simp only [source, Dispatch.SourcePiece.frame]
      · change s.producer = r.localMove.1
        rw [oldPosition]
        exact next_column_producer root pass column next rfl
      · rw [nextEntry]
        exact zero_of_head head positive

end
end Tile.Construction.Passes.Fup.StationRegistration.Route

namespace Tile.Construction.Passes.Fup.StationRegistration.Material

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}
  {raw : RawSkeleton history} {N : Nat}

theorem station_stage (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column) :
    stage (AuthSource.dispatch r : AuthSource code hcode hseed) =
      some (.dispatch root (.fup pass)) := by
  simp only [stage, source]

theorem station_need_mem_Blk (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column)
    (need : Need)
    (member : need ∈ needs hcode hseed (.dispatch root (.fup pass))) :
    need.position ∈ (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  rw [station_stage root pass column r source]
  exact List.mem_map.mpr ⟨need, member, rfl⟩

theorem station_read_need (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (⟨.read column.val ((root.fupWord pass).bits.get column),
      (root.fupFrame pass).place
        (Position.translate (columnOrigin (root.fupWord pass).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord pass).bits.get
              column)))⟩ : Need) ∈
      needs hcode hseed (.dispatch root (.fup pass)) := by
  unfold needs strip
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨column, by simp, ?_⟩
  exact List.mem_cons.mpr (Or.inl rfl)

theorem station_exit_need (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (⟨.exit column.val (decide (column.val+1 = (root.fupWord pass).bits.length)),
      (root.fupFrame pass).place
        (Position.translate (columnOrigin (root.fupWord pass).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val+1 = (root.fupWord pass).bits.length))))⟩ : Need) ∈
      needs hcode hseed (.dispatch root (.fup pass)) := by
  unfold needs strip
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨column, by simp, ?_⟩
  exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl))

theorem station_read_guard_eq (bit : Bool) :
    cellPos (Tile.Construction.Passes.Fup.Fup.readGuardCell bit) =
      Tile.Construction.Passes.Delay.Driver.readGuard bit := by
  cases bit <;> funext axis <;> fin_cases axis <;> rfl

theorem station_exit_guard_eq (final : Bool) :
    cellPos (Tile.Construction.Passes.Fup.Fup.exitGuardCell final) =
      Tile.Construction.Passes.Delay.Driver.exitGuard final := by
  cases final <;> funext axis <;> fin_cases axis <;> rfl

theorem station_read_mem_Blk (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column) :
    (root.fupFrame pass).place
      (Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length column.val)
        (cellPos (Tile.Construction.Passes.Fup.Fup.readGuardCell
          ((root.fupWord pass).bits[column.val]'column.isLt)))) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  rw [Tile.Construction.Passes.Fup.FanReadGeometry.fup_stationOrigin_eq_columnOrigin,
    station_read_guard_eq]
  simpa only [List.get_eq_getElem] using
    station_need_mem_Blk root pass column r source _
      (station_read_need root pass column)

theorem station_exit_mem_Blk (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column) :
    (root.fupFrame pass).place
      (Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length column.val)
        (cellPos (Tile.Construction.Passes.Fup.Fup.exitGuardCell
          (decide (column.val+1 = (root.fupWord pass).bits.length))))) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  rw [Tile.Construction.Passes.Fup.FanReadGeometry.fup_stationOrigin_eq_columnOrigin,
    station_exit_guard_eq]
  exact station_need_mem_Blk root pass column r source _
    (station_exit_need root pass column)

theorem station_blocker_not_birth (T : Tower raw N)
    (c a : history.NonseedOccurrence) (ha : history.rank a < N)
    (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column)
    (q : Cell)
    (member : q ∈
      [Tile.Construction.Passes.Fup.Fup.readGuardCell ((root.fupWord
          pass).bits[column.val]'column.isLt),
       Tile.Construction.Passes.Fup.Fup.exitGuardCell (decide
           (column.val+1 = (root.fupWord pass).bits.length)),
       ((-1 : Int),1,0)]) :
    (root.fupFrame pass).place
      (Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length column.val)
        (cellPos q)) ≠ (history.placement c).position := by
  have fresh := Tile.Construction.Passes.Fup.Registration.registered_fresh T a c ha earlier
  rw [registered] at fresh
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · intro equal
    apply fresh
    rw [← equal]
    exact station_read_mem_Blk root pass column r source
  · intro equal
    apply fresh
    rw [← equal]
    exact station_exit_mem_Blk root pass column r source
  · have hsource : Tile.Construction.Passes.Fup.Registration.FupSource root r.source :=
      source ▸ Tile.Construction.Passes.Fup.Registration.FupSource.station pass column
    have h := Tile.Construction.Passes.Fup.Registration.producer_not_birth
      T c a ha earlier r registered root hsource
    simpa only [Dispatch.Occurrence.frame, source, Dispatch.SourcePiece.frame,
      Dispatch.SourcePiece.producer, cellPos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Checker.TreeStock.pos] using h


end
end Tile.Construction.Passes.Fup.StationRegistration.Material

namespace Tile.Construction.Passes.Fup.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.StationRegistration.Route
open Tile.Construction.Passes.Fup.StationRegistration.Material

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N tileRows

/-- Recover the source input from an actual placed neighbor equality. -/
theorem inputFace_eq_of_placed_nbr (r : Dispatch.Occurrence)
    (e : Direction 3)
    (step : nbr r.position e = r.predecessorPosition) :
    r.inputFace = e := by
  obtain ⟨d, rfl⟩ := (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).surjective e
  have localStep : nbr r.localMove.1 d = r.predecessorLocal := by
    apply Tile.Construction.Select.PhaseZeroReturnCover.nativeFrame_place_injective r.frame
    rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
    exact step
  change r.frame.direction
    (Tile.Construction.Select.Select.routeDirection r.localMove.1 r.predecessorLocal) =
      r.frame.direction d
  exact congrArg r.frame.direction
    (Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ localStep)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}
  {raw : RawSkeleton history} {N : Nat}

/-- Every original station ordinal determines the full actual next birth,
including next-column and final station-to-prefix joins. -/
theorem raw_fup_station_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧
      after.choice = none ∧
      ((history.placement c).position, (history.placement c).tile) =
        (after.position, after.tile) := by
  obtain ⟨position, stock, positive, fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  have fup : Tile.Construction.Passes.Fup.Registration.FupSource root r.source :=
    source ▸ Tile.Construction.Passes.Fup.Registration.FupSource.station pass column
  obtain ⟨k, hk, input, oldTile, assigned, inputBlocked⟩ :=
    Tile.Construction.Passes.Fup.Registration.registered_input T _ a haN rfl r reg root fup

  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    r.tile (history.placement c).tile e at positive
  have notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R root.side input := by
    intro equal
    apply fresh
    rw [position, equal]
    exact inputBlocked

  have indexBound : r.index.val < (entries root pass column).length := by
    simpa only [← source_length root pass column, ← source] using r.index.isLt
  have sourceBound :
      r.index.val < (Dispatch.SourcePiece.fupStation root pass column).moves.length := by
    simpa only [← source] using r.index.isLt
  have oldLocal : r.localMove =
      move root pass column ((entries root pass column)[r.index.val]'indexBound) := by
    simpa only [Dispatch.Occurrence.localMove, source] using
      source_get root pass column r.index.val sourceBound

  obtain ⟨past, out, step, origin⟩ :=
    route_step (code := code) root pass column r.index.val indexBound
  have tile : r.tile = Dispatch.fupTile root.side
      (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).2 :=
    congrArg Prod.snd oldLocal
  have row : (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).2 =
      Tile.Construction.Passes.Fup.Check.rowTile k :=
    Tile.Construction.Passes.Fup.Registration.render_injective root.side (tile.symm.trans oldTile)
  have nativePositive := positive
  rw [oldTile] at nativePositive
  have classification := Tile.Construction.Passes.Fup.Registration.checked_contact root.side k hk
      input
    assigned past (decodeEntry ((entries root pass column)[r.index.val]'indexBound))
    (decodeEntry ((stationRoute root pass column)[r.index.val+1]'
      (route_bound root pass column r.index.val indexBound))) out row step
    (route_next_owned root pass column r.index.val indexBound)
    (history.placement c).tile e stock nativePositive notInput

  have frameEq : r.frame = root.fupFrame pass := by
    simp only [Dispatch.Occurrence.frame, source, Dispatch.SourcePiece.frame]
  have frameDirection (d : Direction 3) :
      r.frame.direction d = Tile.Construction.Passes.Fup.Contact.R root.side d := by
    rw [frameEq]
    change Tile.Construction.Family.OwnedFrame.turnJ root.frame.turn d = _
    rw [root.frame_eq, Tile.Construction.Passes.Fup.Contact.cbpFrame_eq]
  let d := (Tile.Construction.Passes.Fup.Contact.R root.side).symm e
  have direction : r.frame.direction d = e :=
    (frameDirection d).trans (Equiv.apply_symm_apply _ _)
  have placed : (history.placement c).position = r.frame.place
      (Position.translate (offset root pass column)
        (nbr (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).1 d)) := by
    have oldPosition : r.position = r.frame.place
        (Position.translate (offset root pass column)
          (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).1) :=
      congrArg (fun m : StringMove => r.frame.place m.1) oldLocal
    rw [position, oldPosition, ← direction]
    change nbr (r.frame.place
      (Position.translate (offset root pass column)
        (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,
        Tile.Construction.Passes.Fup.Registration.translate_nbr]

  rcases classification with ⟨forward, exactTile⟩ | blocked
  · obtain ⟨after, href, hparent, hnone, graph, afterFrame, predecessor, afterMove⟩ :=
      station_next (code := code) r (.birth (history.rank c)) root pass column source
    have dout : d = out := by
      dsimp [d]
      rw [forward]
      exact Equiv.symm_apply_apply _ _
    have childPosition : (history.placement c).position = after.position := by
      rw [placed, dout, step.1]
      change r.frame.place
        (move root pass column ((stationRoute root pass column)[r.index.val+1]'
          (route_bound root pass column r.index.val indexBound))).1 =
        after.frame.place after.localMove.1
      rw [afterFrame, afterMove]
    have childTile : (history.placement c).tile = after.tile :=
      exactTile.trans (congrArg Prod.snd afterMove).symm
    have predecessorPosition : r.position = after.predecessorPosition := by
      change r.frame.place r.localMove.1 =
        after.frame.place after.predecessorLocal
      rw [afterFrame, predecessor]
    have incoming : after.inputFace = e.opposite := by
      apply inputFace_eq_of_placed_nbr
      rw [← predecessorPosition, ← childPosition, position, nbr_nbr_opposite]
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨graph, hparent, predecessorPosition, ?_, ?_⟩
      · rw [incoming, ← childPosition, position, nbr_nbr_opposite]
      · obtain ⟨label, hparentFace, hchildFace⟩ :=
          Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
        refine ⟨label, ?_, ?_⟩
        · rw [incoming, ← childTile]
          exact hchildFace
        · rw [incoming, Direction.opposite_opposite]
          exact hparentFace
    exact ⟨after, successor, href, hparent, hnone, Prod.ext childPosition childTile⟩
  · rcases origin _ blocked with fixed | prior
    · obtain ⟨q, member, point⟩ := List.mem_map.mp fixed
      apply False.elim
      apply station_blocker_not_birth T c a haN ha r reg root pass column source q member
      rw [← frameEq]
      change r.frame.place (Position.translate (offset root pass column) (cellPos q)) = _
      rw [point]
      exact placed.symm
    · have listed : (history.placement c).position ∈
          (AuthSource.dispatch r : AuthSource code hcode hseed).prior := by
        rw [placed]
        obtain ⟨entry, member, point⟩ := List.mem_map.mp prior
        let ordinal : Nat := r.index.val
        have mapEq := congrArg (fun piece : Dispatch.SourcePiece =>
          (piece.moves.take ordinal).map (fun m => r.frame.place m.1)) source
        change _ ∈ (r.source.moves.take ordinal).map (fun m => r.frame.place m.1)
        rw [mapEq, prior_map root pass column ordinal r.frame]
        refine List.mem_map.mpr ⟨entry, member, ?_⟩
        change r.frame.place (Position.translate (offset root pass column)
          (cellPos entry.cell)) = _
        rw [point]
      exact False.elim
        (fresh (List.mem_cons_of_mem _ (List.mem_append_right _ listed)))

/-- The original station-parent SourceRegistration branch:
all passes, both actual parities, every column, every local ordinal,
with the original prior, raw parent, whole-node binding and selected root. -/
theorem raw_fup_station_admitted (raw : RawSkeleton history) {N : Nat}
    (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after, successor, href, hparent, hnone, node⟩ :=
    raw_fup_station_node T c hc a ha parent r registered root pass column source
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
end Tile.Construction.Passes.Fup.StationRegistration

#check @Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_node
#check @Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_admitted
#print axioms Tile.Construction.Passes.Fup.StationRegistration.Route.station_terminal_cell
#print axioms Tile.Construction.Passes.Fup.StationRegistration.Route.station_next
#print axioms Tile.Construction.Passes.Fup.StationRegistration.Material.station_blocker_not_birth
#print axioms Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_node
#print axioms Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_admitted
