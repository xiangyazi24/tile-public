/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Verified by the designated CHECK. Source-derived delta from an earlier draft: result
c90cd63230abb3df7e849e5f428a060e980a39b9. Reuses accepted canonical prerequisite; original embedded
copy is archived, not duplicated. -/
import Tile.Construction.Select.StopCover
import Tile.Construction.Select.PhaseZeroReturnCover
import Tile.Construction.Invariant.FirstDecodeChronology

set_option autoImplicit false

/- Verified by the designated CHECK. SELECT's exact existing CHAIN M27/F25 exit/cap sites.
Base source pin 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Uses checked canonical SELECT stop geometry and the accepted columnOrigin_eq helper from
Tile.Construction.Select.PhaseZeroReturnCover at 1fc05d002629bbf23d902f0ff68ae856b2943aba.
This component imports the checked canonical SELECT stop module. -/

namespace Tile.Construction.Select.ExitCapGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Select.ChainGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual normalized word retains the actual delivered length. -/
theorem working_length (context : ReceiverContext code) :
    context.workingWord.length = context.C + 2 := by
  unfold ReceiverContext.workingWord
  rw [Tile.Construction.Invariant.FirstDecodeChronology.q6Run_length, context.word_eq]
  exact context.fields.full_length

/-- A demanded existing M component is retained in the original recursion. -/
theorem mtail_middle : ∀ (n column : Nat), column ≤ n →
    ∃ before after : List (Tile.Construction.Prefix.Q6serGen.CKind × Int),
      Tile.Construction.Chain.Chain.mtail n = before ++ (.M, (column : Int)) :: after
  | 0, column, bound => by
      have zero : column = 0 := by omega
      subst column
      exact ⟨[], [(.HE, 1)], rfl⟩
  | n+1, column, bound => by
      by_cases last : column = n+1
      · subst column
        exact ⟨[], Tile.Construction.Chain.Chain.mtail n, rfl⟩
      · obtain ⟨before, after, pieces⟩ := mtail_middle n column (by omega)
        exact ⟨(.M, ((n+1 : Nat) : Int)) :: before, after, by
          simp only [Tile.Construction.Chain.Chain.mtail, pieces, List.cons_append]⟩

/-- Two fixed projections of existing source components, without stock search. -/
theorem middle_exit_get (side : Fin 4) (column : Int) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.M, column)).map Prod.fst)[27]? =
      some (pos (32 * column + 31) 19 0) := by rfl

theorem first_cap_get (side : Fin 4) (column : Int) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.F, column)).map Prod.fst)[25]? =
      some (pos (32 * column + 31) 18 1) := by rfl

/-- Exact M27 source index, full move and position at the demanded column. -/
theorem middle_component (context : ReceiverContext code) (column : Nat)
    (bound : column ≤ context.C) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context .M (column : Int) 27 index ∧
        (context.chainMoves.get index).1 =
          context.place (pos (32 * (column : Int) + 31) 19 0) := by
  obtain ⟨pre, post, split⟩ := mtail_middle context.C column bound
  let before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int) :=
    [(.P, (context.C : Int)+2), (.F, (context.C : Int)+1)] ++ pre
  let after := post ++
    (Tile.Construction.Chain.Chain.qtail 2 context.C ++
        Tile.Construction.Chain.Chain.wtail context.C context.M)
  have pieces : receiverChainPieces context = before ++ (.M, (column : Int)) :: after := by
    dsimp only [receiverChainPieces, before, after]
    rw [split]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have slot := middle_exit_get context.side (column : Int)
  rw [List.getElem?_map] at slot
  cases hslot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side
      (.M, (column : Int)))[27]? with
  | none => simp only [hslot, Option.map_none, reduceCtorEq] at slot
  | some move =>
    have position : move.1 = pos (32 * (column : Int)+31) 19 0 := by
      simpa only [hslot, Option.map_some, Option.some.injEq] using slot
    obtain ⟨index, writer, moveEq⟩ :=
      chain_component_index context .M (column : Int) 27 before after pieces move hslot
    exact ⟨index, writer, by rw [moveEq]; exact congrArg context.place position⟩

/-- Exact F25 source index, with its original C+1 component column. -/
theorem first_component (context : ReceiverContext code) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context .F ((context.C : Int)+1) 25 index ∧
        (context.chainMoves.get index).1 =
          context.place (pos (32 * ((context.C : Int)+1) + 31) 18 1) := by
  let before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int) := [(.P, (context.C : Int)+2)]
  let after := Tile.Construction.Chain.Chain.mtail context.C ++
    (Tile.Construction.Chain.Chain.qtail 2 context.C ++
        Tile.Construction.Chain.Chain.wtail context.C context.M)
  have pieces : receiverChainPieces context =
      before ++ (.F, (context.C : Int)+1) :: after := rfl
  have slot := first_cap_get context.side ((context.C : Int)+1)
  rw [List.getElem?_map] at slot
  cases hslot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side
      (.F, (context.C : Int)+1))[25]? with
  | none => simp only [hslot, Option.map_none, reduceCtorEq] at slot
  | some move =>
    have position : move.1 = pos (32 * ((context.C : Int)+1)+31) 18 1 := by
      simpa only [hslot, Option.map_some, Option.some.injEq] using slot
    obtain ⟨index, writer, moveEq⟩ :=
      chain_component_index context .F ((context.C : Int)+1) 25 before after pieces move hslot
    exact ⟨index, writer, by rw [moveEq]; exact congrArg context.place position⟩

/-- Every literal SELECT exit has the exact allowed CHAIN component and site. -/
theorem select_exit_component (context : ReceiverContext code)
    (column : Fin context.workingWord.length) :
    ∃ index : Fin context.chainMoves.length,
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        ⟨.exit column.val (decide (column.val+1 = context.workingWord.length)),
          (context.selectFrame hcode hseed).place
            (Position.translate (columnOrigin context.workingWord.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val+1 = context.workingWord.length))))⟩ (.chain index) ∧
        (context.chainMoves.get index).1 =
          (context.selectFrame hcode hseed).place
            (Position.translate (columnOrigin context.workingWord.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val+1 = context.workingWord.length)))) := by
  have length := working_length context
  by_cases final : column.val+1 = context.workingWord.length
  · have col : column.val = context.C+1 := by omega
    obtain ⟨index, writer, position⟩ := first_component context
    refine ⟨index, ?_, ?_⟩
    · simpa only [final, decide_true, selectReceiverWriter] using
        (show column.val+1 = context.workingWord.length ∧ column.val = context.C+1 ∧
          chainPieceWriter context .F ((context.C : Int)+1) 25 index from ⟨final, col, writer⟩)
    · rw [position, select_frame_place,
        Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ column.isLt]
      simp only [final, decide_true]
      congr 1
      rw [col]
      funext axis
      fin_cases axis <;>
        simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard,
          Matrix.vecHead, Matrix.vecTail] <;> ring
  · have bound : column.val ≤ context.C := by omega
    obtain ⟨index, writer, position⟩ := middle_component context column.val bound
    refine ⟨index, ?_, ?_⟩
    · simpa only [final, decide_false, selectReceiverWriter] using
        (show column.val+1 < context.workingWord.length ∧
          chainPieceWriter context .M (column.val : Int) 27 index from ⟨by omega, writer⟩)
    · rw [position, select_frame_place,
        Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ column.isLt]
      simp only [final, decide_false]
      congr 1
      funext axis
      fin_cases axis <;>
        simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard,
          Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The literal SELECT cap uses the same retained F25 component as the final exit. -/
theorem select_cap_component (context : ReceiverContext code) :
    ∃ index : Fin context.chainMoves.length,
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        ⟨.cap, (context.selectFrame hcode hseed).place
          (Position.translate
            (columnOrigin context.workingWord.length (context.workingWord.length-1))
            (pos 31 1 1))⟩ (.chain index) ∧
        (context.chainMoves.get index).1 =
          (context.selectFrame hcode hseed).place
            (Position.translate
              (columnOrigin context.workingWord.length (context.workingWord.length-1))
              (pos 31 1 1)) := by
  have length := working_length context
  have bound : context.workingWord.length-1 < context.workingWord.length := by omega
  have col : context.workingWord.length-1 = context.C+1 := by omega
  obtain ⟨index, writer, position⟩ := first_component context
  refine ⟨index, writer, ?_⟩
  rw [position, select_frame_place,
    Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ bound, col]
  congr 1
  funext axis
  fin_cases axis <;>
    simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

#print axioms working_length
#print axioms mtail_middle
#print axioms middle_exit_get
#print axioms first_cap_get
#print axioms select_exit_component
#print axioms select_cap_component

end Tile.Construction.Select.ExitCapGeometry

/- Verified by the designated CHECK. Actual earlier writer receipts for the exact SELECT
exit/cap need, supplied from the retained CD parent and actual CHAIN genealogy. -/
namespace Tile.Construction.Select.ExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every exit/cap member of the actual SELECT strip has its own actual
strictly earlier M27/F25 registration, with the exact unchanged need. -/
theorem select_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (need : Need) (member : need ∈ strip after.word after.frame)
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) need) := by
  have first : after.column.val = 0 ∧ after.slot.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := edgeData.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prevOf T c hc parent hp).source = ps at edge
    cases edge with
    | receiverSelect context cdIndex _ last word side parity frame column slot =>
      have cover : ∀ (need : Need) (index : Fin context.chainMoves.length),
          selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
            need (.chain index) →
          (context.chainMoves.get index).1 = need.position →
          Nonempty (SourceCover (prevOf T c hc)
            (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) need) := by
        intro need index allowed site
        obtain ⟨a, ha, hsource⟩ :=
          Tile.Construction.Select.ChainSourceWriters.chain_writer_before_cd
            T parent (hc ▸ hp) context cdIndex hps index
        have earlier : history.rank a < history.rank c := lt_trans ha hp
        let recipe : Recipe code hcode hseed
            (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) need :=
          .selectReceiver context _ need (.chain index) allowed word side parity frame site
        refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
        · intro source eq
          change some (AuthSource.receiver context (.chain index)) = some source at eq
          cases eq
          exact ⟨a, earlier, hsource⟩
        · intro source member
          change source ∈ [] at member
          simp only [List.not_mem_nil] at member
      rw [word, frame] at member
      unfold strip at member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
        rcases atColumn with rfl | rfl
        · exact kind.elim
        · obtain ⟨index, allowed, site⟩ :=
            Tile.Construction.Select.ExitCapGeometry.select_exit_component
              (hcode := hcode) (hseed := hseed) context column
          exact cover _ index allowed site
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · obtain ⟨index, allowed, site⟩ :=
            Tile.Construction.Select.ExitCapGeometry.select_cap_component
              (hcode := hcode) (hseed := hseed) context
          exact cover _ index allowed site
        · exact kind.elim
        · exact kind.elim
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_, _, _, _, advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
          edge
      rcases advance with ⟨slot, _⟩ | ⟨_, nextColumn, _⟩ <;> omega

/-- Exact indexed interface for any exit/cap branch of unchanged SELECT needs. -/
theorem select_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).length)
    (kind : match ((needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i)) := by
  have member : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      strip after.word after.frame := by
    simpa only [needs] using member
  exact select_exit_cap_mem_cover T c hc reg edgeData after choice registered entry _ inStrip kind

#check @select_exit_cap_branch
#print axioms select_exit_cap_mem_cover
#print axioms select_exit_cap_branch

end Tile.Construction.Select.ExitCapCover
