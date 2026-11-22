/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual FUP.0 exit/cap material from an earlier draft: checkpoint 26, result
a72bf2f13297920cb13c0df80bd468dfd98ae8c1 (original source pin6a53cdd60e).
Verified by the designated CHECK: EXIT0, errors0, sorry0,6.91s;
all six printed axiom lists contain only the three standard axioms.
Retains all six original declarations and imports accepted canonical cp18
and cp02/cp06 dependencies; no new completion, output or writer premise.
-/
import Tile.Construction.Passes.Fup.ZeroStopCover
import Tile.Construction.Select.PhaseZeroReturnCover

/- Actual FUP.0 exit/cap membership in its final CBP return.
Existing public whole-return geometry is reused directly. -/
namespace Tile.Construction.Passes.Fup.ZeroExitCapGeometry

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

/-- FUP.0's actual frame transports each column offset without altering it. -/
theorem fupZero_column_place (root : Dispatch.Root)
    (phase : Fin (root.content.n+1)) (lastPhase : phase.val = root.content.n)
    (offset point : Position 3) :
    (root.fupFrame 0).place (Position.translate offset point) =
      (root.phaseFrame phase.val).place
        (Position.translate offset (Position.translate (pos 0 17 0) point)) := by
  rw [Tile.Construction.Passes.Fup.ZeroStopGeometry.fupZero_place_from_last_cbp root phase
      lastPhase]
  congr 1
  funext axis
  simp [Position.translate]
  ring

/-- The actual completed return's output equation gives the required common length. -/
theorem fupZero_length (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (output : exit.output = (root.fupWord 0).bits) :
    (root.fupWord 0).bits.length = (root.phaseWord phase.val).bits.length :=
  (congrArg List.length output).symm.trans
    (Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry.cbp_output_length exit)

/-- Every current cap/exit position is in the exact completed previous return.
All fields are retained by the existing cbpFup edge, not a writer premise. -/
theorem fupZero_exit_cap_sites (root : Dispatch.Root)
    (phase : Fin (root.content.n+1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits) :
    ((root.fupFrame 0).place
      (Position.translate
        (columnOrigin (root.fupWord 0).bits.length ((root.fupWord 0).bits.length-1))
        (pos 31 1 1)) ∈
      exit.returnMoves.map (fun move => (root.phaseFrame phase.val).place move.1)) ∧
    ∀ column : Fin (root.fupWord 0).bits.length,
      (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val+1 = (root.fupWord 0).bits.length)))) ∈
        exit.returnMoves.map (fun move => (root.phaseFrame phase.val).place move.1) := by
  have lengthEq := fupZero_length root phase exit output
  have positive : 0 < (root.phaseWord phase.val).bits.length :=
    lt_of_le_of_lt (Nat.zero_le _) exit.column.isLt
  have transfer : ∀ q : Position 3,
      q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
          ((root.phaseWord phase.val).bits.length-1)).map Prod.fst →
      ∀ site : Position 3, site = (root.phaseFrame phase.val).place q →
      site ∈ exit.returnMoves.map (fun move => (root.phaseFrame phase.val).place move.1) := by
    intro q member site siteEq
    rw [← Tile.Construction.Select.ReturnGuardGeometry.returnMoves_cells exit] at member
    obtain ⟨move, listed, point⟩ := List.mem_map.mp member
    rw [siteEq]
    exact List.mem_map.mpr ⟨move, listed, congrArg (root.phaseFrame phase.val).place point⟩
  constructor
  · apply transfer (Position.translate
      (columnOrigin (root.phaseWord phase.val).bits.length
        ((root.phaseWord phase.val).bits.length-1)) (pos 31 18 1))
    · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
    · rw [lengthEq, fupZero_column_place root phase lastPhase,
        Tile.Construction.Select.ReturnGuardGeometry.shift_cap]
  · intro column
    have bound : column.val < (root.phaseWord phase.val).bits.length := by
      rw [← lengthEq]
      exact column.isLt
    by_cases final : column.val+1 = (root.phaseWord phase.val).bits.length
    · have col : column.val = (root.phaseWord phase.val).bits.length-1 := by omega
      apply transfer (Position.translate
        (columnOrigin (root.phaseWord phase.val).bits.length
          ((root.phaseWord phase.val).bits.length-1)) (pos 31 18 1))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
      · simp only [lengthEq, final, decide_true]
        rw [fupZero_column_place root phase lastPhase,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_final, col]
    · apply transfer (Position.translate
        (columnOrigin (root.phaseWord phase.val).bits.length column.val) (pos 31 19 0))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_nonfinal_exit_mem _ _ (by omega)
      · simp only [lengthEq, final, decide_false]
        rw [fupZero_column_place root phase lastPhase,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_nonfinal]

/-- The unchanged FUP.0 strip's exit/cap need is written by this exact
actual-source return list; no equal-position source is substituted. -/
theorem fupZero_exit_cap_return_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n+1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits)
    (need : Need) (member : need ∈ strip (root.fupWord 0) (root.fupFrame 0))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    need.position ∈ (Dispatch.SourcePiece.cbpReturn root phase exit key).moves.map
      (fun move => (root.phaseFrame phase.val).place move.1) := by
  have sites := fupZero_exit_cap_sites root phase exit lastPhase output
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact sites.2 column
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact sites.1
    · exact kind.elim
    · exact kind.elim

#print axioms fupZero_column_place
#print axioms fupZero_length
#print axioms fupZero_exit_cap_sites
#print axioms fupZero_exit_cap_return_mem

end
end Tile.Construction.Passes.Fup.ZeroExitCapGeometry

/- Actual indexed FUP.0 exit/cap writer from the completed final CBP
source retained by the actual current entry's EdgeData. -/
namespace Tile.Construction.Passes.Fup.ZeroExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fupZero_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.fup 0)))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0)) need) := by
  obtain ⟨terminal, ht, final, phase, exit, key,
      hregistered, hpiece, hlast, hphase, houtput⟩ :=
    Tile.Construction.Passes.Fup.ZeroStopCover.fupZero_completed_predecessor
      (prevOf T c hc) reg edgeData after registered
      root column piece firstColumn firstIndex
  have inStrip : need ∈ strip (root.fupWord 0) (root.fupFrame 0) := by
    simpa only [needs] using member
  have listed : need.position ∈ final.source.moves.map (fun move => final.frame.place move.1) := by
    change need.position ∈ final.source.moves.map (fun move => final.source.frame.place move.1)
    rw [hpiece]
    exact Tile.Construction.Passes.Fup.ZeroExitCapGeometry.fupZero_exit_cap_return_mem
      root phase exit key hphase houtput need inStrip kind
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.completed_dispatch_return_writer
      T terminal (hc ▸ ht) final hregistered root phase exit key hpiece hlast need.position listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup 0) writer.source := by
    rw [hsource]
    exact ⟨rfl, rfl, hphase⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup 0)) need :=
    .dispatchPrevious root (.fup 0) need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Every exit/cap index of the unchanged actual FUP.0 needs, with its exact site. -/
theorem fupZero_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) :=
  fupZero_exit_cap_mem_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex _ (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

#check fupZero_exit_cap_branch
#print axioms fupZero_exit_cap_mem_cover
#print axioms fupZero_exit_cap_branch

end
end Tile.Construction.Passes.Fup.ZeroExitCapCover
