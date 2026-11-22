/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived phase-zero return-writer SourceCover branches at source pin
6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf, an earlier draft: resulte8f2fedcd.
Verified by designated CHECK: EXIT0, errors0, sorry0, standard axioms,8.41s.
Coverage: actual phase-zero exit/cap/stop needs. The read branch,
full EntryRecipeCover, SourceRegistration and relative_extension remain open.
-/
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Tower.PredCell
import Tile.Construction.Select.PhaseZeroParentCover
import Tile.Construction.Passes.Out.BtermLiftJ

set_option autoImplicit false



namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Tower.BlockedOccupied
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every nonterminal cell of a completed return list is in that actual
return's existing source-prior cut. This is only finite list membership. -/
theorem completed_return_prior_of_mem (final : SelectReturnRole) (choice : EntryRef)
    (last : final.index.val + 1 = final.moves.length) (q : Position 3)
    (listed : q ∈ final.moves.map (fun m => final.frame.place m.1))
    (different : q ≠ final.position) :
    q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
      (hseed := hseed) final choice).prior := by
  have ht : final.moves.take (final.index.val + 1) = final.moves := by
    rw [last, List.take_length]
  have writtenPrefixProof : q ∈ (final.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [ht]
    exact listed
  rcases prefix_step final.index.isLt writtenPrefixProof with hprior | hcurrent
  · change q ∈ (if final.extra then [] else final.exit.extraMoves.map
        (fun m => final.frame.place m.1)) ++
        (final.moves.take final.index.val).map (fun m => final.frame.place m.1)
    exact List.mem_append_right _ hprior
  · exact (different
      (hcurrent.trans (Tile.Construction.Tower.PredCell.return_position final).symm)).elim

/-- A physical prior cell of a registered SELECT return is written by an
actual strictly earlier registered SELECT return of the same source run.
The conclusion keeps the literal tower source, not just an occupied site. -/
theorem return_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (final : SelectReturnRole) (choice : EntryRef),
        (T.1 p hp).source = .selectReturn final choice →
        ∀ q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
            (hseed := hseed) final choice).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (r : SelectReturnRole) (choice' : EntryRef),
            history.rank a < history.rank p ∧
            (T.1 a ha).source = .selectReturn r choice' ∧
            r.word = final.word ∧ r.side = final.side ∧
            r.odd = final.odd ∧ r.frame = final.frame ∧ r.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk final choice hsrc q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed seedPosition =>
      have hinit := hseedC seedPosition href
      rw [hsrc] at hinit
      simp only [AuthSource.Initial] at hinit
    | birth m =>
      obtain ⟨parent, hpp, -, edge⟩ := hbirthC m href
      have hparent : history.rank parent < N := lt_trans hpp hp
      change AuthSourceEdge (.birth (history.rank p))
        (T.1 parent hparent).source (T.1 p hp).source at edge
      rw [hsrc] at edge
      generalize hps : (T.1 parent hparent).source = ps at edge
      cases edge with
      | selectReset before after oldChoice edge =>
        rw [return_prior] at hq
        exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1
          edge.2.2.2.2.2.2.2.2.2.2 hq).elim
      | selectReturn before after oldChoice edge =>
        obtain ⟨word, side, odd, frame, column, row, key, state, written, step⟩ := edge
        have hstep : q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
              (hseed := hseed) before choice).prior ∨ q = before.position := by
          rw [return_prior] at hq ⊢
          exact ret_prior_step before side odd frame
            (congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
                w.bits.length) word)
            column step hq
        rcases hstep with hprior | hsite
        · obtain ⟨a, ha, r, choice', hlt, hreg, hw, hs, ho, hf, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hpp) parent hparent rfl
              before choice hps q hprior
          exact ⟨a, ha, r, choice', lt_trans hlt hpp, hreg,
            hw.trans word, hs.trans side, ho.trans odd, hf.trans frame, hposition⟩
        · exact ⟨parent, hparent, before, choice, hpp, hps,
            word, side, odd, frame, hsite.symm⟩

/-- The same actual writer, in the precise prior-relative interface used
by SourceCover. Membership is a static source-list obligation, not an
assumed earlier writer, occupancy, material, or registration producer. -/
theorem return_prior_selectorWriter {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (final : SelectReturnRole) (choice : EntryRef)
    (hsrc : ((prevOf T c hc) p hp).source = .selectReturn final choice)
    (q : Position 3)
    (hq : q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
      (hseed := hseed) final choice).prior) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      SelectorWriter final ((prevOf T c hc) a ha).source ∧
      ((prevOf T c hc) a ha).source.move.1 = q := by
  obtain ⟨a, haN, r, choice', hap, hreg, hw, hs, ho, hf, hsite⟩ :=
    return_prior_writer T (history.rank p) p (hc ▸ hp) rfl final choice hsrc q hq
  have ha : history.rank a < history.rank c := lt_trans hap hp
  refine ⟨a, ha, ?_, ?_⟩
  · change SelectorWriter final (T.1 a (hc ▸ ha)).source
    rw [hreg]
    exact ⟨hw, hs, ho, hf⟩
  · change (T.1 a (hc ▸ ha)).source.move.1 = q
    rw [hreg]
    exact hsite

#print axioms return_prior_writer
#print axioms return_prior_selectorWriter
#print axioms completed_return_prior_of_mem

end
end Tile.Construction.Select.PhaseZeroReturnCover




namespace Tile.Construction.Select.ReturnGuardGeometry

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

/- The following three equalities reduce only fixed source polylines and their
indexed role constructors. No inventory or generated table is evaluated. -/
theorem first_cap_get :
    (lowerPiece .first)[25]? =
      some (((0, 18, 1) : Pt), RT.role (.lower .first 25)) := by
  rfl

theorem middle_exit_get :
    (lowerPiece .middle)[27]? =
      some (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) := by
  rfl

theorem head_stop_get :
    headPiece[33]? = some (((0, 25, 4) : Pt), RT.role (.head 33)) := by
  rfl

theorem lower_mem_seg {ph : Tile.Construction.Family.SelectKeyedRoute.Phase}
    {a : Pt × RT} (ha : a ∈ lowerPiece ph) : a ∈ segPiece ph := by
  simp only [segPiece, List.mem_append]
  tauto

/-- A specified middle segment occurs in the actual descending segment list. -/
theorem middle_move_mem_segs : ∀ (m k : Nat), 1 ≤ k → k ≤ m →
    ∀ a ∈ segPiece .middle, toMove (sh k) a ∈ segsM m
  | 0, k, hk, hkm, a, ha => by omega
  | m + 1, k, hk, hkm, a, ha => by
      by_cases he : k = m + 1
      · subst k
        exact List.mem_append_left _ (List.mem_map_of_mem ha)
      · exact List.mem_append_right _
          (middle_move_mem_segs m k hk (by omega) a ha)

theorem body_cap_move_mem (m : Nat) :
    toMove (sh (m + 1)) (((0, 18, 1) : Pt), RT.role (.lower .first 25)) ∈ bodyM m := by
  have h := lower_mem_seg (List.mem_of_getElem? first_cap_get)
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem body_exit_move_mem (m k : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    toMove (sh k) (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) ∈ bodyM m := by
  have h := middle_move_mem_segs m k hk hkm _
    (lower_mem_seg (List.mem_of_getElem? middle_exit_get))
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

theorem body_stop_move_mem (m : Nat) :
    toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33)) ∈ bodyM m := by
  have h := List.mem_map_of_mem (f := toMove (sh 0))
    (List.mem_of_getElem? head_stop_get)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

/-- Literal source-origin arithmetic, with the valid-column bound retained. -/
theorem columnOrigin_eq (length column : Nat) (hcol : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply,
          Tile.Construction.Passes.Delay.Driver.driver, pos] <;> omega

/-- The final exit and cap coincide at this actual return-body cell. -/
theorem body_cap_mem (length : Nat) (hlen : 0 < length) :
    Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_cap_move_mem (length - 1))
  have hp :
      (toMove (sh (length - 1 + 1))
        (((0, 18, 1) : Pt), RT.role (.lower .first 25))).1 =
        Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) := by
    rw [columnOrigin_eq length (length - 1) (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos] <;> ring
  rw [hp] at hm
  exact hm

/-- Every nonfinal exit is written by its actual middle-return lower path. -/
theorem body_nonfinal_exit_mem (length column : Nat) (hcol : column + 1 < length) :
    Position.translate (columnOrigin length column) (pos 31 19 0) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst)
    (body_exit_move_mem (length - 1) (column + 1) (by omega) (by omega))
  have hp :
      (toMove (sh (column + 1))
        (((0, 19, 0) : Pt), RT.role (.lower .middle 27))).1 =
        Position.translate (columnOrigin length column) (pos 31 19 0) := by
    rw [columnOrigin_eq length column (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos] <;> ring
  rw [hp] at hm
  exact hm

/-- The next-pass stop comes from the old return's head path, before its last cell. -/
theorem body_stop_mem (m : Nat) :
    pos (-1) 25 4 ∈ (bodyM m).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_stop_move_mem m)
  have hp : (toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33))).1 =
      pos (-1) 25 4 := by
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, pos]
  rw [hp] at hm
  exact hm

/-- Reusing the actual return list changes tile spelling only, not its positions. -/
theorem returnMoves_cells {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) :
    exit.returnMoves.map Prod.fst = (bodyM (word.bits.length - 1)).map Prod.fst := by
  simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

/-- Phase zero is the existing root frame shifted by 17 in its local y direction. -/
theorem phaseZero_place (root : Dispatch.Root) (o p : Position 3) :
    (root.phaseFrame 0).place (Position.translate o p) =
      root.frame.place (Position.translate o (Position.translate (pos 0 17 0) p)) := by
  rw [Dispatch.Root.phaseFrame, Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  funext axis
  simp only [Position.translate, Pi.add_apply]
  norm_num
  omega

theorem shift_exit_final :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard true) =
      pos 31 18 1 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_exit_nonfinal :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard false) =
      pos 31 19 0 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_cap :
    Position.translate (pos 0 17 0) (pos 31 1 1) = pos 31 18 1 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

end

#check @body_cap_mem
#check @body_nonfinal_exit_mem
#check @body_stop_mem
#check @phaseZero_place
#print axioms body_cap_mem
#print axioms body_nonfinal_exit_mem
#print axioms body_stop_mem

end Tile.Construction.Select.ReturnGuardGeometry


namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem nativeFrame_place_injective (frame : NativeFrame) :
    Function.Injective frame.place :=
  (Position.translate_injective _).comp (QuarterTurn.rotatePosition_injective _)

theorem exit_output_length (final : SelectReturnRole) :
    final.exit.output.length = final.word.bits.length := by
  simp only [Dispatch.CbpExit.output, List.length_append, List.length_singleton]
  rw [final.exit.trace.path.length, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt final.exit.column.isLt)]
  exact final.exit.final

theorem phaseZero_bits (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0) : (root.phaseWord phase.val).bits = root.word.bits := by
  change root.rawPhaseWord phase.val = root.word.bits
  rw [zero]
  exact root.word_eq.symm

/-- The endpoint already calculated in Tile.Construction.Tower.PredCell.select_dispatch_predCell. -/
theorem return_terminal_position (final : SelectReturnRole)
    (body : final.extra = false)
    (last : final.index.val + 1 = final.moves.length) :
    final.position = final.frame.place (pos (-1) 18 0) :=
  Tile.Construction.Select.PhaseZeroParentCover.selectReturn_last_position final body last

/-- Actual phase-zero cap, stop and all exit writers. The conclusion uses
the literal sites of the unchanged strip and the actual prior source.
Its only inputs are the existing tower, root binding and phase-zero case. -/
theorem phaseZero_return_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ⟨.cap, (root.phaseFrame phase.val).place
        (Position.translate
          (columnOrigin (root.phaseWord phase.val).bits.length
            ((root.phaseWord phase.val).bits.length - 1)) (pos 31 1 1))⟩) ∧
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ⟨.stop, (root.phaseFrame phase.val).place (pos (-1) 8 4)⟩) ∧
    ∀ column : Fin (root.phaseWord phase.val).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
        ⟨.exit column.val (decide (column.val + 1 = (root.phaseWord phase.val).bits.length)),
          (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val + 1 = (root.phaseWord phase.val).bits.length))))⟩) := by
  obtain ⟨selected, terminal, role, final, choice, hs, ht,
    selectedRef, selectedSource, terminalSource, take, word, writtenPrefixProof,
    output, body, last, owner, side, parity, frame,
    finalSide, finalParity, finalFrame⟩ := binding
  have finalOwner : final.word.sender = root.word.sender := by
    rw [← word]
    exact owner
  have lengthEq : (root.phaseWord phase.val).bits.length = final.word.bits.length := by
    rw [phaseZero_bits root phase zero, output, exit_output_length]
  have positive : 0 < final.word.bits.length :=
    lt_of_le_of_lt (Nat.zero_le _) final.exit.column.isLt
  have cover : ∀ (need : Need) (q : Position 3),
      q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (final.word.bits.length - 1)).map
          Prod.fst →
      q ≠ pos (-1) 18 0 → need.position = final.frame.place q →
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need) := by
    intro need q member different site
    have hm : final.moves = final.exit.returnMoves := by
      unfold SelectReturnRole.moves
      exact if_neg (by simp [body])
    have cellMem : q ∈ final.moves.map Prod.fst := by
      rw [hm, Tile.Construction.Select.ReturnGuardGeometry.returnMoves_cells]
      exact member
    have listed : final.frame.place q ∈
        final.moves.map (fun m => final.frame.place m.1) := by
      obtain ⟨m, hm, hq⟩ := List.mem_map.mp cellMem
      exact List.mem_map.mpr ⟨m, hm, congrArg final.frame.place hq⟩
    have prior := completed_return_prior_of_mem (code := code) (hcode := hcode) (hseed := hseed)
        final choice last (final.frame.place q)
      listed (by
        intro he
        exact different (nativeFrame_place_injective final.frame
          (he.trans (return_terminal_position final body last))))
    obtain ⟨a, ha, allowed, writerSite⟩ :=
      return_prior_selectorWriter T c hc terminal ht final choice terminalSource
        (final.frame.place q) prior
    let writer := ((prevOf T c hc) a ha).source
    let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase)) need :=
      .selectPhaseZero root phase need zero final choice writer allowed
        output finalOwner finalSide finalParity finalFrame body last
        (writerSite.trans site.symm)
    refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
    · intro s hwriter
      change some writer = some s at hwriter
      cases hwriter
      exact ⟨a, ha, rfl⟩
    · intro s haux
      change s ∈ [AuthSource.selectReturn final choice] at haux
      have heq := List.mem_singleton.mp haux
      subst s
      exact ⟨terminal, ht, terminalSource⟩
  refine ⟨?_, ?_, ?_⟩
  · apply cover _ (Position.translate
      (columnOrigin final.word.bits.length (final.word.bits.length - 1)) (pos 31 18 1))
    · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
    · intro he
      rw [Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ (by omega)] at he
      have hz := congrFun he 2
      simp [Position.translate, pos] at hz
    · change (root.phaseFrame phase.val).place
          (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length
            ((root.phaseWord phase.val).bits.length - 1)) (pos 31 1 1)) = _
      rw [lengthEq, (show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg
          root.phaseFrame zero), Tile.Construction.Select.ReturnGuardGeometry.phaseZero_place,
        Tile.Construction.Select.ReturnGuardGeometry.shift_cap, finalFrame]
  · apply cover _ (pos (-1) 25 4)
    · exact Tile.Construction.Select.ReturnGuardGeometry.body_stop_mem _
    · intro he
      have hz := congrFun he 2
      simp [pos] at hz
    · change (root.phaseFrame phase.val).place (pos (-1) 8 4) = _
      rw [(show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
        Dispatch.Root.phaseFrame, Tile.Construction.Tower.PredCell.shift_place, finalFrame]
      congr 1
      funext axis
      fin_cases axis <;> norm_num [Position.translate, pos, Pi.add_apply]
  · intro column
    have hcolumn : column.val < final.word.bits.length := by
      rw [← lengthEq]
      exact column.isLt
    by_cases hfinal : column.val + 1 = final.word.bits.length
    · have hcolumnEq : column.val = final.word.bits.length - 1 := by omega
      apply cover _ (Position.translate
        (columnOrigin final.word.bits.length (final.word.bits.length - 1)) (pos 31 18 1))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
      · intro he
        rw [Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ (by omega)] at he
        have hz := congrFun he 2
        simp [Position.translate, pos] at hz
      · change (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val + 1 = (root.phaseWord phase.val).bits.length)))) = _
        simp only [lengthEq, hfinal, decide_true]
        rw [(show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
            Tile.Construction.Select.ReturnGuardGeometry.phaseZero_place,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_final, hcolumnEq, finalFrame]
    · apply cover _ (Position.translate
        (columnOrigin final.word.bits.length column.val) (pos 31 19 0))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_nonfinal_exit_mem _ _ (by omega)
      · intro he
        rw [Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ hcolumn] at he
        have hy := congrFun he 1
        simp [Position.translate, pos] at hy
      · change (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val + 1 = (root.phaseWord phase.val).bits.length)))) = _
        simp only [lengthEq, hfinal, decide_false]
        rw [(show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
            Tile.Construction.Select.ReturnGuardGeometry.phaseZero_place,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_nonfinal, finalFrame]

/-- The actual return-written cases of the unchanged needs list. The tag
test is only a case split of its existing Kind, not an additional premise. -/
theorem phaseZero_return_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.cbp phase)))
    (kind : match need.kind with | .exit _ _ | .cap | .stop => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need) := by
  have covers := phaseZero_return_covers T c hc root phase zero binding
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact covers.2.2 column
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact covers.1
    · exact covers.2.1
    · exact kind.elim

/-- Indexed interface consumed by EntryRecipeCover, for every exit, cap,
or stop index of the actual phase-zero entry strip. -/
theorem phaseZero_return_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
      | .exit _ _ | .cap | .stop => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  exact phaseZero_return_mem_cover T c hc root phase zero binding _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

#print axioms phaseZero_return_covers
#print axioms phaseZero_return_mem_cover
#print axioms phaseZero_return_branch
#print axioms exit_output_length
#print axioms phaseZero_bits
#print axioms return_terminal_position

end
end Tile.Construction.Select.PhaseZeroReturnCover
