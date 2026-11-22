/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Verified by the designated CHECK; source-derived scoped result.
Actual later-FUP and FAN indexed stop SourceCover branches.
Pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Standalone aggregate; import this file only, not component copies.
The designated CHECK passed with public types and standard axiom output verified.
-/
import Tile.Construction.Tower.PredCell
import Tile.Construction.Passes.Fup.SeamTables
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Tower.BlockedOccupied

/-
Verified by the designated CHECK; source-derived scoped result.

The local membership consumes the existing pinned theorem
Tile.Construction.Passes.Fup.SeamTables.headGuard_placed. Its original proof is a kernel
decision in the source; this candidate does not repeat that decision,
evaluate a generated table, or manufacture a new membership premise.
Only the actual Dispatch.SourcePiece.fupHead list is used below.

The frame proof follows the recursive ofsAt definition, whose successor
recurses at the translated base. No closed-form offset is assumed.
No Lean invocation, build, axiom collection, or table evaluation was run.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.HeadStopGeometry

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

/-- The source offset recursion commutes with one additional generation.
This is induction on the existing definition, without table unfolding. -/
private theorem ofsAt_succ (u : Position 3) (n : Nat) :
    Tile.Construction.Passes.Fup.Stage.ofsAt u (n + 1) =
      Position.translate Tile.Construction.Passes.Fup.Seam.V
          (Tile.Construction.Passes.Fup.Stage.ofsAt u n) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
      change Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
          Tile.Construction.Passes.Fup.Seam.V u)
          (n + 1) =
        Position.translate Tile.Construction.Passes.Fup.Seam.V
          (Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
              Tile.Construction.Passes.Fup.Seam.V u) n)
      exact ih _

private theorem generation_place_succ (frame : NativeFrame) (n : Nat)
    (p : Position 3) :
    (frame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 (n + 1))).place p =
      (frame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 n)).place
        (Position.translate Tile.Construction.Passes.Fup.Seam.V p) := by
  rw [ofsAt_succ]
  simp only [Tile.Construction.Tower.PredCell.shift_place, Position.translate]
  congr 1
  abel

/-- Exact consecutive-pass frame transport, for any local position. -/
theorem fup_place_from_previous (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (p : Position 3) :
    (root.fupFrame current).place p =
      (root.fupFrame previous).place
        (Position.translate (pos 0 17 7) p) := by
  change (root.fupFirstFrame.shift
      (Tile.Construction.Passes.Fup.Stage.ofsAt 0 current.val)).place p = _
  rw [step]
  exact generation_place_succ root.fupFirstFrame previous.val p

/-- FAN is generation nine of the same offset recursion. -/
theorem fan_place_from_previous (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8) (p : Position 3) :
    root.fanFrame.place p =
      (root.fupFrame previous).place
        (Position.translate (pos 0 17 7) p) := by
  change (root.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 9)).place p =
    (root.fupFirstFrame.shift
      (Tile.Construction.Passes.Fup.Stage.ofsAt 0 previous.val)).place
        (Position.translate (pos 0 17 7) p)
  rw [last]
  exact generation_place_succ root.fupFirstFrame 8 p

private theorem shift_stop :
    Position.translate (pos 0 17 7) (pos (-1) 8 4) = pos (-1) 25 11 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

/-- The actual decoded, label-rendered FUP head contains the next
generation's stop. Label spelling changes no entry's lattice position. -/
theorem fupHead_stop_local_mem (root : Dispatch.Root) (previous : Fin 9) :
    pos (-1) 25 11 ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map Prod.fst := by
  obtain ⟨entry, member, cell⟩ :=
    Tile.Construction.Passes.Fup.SeamTables.headGuard_placed previous (root.fupParity previous)
  change entry.cell = ((-1 : Int), (25 : Int), (11 : Int)) at cell
  change pos (-1) 25 11 ∈
    (Dispatch.fupMoves root.side 0
      (Tile.Construction.Passes.Fup.RouteTables.headTable previous (root.fupParity previous))).map
        Prod.fst
  refine List.mem_map.mpr ⟨
    (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).1,
      Dispatch.fupTile root.side (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).2),
    List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
  change Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos entry.cell) = _
  rw [cell]
  funext axis
  fin_cases axis <;> rfl

private theorem fupHead_stop_mem (root : Dispatch.Root) (previous : Fin 9) :
    (root.fupFrame previous).place (pos (-1) 25 11) ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map
        (fun m => (root.fupFrame previous).place m.1) := by
  obtain ⟨move, member, point⟩ :=
    List.mem_map.mp (fupHead_stop_local_mem root previous)
  exact List.mem_map.mpr
    ⟨move, member, congrArg (root.fupFrame previous).place point⟩

/-- Literal membership needed by every later FUP entry stop. The only
relation supplied is the actual consecutive-pass index equation. -/
theorem fup_stop_head_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1) :
    (root.fupFrame current).place (pos (-1) 8 4) ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map
        (fun m => (root.fupFrame previous).place m.1) := by
  rw [fup_place_from_previous root previous current step, shift_stop]
  exact fupHead_stop_mem root previous

/-- Literal membership needed by the FAN entry stop, in the actual
head of FUP pass eight. No FAN completion or producer premise is used. -/
theorem fan_stop_head_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8) :
    root.fanFrame.place (pos (-1) 8 4) ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map
        (fun m => (root.fupFrame previous).place m.1) := by
  rw [fan_place_from_previous root previous last, shift_stop]
  exact fupHead_stop_mem root previous

end
end Tile.Construction.Passes.Fup.HeadStopGeometry

/-
Verified by the designated CHECK; source-derived scoped result.
Actual completed FUP-head predecessors for later FUP and FAN entries.
Pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
No Lean invocation or build. Earlier checkpoints are unchanged.
-/

set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fup_first_join_head {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (nonzero : current.val ≠ 0) (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fupStation root current column)) :
    ∃ previous : Fin 9, source = .fupHead root previous ∧
      current.val = previous.val + 1 := by
  cases join with
  | cbpFup root phase last exit key output c first => exact (nonzero rfl).elim
  | fupNext root pass c d step => omega
  | fupPass root previous current step c first => exact ⟨previous, rfl, step⟩

theorem fan_first_join_head {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fanStation root column)) :
    ∃ previous : Fin 9, source = .fupHead root previous ∧ previous.val = 8 := by
  cases join with
  | fupFan root previous last c first => exact ⟨previous, rfl, last⟩
  | fanNext root c d step => omega

theorem fup_entry_completed_head {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ previous : Fin 9, before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧
      current.val = previous.val + 1 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    obtain ⟨previous, hsource, hstep⟩ :=
      fup_first_join_head root current column nonzero firstColumn join
    exact ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fan_entry_completed_head {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ previous : Fin 9, before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧ previous.val = 8 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    obtain ⟨previous, hsource, hlast⟩ := fan_first_join_head root column firstColumn join
    exact ⟨previous, hsource, last, hlast⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fup_edge_completed_head (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ (before : Dispatch.Occurrence) (previous : Fin 9),
      source = .dispatch before ∧ before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧
      current.val = previous.val + 1 := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    obtain ⟨previous, hsource, hlast, hstep⟩ :=
      fup_entry_completed_head root current column piece nonzero firstColumn firstIndex successor
    exact ⟨before, previous, rfl, hsource, hlast, hstep⟩

theorem fan_edge_completed_head (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ (before : Dispatch.Occurrence) (previous : Fin 9),
      source = .dispatch before ∧ before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧ previous.val = 8 := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    obtain ⟨previous, hsource, hlast, hpass⟩ :=
      fan_entry_completed_head root column piece firstColumn firstIndex successor
    exact ⟨before, previous, rfl, hsource, hlast, hpass⟩

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_completed_head_predecessor {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (terminal : history.NonseedOccurrence) (ht : history.rank terminal < history.rank c)
      (final : Dispatch.Occurrence) (previous : Fin 9),
      (prev terminal ht).source = .dispatch final ∧
      final.source = .fupHead root previous ∧
      final.index.val + 1 = final.source.moves.length ∧
      current.val = previous.val + 1 := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨final, previous, hreg, hsource, hlast, hstep⟩ :=
      fup_edge_completed_head (.birth (history.rank c)) (prev parent hp).source after
        root current column piece nonzero firstColumn firstIndex edge
    exact ⟨parent, hp, final, previous, hreg, hsource, hlast, hstep⟩

theorem fan_completed_head_predecessor {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (terminal : history.NonseedOccurrence) (ht : history.rank terminal < history.rank c)
      (final : Dispatch.Occurrence) (previous : Fin 9),
      (prev terminal ht).source = .dispatch final ∧
      final.source = .fupHead root previous ∧
      final.index.val + 1 = final.source.moves.length ∧ previous.val = 8 := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨final, previous, hreg, hsource, hlast, hpass⟩ :=
      fan_edge_completed_head (.birth (history.rank c)) (prev parent hp).source after
        root column piece firstColumn firstIndex edge
    exact ⟨parent, hp, final, previous, hreg, hsource, hlast, hpass⟩

end
end Tile.Construction.Passes.Fup.FanStopCover

/-
Verified by the designated CHECK; source-derived scoped result.
Literal same-FUP-head writers. The physical-prefix descent follows the
accepted cp06 completed-return proof pattern, specialized to the distinct
actual fupHead source constructor. No CBP writer proof is claimed anew.
Original pin: 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
No builds, Lean, or axiom-output collection.
-/

set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A nonempty prior within a FUP head can only descend through a serial
edge in that exact same source. Pending refinements only target CBP stations. -/
theorem fupHead_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : after.source = .fupHead root pass)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Literal earlier writer in the exact registered FUP head, obtained by
strong rank descent through existing Tower EdgeData and dispatch_prior_step. -/
theorem fupHead_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9),
        final.source = .fupHead root pass →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .fupHead root pass ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass hpiece q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        have hsame := fupHead_prior_source root pass hpiece q hq successor
        have hbefore := hsame.trans hpiece
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass hbefore q hprior
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, hp, hparent, hbefore, hsite.symm⟩

/-- Every listed cell of the actual completed head has a registered writer
in that same head no later than its terminal. No assumed presence is used
by the final entry adapters: their listed-cell proof comes from the source. -/
theorem completed_fupHead_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : final.source = .fupHead root pass)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .fupHead root pass ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, hlt, hreg, hsource, hsite⟩ :=
      fupHead_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root pass piece q hprior
    exact ⟨a, ha, writer, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, piece, hcurrent.symm⟩

end
end Tile.Construction.Passes.Fup.FanStopCover

/-
Verified by the designated CHECK; source-derived scoped result.
Assembly after source geometry, actual predecessors, and same-head writers.
Import the aggregate rather than this standalone fragment.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanStopCover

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
variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ⟨.stop, (root.fupFrame current).place (pos (-1) 8 4)⟩) := by
  obtain ⟨terminal, ht, final, previous, hregistered, hpiece, hlast, hstep⟩ :=
    fup_completed_head_predecessor (prevOf T c hc) reg edgeData after registered
      root current column piece nonzero firstColumn firstIndex
  have listed : (root.fupFrame current).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.frame.place m.1) := by
    change (root.fupFrame current).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact Tile.Construction.Passes.Fup.HeadStopGeometry.fup_stop_head_mem root previous current
        hstep
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupHead_writer T terminal (hc ▸ ht) final hregistered
      root previous hpiece hlast ((root.fupFrame current).place (pos (-1) 8 4)) listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup current) writer.source := by
    rw [hsource]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup current))
      ⟨.stop, (root.fupFrame current).place (pos (-1) 8 4)⟩ :=
    .dispatchPrevious root (.fup current) _ writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem fan_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ⟨.stop, root.fanFrame.place (pos (-1) 8 4)⟩) := by
  obtain ⟨terminal, ht, final, previous, hregistered, hpiece, hlast, hpass⟩ :=
    fan_completed_head_predecessor (prevOf T c hc) reg edgeData after registered
      root column piece firstColumn firstIndex
  have listed : root.fanFrame.place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.frame.place m.1) := by
    change root.fanFrame.place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact Tile.Construction.Passes.Fup.HeadStopGeometry.fan_stop_head_mem root previous hpass
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupHead_writer T terminal (hc ▸ ht) final hregistered
      root previous hpiece hlast (root.fanFrame.place (pos (-1) 8 4)) listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root .fan writer.source := by
    rw [hsource]
    exact ⟨rfl, hpass⟩
  let recipe : Recipe code hcode hseed (.dispatch root .fan)
      ⟨.stop, root.fanFrame.place (pos (-1) 8 4)⟩ :=
    .dispatchPrevious root .fan _ writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

private theorem strip_stop_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .stop) :
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · rfl
    · cases kind

/-- Exact indexed stop branch for all later FUP passes, retaining the
actual immediately preceding pass rather than a same-root source guess. -/
theorem fup_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length)
    (kind : ((needs hcode hseed (.dispatch root (.fup current))).get i).kind = .stop) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.fup current))).get i ∈
      needs hcode hseed (.dispatch root (.fup current)) := List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.fup current))).get i ∈
      strip (root.fupWord current) (root.fupFrame current) := by
    simpa only [needs] using member
  rw [strip_stop_eq _ _ inStrip kind]
  exact fup_stop_cover T c hc reg edgeData after registered
    root current column piece nonzero firstColumn firstIndex

/-- Exact indexed FAN stop branch from the actual completed FUP pass 8. -/
theorem fan_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : ((needs hcode hseed (.dispatch root .fan)).get i).kind = .stop) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have member : (needs hcode hseed (.dispatch root .fan)).get i ∈
      needs hcode hseed (.dispatch root .fan) := List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root .fan)).get i ∈
      strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  rw [strip_stop_eq _ _ inStrip kind]
  exact fan_stop_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex

#print axioms fup_completed_head_predecessor
#print axioms fan_completed_head_predecessor
#print axioms fupHead_prior_writer
#print axioms completed_fupHead_writer
#print axioms fup_stop_cover
#print axioms fan_stop_cover
#check @fup_stop_branch
#print axioms fup_stop_branch
#check @fan_stop_branch
#print axioms fan_stop_branch

end
end Tile.Construction.Passes.Fup.FanStopCover
