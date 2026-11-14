/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived partial result at source pin
6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf, an earlier draft: result79df1168f.
Verified by the designated CHECK: EXIT0, errors0, sorry0, standard axioms,
6.40s. Coverage: the actual phase-zero dispatch parent SourceCover branch.
This does not prove SourceRegistration, EntryRecipeCover or relative_extension.
-/
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarPredCell

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarPhaseZeroParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual terminal SELECT return ends at the already proved native
return-head cell. This is the source-list calculation already used by
R5StarPredCell.select_dispatch_predCell, isolated from a later child. -/
theorem selectReturn_last_position (final : SelectReturnRole)
    (body : final.extra = false)
    (last : final.index.val + 1 = final.moves.length) :
    final.position = final.frame.place (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hm : final.moves = final.exit.returnMoves := by
    unfold SelectReturnRole.moves
    exact if_neg (by simp [body])
  have hlast : (final.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold R5StarOutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← R5StarPredCell.bodyM_last (final.word.bits.length - 1)]
    cases (R5OutBtermLiftJ.bodyM (final.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [R5StarPredCell.return_position]
  have e := R5StarPredCell.getElem_congr_list hm
    (i := final.index.val) (j := final.index.val) rfl
    final.index.isLt (by omega)
  refine (congrArg (fun x => final.frame.place x.1) e).trans ?_
  exact congrArg final.frame.place
    (R5StarPredCell.cell_of_last hlast final.index.val last')

/-- The phase-zero entry-parent site is the actual preceding SELECT
return cell: the root frame is shifted upward by 17. -/
theorem selectReturn_phaseZero_parent_position
    (root : R5StarOutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (final : SelectReturnRole) (frame : final.frame = root.frame)
    (body : final.extra = false)
    (last : final.index.val + 1 = final.moves.length) :
    final.position =
      (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [selectReturn_last_position final body last]
  rw [zero, R5StarOutgoingSource.Dispatch.Root.phaseFrame,
    R5StarPredCell.shift_place, ← frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A genuine SourceCover of the phase-zero .parent need. Both dependencies
are the same terminal return actually registered in prev. No future SELECT
completion, replacement source, or assumed material cover is used. -/
theorem phaseZero_parent_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (root : R5StarOutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior prev root) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩) := by
  obtain ⟨selected, terminal, role, final, choice, hs, ht,
    selectedRef, selectedSource, terminalSource, take, word, writtenPrefixProof,
    output, body, last, owner, side, parity, frame,
    finalSide, finalParity, finalFrame⟩ := binding
  have finalOwner : final.word.sender = root.word.sender := by
    rw [← word]
    exact owner
  have seen : SeenBefore prev
      (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
        final choice) :=
    ⟨terminal, ht, terminalSource⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ :=
    .selectPhaseZero root phase _ zero final choice
      (.selectReturn final choice) ⟨rfl, rfl, rfl, rfl⟩
      output finalOwner finalSide finalParity finalFrame body last
      (selectReturn_phaseZero_parent_position root phase zero final finalFrame body last)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro s hs
    change some (AuthSource.selectReturn final choice) = some s at hs
    cases hs
    exact seen
  · intro s hs
    change s ∈ [AuthSource.selectReturn final choice] at hs
    have heq := List.mem_singleton.mp hs
    subst s
    exact seen

/-- The covered site is literally a member of the existing needs list,
not a substitute source cut or a newly introduced obligation. -/
theorem dispatch_parent_mem_needs
    (root : R5StarOutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) :
    (⟨.parent,
      (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ : Need) ∈
      needs hcode hseed (.dispatch root (.cbp phase)) := by
  simp only [needs, strip]
  exact List.mem_append_right _ (by simp)

/-- Indexed form consumed by EntryRecipeCover, for its phase-zero parent
need. The other need indices remain open. -/
theorem phaseZero_parent_index_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (root : R5StarOutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior prev root) :
    ∃ i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length,
      (needs hcode hseed (.dispatch root (.cbp phase))).get i =
        ⟨.parent,
          (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ ∧
      Nonempty (SourceCover prev (.dispatch root (.cbp phase))
        ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp
    (dispatch_parent_mem_needs (hcode := hcode) (hseed := hseed) root phase)
  refine ⟨i, hi, ?_⟩
  rw [hi]
  exact phaseZero_parent_cover prev root phase zero binding

/-- A parent-tagged member of the existing strip is its literal parent
need. The read/exit pairs and cap/stop entries cannot have that tag. -/
theorem strip_parent_eq (word : R5StarOutgoingSource.WordVersion)
    (frame : R5StarOutgoingSource.NativeFrame) {need : Need}
    (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

/-- The actual .parent branch for every index of the phase-zero entry
needs, in the precise SourceCover form requested by EntryRecipeCover. -/
theorem phaseZero_parent_branch {c : history.NonseedOccurrence}
    (prev : Prior history c) (root : R5StarOutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior prev root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      needs hcode hseed (.dispatch root (.cbp phase)) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact phaseZero_parent_cover prev root phase zero binding

end

#print axioms selectReturn_last_position
#print axioms selectReturn_phaseZero_parent_position
#print axioms phaseZero_parent_cover
#print axioms dispatch_parent_mem_needs
#print axioms phaseZero_parent_index_cover
#print axioms strip_parent_eq
#print axioms phaseZero_parent_branch

end Tile.Section4.Round3.R5StarPhaseZeroParentCover

