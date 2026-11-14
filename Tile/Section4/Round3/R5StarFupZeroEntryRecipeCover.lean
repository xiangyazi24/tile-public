/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFupZeroReadCover
import Tile.Section4.Round3.R5StarFupZeroExitCapCover
import Tile.Section4.Round3.R5StarFupFanParentCover
import Tile.Section4.Round3.R5StarSelectEntryRecipeCover

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFupZeroEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep R5StarOutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every unchanged FUP.0 need has its actual earlier source recipe.
The original entry predicate supplies the zero column and source index. -/
theorem fupZero_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) := by
  have first : column.val = 0 ∧ after.index.val = 0 := by
    simpa only [registered, IsEntry, piece] using entry
  cases kind : ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind with
  | read k bit =>
    exact R5StarFupZeroReadCover.fupZero_read_branch T c hc reg edge after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | exit k final =>
    exact R5StarFupZeroExitCapCover.fupZero_exit_cap_branch T c hc reg edge after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | cap =>
    exact R5StarFupZeroExitCapCover.fupZero_exit_cap_branch T c hc reg edge after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | stop =>
    exact R5StarFupZeroStopCover.fupZero_stop_branch T c hc reg edge after registered
      root column piece first.1 first.2 i kind
  | parent =>
    exact R5StarFupFanParentCover.fup_parent_branch (prevOf T c hc) reg edge
      after registered root 0 column piece first.1 first.2 i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root (.fup 0))) i
    have inStrip : (needs hcode hseed (.dispatch root (.fup 0))).get i ∈
        strip (root.fupWord 0) (root.fupFrame 0) := by
      simpa only [needs] using member
    exact False.elim (R5StarSelectEntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- The complete FUP.0 family under the original EntryRecipeCover binders.
The actual source and zero pass are derived from the exact stage equality;
the whole dependent needs family retains the requested original index. -/
theorem fupZero_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (root : Dispatch.Root)
    (hstage : stage reg.source = some (.dispatch root (.fup 0)))
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.dispatch _ (.fup _)) => true | _ => false) hstage
  cases registered : reg.source with
  | dispatch after =>
    cases hs : after.source
    case fupStation actualRoot actualPass column =>
      have same : (Stage.dispatch actualRoot (.fup actualPass) : Stage code) =
          .dispatch root (.fup 0) := by
        simpa only [registered, stage_dispatch, hs, dStage, Option.some.injEq] using hstage
      have passNumber := congrArg (fun target : Stage code => match target with
        | .dispatch _ (.fup pass) => pass.val | _ => 1) same
      change actualPass.val = 0 at passNumber
      have passZero : actualPass = 0 := Fin.ext passNumber
      subst actualPass
      have actualCover := fupZero_entry_cover T c hc reg edge
        after registered entry actualRoot column hs
      have transport := congrArg (fun target : Stage code =>
        ∀ j : Fin (needs hcode hseed target).length,
          Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get j))) same
      exact (Eq.mp transport actualCover) i
    all_goals simp only [registered, IsEntry, hs] at entry
    all_goals simp [registered, stage_dispatch, hs, dStage] at tag
  | receiver context role => cases role <;> simp [registered, stage] at tag
  | selectStation after choice => simp [registered, stage] at tag
  | selectReturn after choice => simp [registered, stage] at tag
  | outgoing after => simp [registered, stage] at tag

#check @fupZero_entry_cover
#check @fupZero_family_cover
#print axioms fupZero_entry_cover
#print axioms fupZero_family_cover

end
end Tile.Section4.Round3.R5StarFupZeroEntryRecipeCover
