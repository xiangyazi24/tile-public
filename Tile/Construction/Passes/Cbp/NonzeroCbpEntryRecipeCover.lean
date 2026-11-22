/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.NonzeroCbpReadCover
import Tile.Construction.Passes.Cbp.NonzeroCbpParentCover
import Tile.Construction.Select.EntryRecipeCover

set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource
noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}
variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- All five need kinds of an actual nonzero CBP entry. The original
entry predicate supplies its zero column and source index internally. -/
theorem nonzero_cbp_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source=.dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : after.source=.cbpStation root phase column trace)
    (nonzero : phase.val≠0)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have first : column.val=0 ∧ after.index.val=0 := by
    simpa only [registered,IsEntry,piece] using entry
  cases kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
  | read k bit =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReadCover.nonzero_cbp_read_branch T c hc reg edge
        after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | exit k final =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.nonzero_cbp_return_branch T c hc reg
        edge after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.nonzero_cbp_return_branch T c hc reg
        edge after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.nonzero_cbp_return_branch T c hc reg
        edge after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | parent =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpParentCover.cbp_nonzero_parent_branch
        (prevOf T c hc) reg edge
      after registered root phase column trace piece nonzero first.1 first.2 i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root (.cbp phase))) i
    have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
        strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- The complete nonzero CBP family in the original EntryRecipeCover
binders. Its actual source is recovered from stage and entry, and the
whole dependent needs family is transported along the exact stage equality. -/
theorem nonzero_cbp_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1)) (nonzero : phase.val≠0)
    (hstage : stage reg.source=some (.dispatch root (.cbp phase)))
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.dispatch _ (.cbp _)) => true | _ => false) hstage
  cases registered : reg.source with
  | dispatch after =>
    cases hs : after.source
    case cbpStation actualRoot actualPhase column trace =>
      have same : (Stage.dispatch actualRoot (.cbp actualPhase) : Stage code)=
          .dispatch root (.cbp phase) := by
        simpa only [registered,stage_dispatch,hs,dStage,Option.some.injEq] using hstage
      have phaseNumber := congrArg (fun target : Stage code => match target with
        | .dispatch _ (.cbp p) => p.val | _ => 0) same
      change actualPhase.val=phase.val at phaseNumber
      have actualNonzero : actualPhase.val≠0 := by omega
      have actualCover := nonzero_cbp_entry_cover T c hc reg edge after registered entry
        actualRoot actualPhase column trace hs actualNonzero
      have transport := congrArg (fun target : Stage code =>
        ∀ j : Fin (needs hcode hseed target).length,
          Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get j))) same
      exact (Eq.mp transport actualCover) i
    all_goals simp only [registered,IsEntry,hs] at entry
    all_goals simp [registered,stage_dispatch,hs,dStage] at tag
  | receiver context role => cases role <;> simp [registered,stage] at hstage
  | selectStation after choice => simp [registered,stage] at hstage
  | selectReturn after choice => simp [registered,stage] at hstage
  | outgoing after => simp [registered,stage] at hstage

#check @nonzero_cbp_family_cover
#print axioms nonzero_cbp_entry_cover
#print axioms nonzero_cbp_family_cover

end
end Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover
