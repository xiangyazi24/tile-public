/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.PhaseZeroReadCover
import Tile.Construction.Select.PhaseZeroReturnCover
import Tile.Construction.Select.EntryRecipeCover

set_option autoImplicit false
namespace Tile.Construction.Select.PhaseZeroEntryRecipeCover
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

/-- The checked five phase-zero need kinds cover every literal index of
its unchanged CBP strip, retaining the actual selected-root receipts. -/
theorem phaseZero_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (zero : phase.val=0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  cases kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
  | read column bit =>
    exact Tile.Construction.Select.PhaseZeroReadCover.phaseZero_read_branch T c hc root phase zero
        binding i
      (by rw [kind]; trivial)
  | exit column final =>
    exact Tile.Construction.Select.PhaseZeroReturnCover.phaseZero_return_branch T c hc root phase
        zero binding i
      (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Select.PhaseZeroReturnCover.phaseZero_return_branch T c hc root phase
        zero binding i
      (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Select.PhaseZeroReturnCover.phaseZero_return_branch T c hc root phase
        zero binding i
      (by rw [kind]; trivial)
  | parent =>
    exact Tile.Construction.Select.PhaseZeroParentCover.phaseZero_parent_branch (prevOf T c hc)
      root phase zero binding i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root (.cbp phase))) i
    have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
        strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- The root retained by a registered dispatch stage is the root of its
actual source piece, including every native return and head piece. -/
theorem dispatch_root_of_stage (after : Dispatch.Occurrence) (root : Dispatch.Root)
    (phase : DispatchPhase root)
    (hstage : stage (code := code) (hcode := hcode) (hseed := hseed)
      (.dispatch after)=some (.dispatch root phase)) : after.source.root=root := by
  rw [stage_dispatch] at hstage
  cases hs : after.source <;> simp_all [dStage,Dispatch.SourcePiece.root]

/-- The phase-zero CBP family in the original EntryRecipeCover binders.
The existing selected-root hypothesis supplies the prior binding at the
actual registered dispatch; no binding is added to the caller contract. -/
theorem phaseZero_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (selected : ∀ d : Dispatch.Occurrence, reg.source=.dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (zero : phase.val=0)
    (hstage : stage reg.source=some (.dispatch root (.cbp phase)))
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  cases registered : reg.source with
  | dispatch after =>
    have binding := selected after registered
    have hr := dispatch_root_of_stage after root (.cbp phase)
      (by simpa only [registered] using hstage)
    rw [hr] at binding
    exact phaseZero_entry_cover T c hc root phase zero binding i
  | receiver context role => cases role <;> simp [registered,stage] at hstage
  | selectStation after choice => simp [registered,stage] at hstage
  | selectReturn after choice => simp [registered,stage] at hstage
  | outgoing after => simp [registered,stage] at hstage

#check @phaseZero_family_cover
#print axioms phaseZero_entry_cover
#print axioms dispatch_root_of_stage
#print axioms phaseZero_family_cover

end
end Tile.Construction.Select.PhaseZeroEntryRecipeCover
