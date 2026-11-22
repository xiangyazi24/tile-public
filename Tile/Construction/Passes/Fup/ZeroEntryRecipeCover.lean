/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fup.ZeroReadCover
import Tile.Construction.Passes.Fup.ZeroExitCapCover
import Tile.Construction.Passes.Fup.FanParentCover
import Tile.Construction.Select.EntryRecipeCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ZeroEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource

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
    exact Tile.Construction.Passes.Fup.ZeroReadCover.fupZero_read_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | exit k final =>
    exact Tile.Construction.Passes.Fup.ZeroExitCapCover.fupZero_exit_cap_branch T c hc reg edge
        after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Passes.Fup.ZeroExitCapCover.fupZero_exit_cap_branch T c hc reg edge
        after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Passes.Fup.ZeroStopCover.fupZero_stop_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i kind
  | parent =>
    exact Tile.Construction.Passes.Fup.FanParentCover.fup_parent_branch (prevOf T c hc) reg edge
      after registered root 0 column piece first.1 first.2 i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root (.fup 0))) i
    have inStrip : (needs hcode hseed (.dispatch root (.fup 0))).get i ∈
        strip (root.fupWord 0) (root.fupFrame 0) := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

#check @fupZero_entry_cover
#print axioms fupZero_entry_cover

end
end Tile.Construction.Passes.Fup.ZeroEntryRecipeCover
