/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fup.FanReadCover
import Tile.Construction.Passes.Fup.ZeroEntryRecipeCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanEntryRecipeCover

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

/-- All unchanged need kinds for all nine actual FUP passes. The zero
pass uses its complete family; later passes retain their actual previous
head and station writers through the checked branch producers. -/
theorem fup_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  by_cases zero : current.val = 0
  · have passZero : current = 0 := Fin.ext zero
    subst current
    exact Tile.Construction.Passes.Fup.ZeroEntryRecipeCover.fupZero_entry_cover T c hc reg edge
      after registered entry root column piece i
  · have first : column.val = 0 ∧ after.index.val = 0 := by
      simpa only [registered, IsEntry, piece] using entry
    cases kind : ((needs hcode hseed (.dispatch root (.fup current))).get i).kind with
    | read k bit =>
      exact Tile.Construction.Passes.Fup.FanReadCover.fup_read_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i (by rw [kind]; trivial)
    | exit k final =>
      exact Tile.Construction.Passes.Fup.FanExitCapCover.fup_exit_cap_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i (by rw [kind]; trivial)
    | cap =>
      exact Tile.Construction.Passes.Fup.FanExitCapCover.fup_exit_cap_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i (by rw [kind]; trivial)
    | stop =>
      exact Tile.Construction.Passes.Fup.FanStopCover.fup_stop_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i kind
    | parent =>
      exact Tile.Construction.Passes.Fup.FanParentCover.fup_parent_branch (prevOf T c hc) reg edge
        after registered root current column piece first.1 first.2 i kind
    | cut =>
      have member := List.get_mem (needs hcode hseed (.dispatch root (.fup current))) i
      have inStrip : (needs hcode hseed (.dispatch root (.fup current))).get i ∈
          strip (root.fupWord current) (root.fupFrame current) := by
        simpa only [needs] using member
      exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- Every unchanged FAN need is supplied by the actual previous FUP-eight
writer or the actual raw parent, with no assumed source-cover receipt. -/
theorem fan_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have first : column.val = 0 ∧ after.index.val = 0 := by
    simpa only [registered, IsEntry, piece] using entry
  cases kind : ((needs hcode hseed (.dispatch root .fan)).get i).kind with
  | read k bit =>
    exact Tile.Construction.Passes.Fup.FanReadCover.fan_read_branch T c hc reg edge after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | exit k final =>
    exact Tile.Construction.Passes.Fup.FanExitCapCover.fan_exit_cap_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Passes.Fup.FanExitCapCover.fan_exit_cap_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Passes.Fup.FanStopCover.fan_stop_branch T c hc reg edge after registered
      root column piece first.1 first.2 i kind
  | parent =>
    exact Tile.Construction.Passes.Fup.FanParentCover.fan_parent_branch (prevOf T c hc) reg edge
      after registered root column piece first.1 first.2 i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root .fan)) i
    have inStrip : (needs hcode hseed (.dispatch root .fan)).get i ∈
        strip root.fanWord root.fanFrame := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- The complete FUP family for every pass, in the original stage/entry
binders. The exact stage equality transports the entire dependent needs
family, preserving the caller's original index and actual source root. -/
theorem fup_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (root : Dispatch.Root) (current : Fin 9)
    (hstage : stage reg.source = some (.dispatch root (.fup current)))
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.dispatch _ (.fup _)) => true | _ => false) hstage
  cases registered : reg.source with
  | dispatch after =>
    cases hs : after.source
    case fupStation actualRoot actualPass column =>
      have same : (Stage.dispatch actualRoot (.fup actualPass) : Stage code) =
          .dispatch root (.fup current) := by
        simpa only [registered, stage_dispatch, hs, dStage, Option.some.injEq] using hstage
      have actualCover := fup_entry_cover T c hc reg edge
        after registered entry actualRoot actualPass column hs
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

/-- The complete FAN family in the original EntryRecipeCover binders. -/
theorem fan_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (root : Dispatch.Root)
    (hstage : stage reg.source = some (.dispatch root .fan))
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.dispatch _ .fan) => true | _ => false) hstage
  cases registered : reg.source with
  | dispatch after =>
    cases hs : after.source
    case fanStation actualRoot column =>
      have same : (Stage.dispatch actualRoot .fan : Stage code) = .dispatch root .fan := by
        simpa only [registered, stage_dispatch, hs, dStage, Option.some.injEq] using hstage
      have actualCover := fan_entry_cover T c hc reg edge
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

#check @fup_family_cover
#check @fan_family_cover
#print axioms fup_entry_cover
#print axioms fan_entry_cover
#print axioms fup_family_cover
#print axioms fan_family_cover

end
end Tile.Construction.Passes.Fup.FanEntryRecipeCover
