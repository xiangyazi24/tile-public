/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.StripWriters
import Tile.Construction.Passes.Tdm.StripWriters
import Tile.Construction.Passes.Delay.FinalStripWriters
import Tile.Construction.Passes.Fan.OutReadStopCover

/-!
# Every need of an actual outgoing stage entry is covered

The raw parent of an actual outgoing entry is a FAN gate
(`Tile.Construction.Passes.Fan.OutReadStopCover`) or an ordinary completed handoff gate
(`Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_entry_handoff`).  An ordinary gate is
one of the handoff pieces; each has its same-pass strip writers (`gate_strip_writers`), except the
final DELAY gate, whose turned strip is written by the deposits of its run
(`Tile.Construction.Passes.Delay.FinalStripWriters`).  The parent need is the gate's own last cell.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Same-pass strip writers of every ordinary handoff gate.** -/
theorem gate_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame))
    (notFinal : ∀ (run : DelayRun) (dep : ∃ phase bit first final,
      run.key = .deposit phase bit first final), gate.source ≠ .delayNew run dep) :
    StripWriters T p hp gate context frame := by
  cases hs : gate.source with
  | bterm word side odd exit =>
    exact Tile.Construction.Passes.Out.StripWriters.bterm_strip_writers T p hp gate registered word
        side odd exit hs
      last context frame target
  | lift1 word parity key live =>
    exact Tile.Construction.Passes.Lift.CopyStripWriters.lift_strip_writers T p hp gate registered
        word parity key
      live hs last context frame target
  | copy word parity pass mode =>
    exact Tile.Construction.Passes.Lift.CopyStripWriters.copy_strip_writers T p hp gate registered
        word parity pass
      mode hs last context frame target
  | travelRoute word parity mode key live =>
    exact Tile.Construction.Travel.StripWriters.travel_strip_writers T p hp gate registered word
        parity mode
      key live hs last context frame target
  | delayIdle run phase key =>
    exact Tile.Construction.Passes.Delay.StripWriters.idle_strip_writers T p hp gate registered run
        phase key hs
      last context frame target
  | delayTail run deposit continuing =>
    exact Tile.Construction.Passes.Delay.StripWriters.tail_strip_writers T p hp gate registered run
        deposit
      continuing hs last context frame target
  | delayNew run deposit => exact (notFinal run deposit hs).elim
  | tdmRoute word pass mode parity =>
    exact Tile.Construction.Passes.Tdm.StripWriters.tdm_strip_writers T p hp gate registered word
        pass mode parity
      hs last context frame target
  | tdnRoute word pass parity =>
    exact Tile.Construction.Passes.Tdn.StripWriters.tdn_strip_writers T p hp gate registered word
        pass parity hs
      last context frame target
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
    rw [hs] at target
    simp [SourcePiece.handoff] at target

/-- **Outgoing entry cover.** -/
theorem outgoing_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (hreg : reg.source = .outgoing after) (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  by_cases parent : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent
  · exact Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_parent_branch (prevOf T c hc)
      reg hedge after hreg
      entry i parent
  rcases Tile.Construction.Passes.Fan.OutgoingExitCapCover.outgoing_actual_parent (prevOf T c hc)
      reg hedge after
      hreg with ⟨a, ha, before, hb, successor⟩ | ⟨g, hg, gate, hgate, successor⟩
  · have entry' : IsEntry (code := code) (hcode := hcode) (hseed := hseed)
        (AuthSource.outgoing after) := hreg ▸ entry
    obtain ⟨target, last⟩ := Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_entry_handoff
        entry' successor
    by_cases final : ∃ (run : DelayRun) (dep : ∃ phase bit first final,
        run.key = .deposit phase bit first final), before.source = .delayNew run dep
    · obtain ⟨run, dep, hs⟩ := final
      exact Tile.Construction.Passes.Delay.FinalStripWriters.delay_final_entry_cover T c hc reg
          hedge after hreg entry
        a ha before hb run dep hs target last i
    · have notFinal : ∀ (run : DelayRun) (dep : ∃ phase bit first final,
          run.key = .deposit phase bit first final), before.source ≠ .delayNew run dep :=
        fun run dep h => final ⟨run, dep, h⟩
      exact ordinary_entry_cover T c hc reg hedge after hreg entry a ha before hb target last
        (gate_strip_writers T a (hc ▸ ha) before hb last _ _ target notFinal) i
  · exact Tile.Construction.Passes.Fan.OutReadStopCover.fan_nonparent_cover T c hc after g hg gate
      hgate successor _
      (List.get_mem _ i) parent

#print axioms gate_strip_writers
#print axioms outgoing_entry_cover

end Tile.Construction.Passes.Out.OutgoingEntryCover
