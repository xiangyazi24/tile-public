/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingPassWriters
import Tile.Construction.Passes.Fan.OutgoingExitCapCover

/-!
# Actual DELAY lineages are stoppable and bounded

Every actual registered outgoing occurrence of a tower carries `DelayReady` of its run context:

* `DelayBounded` (the generation bound,
  `Tile.Construction.Passes.Delay.Generation.delayBounded_step`);
* every DELAY run context has a stoppable original word (true head, length `≥ 2`);
* every TDM run context has a stoppable word.

The only producers of DELAY and TDM contexts are live TRAVEL routes (`live_stoppable`: a live
final TRAVEL key forces a true header and at least two bits, from the literal header rows and
the false-header sink), TDM routes (which copy their word) and DELAY generation handoffs (which
keep the original word).  FAN dispatch produces OUT contexts only.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Lineage

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Delay.Generation

/-- The DELAY readiness of a run context. -/
def DelayReady (ctx : RunContext) : Prop :=
  DelayBounded ctx ∧
  (∀ run : DelayRun, ctx.kind = .delay run → Stoppable run.original.bits) ∧
  (∀ (pass : Fin 3) (mode p : Bool), ctx.kind = .tdm pass mode p → Stoppable ctx.word.bits)

theorem ready_of_kind {ctx : RunContext}
    (hd : ∀ run : DelayRun, ctx.kind ≠ .delay run)
    (ht : ∀ (pass : Fin 3) (mode p : Bool), ctx.kind ≠ .tdm pass mode p) : DelayReady ctx :=
  ⟨delayBounded_of_not_delay hd, fun run hk => absurd hk (hd run),
    fun pass mode p hk => absurd hk (ht pass mode p)⟩

private abbrev sinkState : Tile.Construction.Travel.TrvControl.State := ⟨11, by decide⟩

private theorem header_not_live (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.TrvControl.finalKey (Tile.Construction.Travel.TrvControl.initial
        mode) ≠ some (.live key) := by
  cases mode <;> cases key <;> decide

private theorem sink_not_live (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.TrvControl.finalKey sinkState ≠ some (.live key) := by
  cases key <;> decide

private theorem one_not_live (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Travel.TrvControl.step (Tile.Construction.Travel.TrvControl.initial mode)
          true) ≠ some (.live key) := by
  cases mode <;> cases key <;> decide

/-- **A live TRAVEL route reads a stoppable word.** -/
theorem live_stoppable (mode : Tile.Construction.Travel.TrvKey.Mode) (w : List Bool)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w) =
        some (.live key)) :
    Stoppable w := by
  match w with
  | [] => exact (header_not_live mode key live).elim
  | false :: rest =>
    have hs := Tile.Construction.Passes.Delay.HandoffEntry.false_header_prefix_sink mode
        (false :: rest)
      (false :: rest).length rfl (by simp)
    have e : Engine.finalState (.travel mode) (false :: rest) =
        Engine.stateAt (.travel mode) (false :: rest) (false :: rest).length := by
      simp only
          [Engine.finalState, Engine.stateAt, Tile.Construction.Passes.Out.OutgoingSource.controlAt,
          List.take_length]
    rw [e, hs] at live
    exact (sink_not_live key live).elim
  | [true] => exact (one_not_live mode key live).elim
  | true :: b :: rest => exact ⟨rfl, by simp⟩

/-- Every handoff target of a ready source is ready. -/
theorem ready_handoff {piece : SourcePiece} {frame frame' : NativeFrame} {ctx : RunContext}
    (hpiece : DelayReady piece.context)
    (h : piece.handoff frame = some (.outgoing ctx frame')) : DelayReady ctx := by
  refine ⟨delayBounded_handoff hpiece.1 h, ?_⟩
  cases piece with
  | bterm word side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | lift1 word p key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | copy word p pass mode =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h <;>
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | travelRoute word p mode key live =>
      have hw := stoppable_travel_output mode (live_stoppable mode word.bits key live)
      simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at h
      split at h
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨fun run hk => ?_, fun _ _ _ hk => by cases hk⟩
        cases hk
        exact hw
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ _ => hw⟩
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨fun run' hk => ?_, fun _ _ _ hk => by cases hk⟩
      cases hk
      exact hpiece.2.1 run rfl
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨fun run' hk => ?_, fun _ _ _ hk => by cases hk⟩
      cases hk
      exact hpiece.2.1 run rfl
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
      · cases h
  | tdmRoute word pass mode p =>
      have hw : Stoppable word.bits := hpiece.2.2 pass mode p rfl
      have hout : (word.write (SourcePiece.tdmRoute word pass mode p).output).bits = word.bits := by
        simp only [WordVersion.write, SourcePiece.output, tdm_output]
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨fun run hk => (by cases hk), fun _ _ _ _ => ?_⟩
        rw [hout]; exact hw
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨fun run hk => ?_, fun _ _ _ hk => by cases hk⟩
        cases hk
        rw [hout]; exact hw
  | tdnRoute word pass p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
      · cases h
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
      simp [SourcePiece.handoff] at h

/-- **Closure**: every outgoing source edge keeps `DelayReady`. -/
theorem ready_step {parent child : Occurrence} (edge : SourceSuccessor parent child)
    (h : DelayReady parent.source.context) : DelayReady child.source.context := by
  cases edge.graph with
  | serial source _ _ _ => rw [← source]; exact h
  | pending _ _ refine _ =>
      unfold PendingRefinement at refine
      split at refine
      · rename_i hc
        apply ready_of_kind
        · intro run hk; rw [hc] at hk; simp [SourcePiece.context] at hk
        · intro pass mode p hk; rw [hc] at hk; simp [SourcePiece.context] at hk
      · exact refine.elim
  | join join _ _ _ _ => rw [← join.context_eq]; exact h
  | handoff target _ _ _ => exact ready_handoff h target

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Actual DELAY readiness.** -/
theorem delay_ready {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r → DelayReady r.source.context := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        obtain ⟨_, _, _, _, _, kind, _⟩ :=
          Tile.Construction.Passes.Fan.OutgoingExitCapCover.fan_outgoing_join_data successor
        apply ready_of_kind
        · intro run hk; rw [kind] at hk; cases hk
        · intro pass mode p hk; rw [kind] at hk; cases hk
      | outgoing previous _ successor =>
        exact ready_step successor
          (ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
            previous hparent)

/-- Actual DELAY runs are stoppable and bounded. -/
theorem delay_run_ready {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (run : DelayRun) (hk : r.source.context.kind = .delay run) :
    Stoppable run.original.bits ∧ run.generation ≤ lastGeneration run.original.bits := by
  have h := delay_ready T _ p hp rfl r registered
  have hw := h.2.1 run hk
  exact ⟨hw, h.1 run hk hw⟩

#print axioms ready_of_kind
#print axioms live_stoppable
#print axioms ready_handoff
#print axioms ready_step
#print axioms delay_ready
#print axioms delay_run_ready

end Tile.Construction.Passes.Delay.Lineage
