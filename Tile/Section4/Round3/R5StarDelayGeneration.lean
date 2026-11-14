/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOutgoingSource

@[expose] public section


/-! # The DELAY generation bound on the static outgoing source graph

`docs/r5-outgoing-envelope-proof.md` §3 (CP37 OUTGOING-ACTUAL-PREFIX-ENVELOPE §6.2).

A `DelayRun` carries its original word `w` and its generation `g`; its key is
the source DELAY control's key on `stageRow w g` from `passStart g`
(`run_key_eq`: this is literally `DelayStructuralWord.passKey w g`). By
`DelayStructuralWord.stage_stop`, when `w` has a true head and length `≥ 2`,
every generation below `G = phasePass (|w| - 1)` ends idle or in a nonfinal
deposit, and generation `G` ends in the final deposit, which is neither idle
nor `continuing`.

The only source edges that raise a generation are the `delayIdle` and
`delayTail` handoffs (to `run.next`); every DELAY entry from TRAVEL or TDM has
generation `0`; joins and serial edges keep the run. Hence the property

  `DelayBounded ctx`: a DELAY context whose original word has a true head and
  length `≥ 2` has generation `≤ G`

holds at every outgoing entry (`delayBounded_of_not_delay`) and is closed under
every `SourceSuccessor` edge (`delayBounded_step`). No history is involved. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarDelayGeneration
open Tile.Section4.U4
open R5StarOutgoingSource

/-- The outgoing source evaluator on the DELAY control is the DELAY word run. -/
theorem bitRun_delay_eq : ∀ (s : DelayStructuralControl.DState) (w : List Bool),
    bitRun DelayStructuralControl.delta s w = DelayStructuralWord.run s w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun, DelayStructuralWord.run, bitRun_delay_eq _ w]

/-- A DELAY run's key is the stage key of its original word and generation. -/
theorem run_key_eq (run : DelayRun) :
    run.key = DelayStructuralWord.passKey run.original.bits run.generation := by
  unfold DelayRun.key DelayRun.finalState DelayStructuralWord.passKey
  simp only [Engine.finalState, Engine.delta, Engine.initial, DelayRun.word, DelayRun.initial]
  exact congrArg (fun x => DelayStructuralControl.keyOf x.2) (bitRun_delay_eq _ _)

/-- The last generation of a DELAY stage on word `w`. -/
def lastGeneration (w : List Bool) : ℕ := DelayTransducer.phasePass (w.length - 1)

/-- The premise of `stage_stop`: a true head and at least two bits. -/
def Stoppable (w : List Bool) : Prop := w.head? = some true ∧ 2 ≤ w.length

/-- At the last generation the key is the final deposit. -/
theorem key_last (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation = lastGeneration run.original.bits) :
    run.key = .deposit (lastGeneration run.original.bits % 32) true false true := by
  rw [run_key_eq, hg]
  exact (DelayStructuralWord.stage_stop _ hw.1 hw.2).2

/-- An idle key is not the last generation. -/
theorem lt_of_idle (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) {phase : ℕ}
    (hk : run.key = .idle phase) : run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

/-- A continuing key is not the last generation. -/
theorem lt_of_continuing (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits)
    (hk : DelayStructuralWest.continuing run.key = true) :
    run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

/-- **The DELAY bound on one run context.** -/
def DelayBounded (ctx : RunContext) : Prop :=
  ∀ run : DelayRun, ctx.kind = .delay run → Stoppable run.original.bits →
    run.generation ≤ lastGeneration run.original.bits

theorem delayBounded_of_not_delay {ctx : RunContext}
    (h : ∀ run : DelayRun, ctx.kind ≠ .delay run) : DelayBounded ctx :=
  fun run hk _ => absurd hk (h run)

/-- A generation-zero DELAY entry is bounded. -/
theorem delayBounded_entry (word : WordVersion) (run : DelayRun) (h0 : run.generation = 0) :
    DelayBounded ⟨word, .delay run⟩ := by
  intro run' hk _
  cases hk
  rw [h0]
  exact Nat.zero_le _

/-- `run.next` keeps the original word. -/
theorem next_original (run : DelayRun) : run.next.original = run.original := rfl

/-- The DELAY handoff to the next generation keeps the bound. -/
theorem delayBounded_next (run : DelayRun)
    (hlt : Stoppable run.original.bits → run.generation < lastGeneration run.original.bits) :
    DelayBounded ⟨run.next.word, .delay run.next⟩ := by
  intro run' hk hw
  cases hk
  exact hlt hw

/-- Every handoff target context is DELAY-bounded when the source is. -/
theorem delayBounded_handoff {piece : SourcePiece} {frame frame' : NativeFrame}
    {ctx : RunContext}
    (hpiece : DelayBounded piece.context)
    (h : piece.handoff frame = some (.outgoing ctx frame')) : DelayBounded ctx := by
  cases piece with
  | bterm word side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | lift1 word p key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | copy word p pass mode =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h <;>
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | travelRoute word p mode key live =>
      simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at h
      split at h
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_entry _ _ rfl
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_next run (fun hw => lt_of_idle run hw (hpiece run rfl hw) key)
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_next run
        (fun hw => lt_of_continuing run hw (hpiece run rfl hw) continuing)
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · cases h
  | tdmRoute word pass mode p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_entry _ _ rfl
  | tdnRoute word pass p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · cases h
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
      simp [SourcePiece.handoff] at h

/-- **Closure**: every outgoing source edge keeps `DelayBounded`. -/
theorem delayBounded_step {parent child : Occurrence} (edge : SourceSuccessor parent child)
    (h : DelayBounded parent.source.context) : DelayBounded child.source.context := by
  cases edge.graph with
  | serial source _ _ _ => rw [← source]; exact h
  | pending _ _ refine _ =>
      unfold PendingRefinement at refine
      split at refine
      · rename_i hc
        intro run hk _
        rw [hc] at hk
        simp [SourcePiece.context] at hk
      · exact refine.elim
  | join join _ _ _ _ => rw [← join.context_eq]; exact h
  | handoff target _ _ _ => exact delayBounded_handoff h target

/-! ## The premise `Stoppable` at the two DELAY entries

A DELAY entry's original word is a TRAVEL TERM output (`travelReceiver`) or a
TDM pass-3 output (`tdmRoute`). Every engine keeps the length, the TDM passes
copy, and the TRAVEL header state echoes the leading bit. So `Stoppable` of a
DELAY entry is `Stoppable` of the TRAVEL input word that produced it. -/

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

theorem tdm_bitRun (j : Fin 3) :
    ∀ (s : (Engine.tdm j).State) (w : List Bool), (bitRun (Engine.tdm j).delta s w).1 = w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun]
    rw [tdm_bitRun j _ w]
    rfl

theorem tdm_output (j : Fin 3) (w : List Bool) : Engine.output (.tdm j) w = w :=
  tdm_bitRun j _ w

/-- The TRAVEL header state writes the bit it reads. -/
theorem travel_output_head (mode : TravelTrvR5Key.Mode) (b : Bool) (w : List Bool) :
    (Engine.output (.travel mode) (b :: w)).head? = some b := by
  simp only [Engine.output, bitRun, Engine.delta, Engine.initial, List.head?_cons]
  cases mode <;> cases b <;> rfl

theorem stoppable_travel_output (mode : TravelTrvR5Key.Mode) {w : List Bool}
    (hw : Stoppable w) : Stoppable (Engine.output (.travel mode) w) := by
  obtain ⟨hh, hl⟩ := hw
  match w, hh with
  | b :: w', hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact ⟨travel_output_head mode true w', by rw [output_length]; exact hl⟩

/-- **The DELAY entry from TRAVEL** has a stoppable original word when the
TRAVEL input word is stoppable. -/
theorem stoppable_travel_delay {word : WordVersion} {p : DelayStructuralControl.Parity}
    {mode : TravelTrvR5Key.Mode} {key : TravelTrvR5Key.Key} {live}
    {frame frame' : NativeFrame} {run : DelayRun}
    (h : (SourcePiece.travelRoute word p mode key live).handoff frame =
      some (.outgoing ⟨run.word, .delay run⟩ frame'))
    (hw : Stoppable word.bits) : Stoppable run.original.bits := by
  simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at h
  split at h <;> simp only [HandoffTarget.outgoing.injEq, RunContext.mk.injEq] at h
  · cases h.1.2
  · obtain ⟨⟨-, hk⟩, -⟩ := h
    cases hk
    exact stoppable_travel_output mode hw
  · cases h.1.2
  · cases h.1.2

/-- **The DELAY entry from TDM pass 3** keeps the TDM word. -/
theorem stoppable_tdm_delay {word : WordVersion} {pass : Fin 3} {mode p : Bool}
    {frame frame' : NativeFrame} {run : DelayRun}
    (h : (SourcePiece.tdmRoute word pass mode p).handoff frame =
      some (.outgoing ⟨run.word, .delay run⟩ frame'))
    (hw : Stoppable word.bits) : Stoppable run.original.bits := by
  simp only [SourcePiece.handoff] at h
  split_ifs at h <;> simp only [Option.some.injEq, HandoffTarget.outgoing.injEq,
    RunContext.mk.injEq] at h
  · cases h.1.2
  · obtain ⟨⟨-, hk⟩, -⟩ := h
    cases hk
    simp only [WordVersion.write, SourcePiece.output, tdm_output]
    exact hw

/-- **The DELAY generation bound** for every occurrence reachable from
DELAY-bounded entries: if the original word has a true head and length
`≥ 2`, the current generation is at most `phasePass (|w| - 1)`. -/
theorem generation_le {occ : Occurrence} (h : DelayBounded occ.source.context)
    {run : DelayRun} (hk : occ.source.context.kind = .delay run)
    (hw : Stoppable run.original.bits) :
    run.generation ≤ lastGeneration run.original.bits :=
  h run hk hw

end Tile.Section4.Round3.R5StarDelayGeneration

#print axioms Tile.Section4.Round3.R5StarDelayGeneration.run_key_eq
#print axioms Tile.Section4.Round3.R5StarDelayGeneration.delayBounded_handoff
#print axioms Tile.Section4.Round3.R5StarDelayGeneration.delayBounded_step
#print axioms Tile.Section4.Round3.R5StarDelayGeneration.generation_le
#print axioms Tile.Section4.Round3.R5StarDelayGeneration.stoppable_travel_delay
#print axioms Tile.Section4.Round3.R5StarDelayGeneration.stoppable_tdm_delay
