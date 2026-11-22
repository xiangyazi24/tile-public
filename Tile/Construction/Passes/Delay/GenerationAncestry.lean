/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.Lineage
import Tile.Construction.Passes.Delay.StripWriters

/-!
# Earlier DELAY generations of an actual DELAY run are actual

An actual registered occurrence of DELAY run `R` at a positive generation descends, through
same-piece steps and joins of its own generation, to the generation entry, whose parent is the
completed generation exit (idle or continuing tail) of `R`'s previous generation
(`prev_generation`).  Iterating, every earlier generation of `R` has an actual completed exit
(`gen_exit`), and an earlier deposit generation has an actual completed deposit piece
(`deposit_writer`, through the tail's rejoin).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GenerationAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingPassWriters

/-- The generation-exit pieces of one DELAY run. -/
def GenExit (R : DelayRun) (s : SourcePiece) : Prop :=
  (∃ (phase : Nat) (key : R.key = .idle phase), s = .delayIdle R phase key) ∨
  (∃ (dep : ∃ phase bit first final, R.key = .deposit phase bit first final)
    (cont : Tile.Construction.Passes.Delay.West.continuing R.key = true), s = .delayTail R dep cont)

theorem genExit_kind {R : DelayRun} {s : SourcePiece} (h : GenExit R s) :
    s.context.kind = .delay R := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- A handoff into a DELAY context is a generation-zero entry or a generation exit. -/
theorem handoff_delay {piece : SourcePiece} {frame frame' : NativeFrame} {ctx : RunContext}
    (h : piece.handoff frame = some (.outgoing ctx frame')) (R : DelayRun)
    (hk : ctx.kind = .delay R) :
    R.generation = 0 ∨ ∃ R' : DelayRun, GenExit R' piece ∧ R'.next = R := by
  cases piece with
  | bterm word side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
  | lift1 word p key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
  | copy word p pass mode =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h <;>
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
  | travelRoute word p mode key live =>
      simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at h
      split at h
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
        exact Or.inl rfl
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
      exact Or.inr ⟨run, Or.inl ⟨phase, key, rfl⟩, rfl⟩
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
      exact Or.inr ⟨run, Or.inr ⟨deposit, continuing, rfl⟩, rfl⟩
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · cases h
  | tdmRoute word pass mode p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
        exact Or.inl rfl
  | tdnRoute word pass p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · cases h
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
      simp [SourcePiece.handoff] at h

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Previous generation.** -/
theorem prev_generation {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (R : DelayRun), r.source.context.kind = .delay R → 0 < R.generation →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
          (y : Occurrence) (R' : DelayRun),
          (T.1 a (lt_trans ha hp)).source = .outgoing y ∧ GenExit R' y.source ∧
          y.index.val + 1 = (y.source.moves y.frame.turn).length ∧ R'.next = R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered R hk hg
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
        rw [kind] at hk
        cases hk
      | outgoing previous _ successor =>
        have below : ∀ (r' : Occurrence), r'.source.context = r.source.context →
            (T.1 parent (lt_trans earlier hp)).source = .outgoing r' →
            ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
              (y : Occurrence) (R' : DelayRun),
              (T.1 a (lt_trans ha hp)).source = .outgoing y ∧ GenExit R' y.source ∧
              y.index.val + 1 = (y.source.moves y.frame.turn).length ∧ R'.next = R := by
          intro r' hctx hr'
          obtain ⟨a, ha, y, R', hy, hex, hl, hnext⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl r' hr' R
              (by rw [hctx]; exact hk) hg
          exact ⟨a, lt_trans ha earlier, y, R', hy, hex, hl, hnext⟩
        cases hgraph : successor.graph with
        | serial source _ _ _ =>
          exact below previous (by rw [source]) hparent
        | pending _ _ refine _ =>
          unfold PendingRefinement at refine
          split at refine
          · rename_i hc
            rw [hc] at hk
            simp [SourcePiece.context] at hk
          · exact refine.elim
        | join join _ _ _ _ =>
          exact below previous join.context_eq hparent
        | handoff target last _ _ =>
          rcases handoff_delay target R hk with h0 | ⟨R', hex, hnext⟩
          · omega
          · exact ⟨parent, earlier, previous, R', hparent, hex, last, hnext⟩

theorem next_with (R' : DelayRun) (R : DelayRun) (h : R'.next = R) (g : Nat)
    (hg : R'.generation = g) : R' = { R with generation := g } := by
  subst h hg
  rfl

/-- **Earlier generation exits.** -/
theorem gen_exit {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (d : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N)
      (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (R : DelayRun), r.source.context.kind = .delay R →
      ∀ g : Nat, g + 1 + d = R.generation →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
          (y : Occurrence),
          (T.1 a (lt_trans ha hp)).source = .outgoing y ∧
          GenExit { R with generation := g } y.source ∧
          y.index.val + 1 = (y.source.moves y.frame.turn).length := by
  intro d
  induction d with
  | zero =>
    intro p hp r registered R hk g hg
    obtain ⟨a, ha, y, R', hy, hex, hl, hnext⟩ :=
      prev_generation T _ p hp rfl r registered R hk (by omega)
    have hR' : R'.generation = g := by
      have := congrArg DelayRun.generation hnext
      simp only [DelayRun.next] at this
      omega
    rw [next_with R' R hnext g hR'] at hex
    exact ⟨a, ha, y, hy, hex, hl⟩
  | succ d ih =>
    intro p hp r registered R hk g hg
    obtain ⟨a, ha, y, R', hy, hex, hl, hnext⟩ :=
      prev_generation T _ p hp rfl r registered R hk (by omega)
    have hR' : R'.generation = g + 1 + d := by
      have := congrArg DelayRun.generation hnext
      simp only [DelayRun.next] at this
      omega
    obtain ⟨a', ha', y', hy', hex', hl'⟩ :=
      ih a (lt_trans ha hp) y hy R' (genExit_kind hex) g hR'.symm
    have e : ({ R' with generation := g } : DelayRun) = { R with generation := g } := by
      subst hnext
      rfl
    rw [e] at hex'
    exact ⟨a', lt_trans ha' ha, y', hy', hex', hl'⟩

/-- **Earlier deposit pieces.** An earlier deposit generation of an actual DELAY run has an
actual completed deposit piece. -/
theorem deposit_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (R : DelayRun) (hk : r.source.context.kind = .delay R)
    (g : Nat) (hg : g < R.generation)
    (ph : Nat) (bit first final : Bool)
    (hkey : ({ R with generation := g } : DelayRun).key = .deposit ph bit first final) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence) (dep : ∃ phase bit first final,
        ({ R with generation := g } : DelayRun).key = .deposit phase bit first final),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      b.source = .delayNew { R with generation := g } dep ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length := by
  obtain ⟨a, ha, y, hy, hex, -⟩ :=
    gen_exit T (R.generation - g - 1) p hp r registered R hk g (by omega)
  rcases hex with ⟨phase, key, hs⟩ | ⟨dep, cont, hs⟩
  · rw [hkey] at key
    cases key
  · have hnot : NotOutStation y.source := by rw [hs]; trivial
    obtain ⟨a0, ha0, y0, h0, s0, f0, i0⟩ :=
      piece_index_writer T _ a (lt_trans ha hp) rfl y hy hnot 0 (Nat.zero_le _)
    obtain ⟨a1, ha1, b, h1, join, -, last⟩ :=
      join_writer T a0 (lt_of_le_of_lt ha0 (lt_trans ha hp)) y0 h0 (s0 ▸ hnot) i0
        (fun h => by simp only [IsEntry, s0, hs] at h)
    rw [s0, hs] at join
    have hb : b.source = .delayNew { R with generation := g } dep := by
      generalize hbs : b.source = bs at join
      cases join with
      | delayRejoin => rfl
    exact ⟨a1, lt_trans ha1 (lt_of_le_of_lt ha0 ha), b, dep, h1, hb, last⟩

#print axioms genExit_kind
#print axioms handoff_delay
#print axioms prev_generation
#print axioms next_with
#print axioms gen_exit
#print axioms deposit_writer

end Tile.Construction.Passes.Delay.GenerationAncestry
