/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.Infix
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.Replay

@[expose] public section


/-!
# Compressing finite production blocks

An omega construction is often obtained first as a sequence of finite
production blocks.  A block may be reflexive: for example, a synchronized
source round can consume placements that lie entirely on discarded shores of
a window splice.  Such blocks cannot be used directly as the steps of an
`OmegaSequence`, whose transitions are required to be genuine one-tile
attachments.

This module flattens the actual placement histories hidden in the finite
blocks.  If only finitely many placements occur, the boundary chain stabilizes
and its union is finitely produced.  If the cumulative placement count is
unbounded, the flattened history is compressed to one genuine attachment per
global time and therefore gives a strict `Nat`-indexed omega sequence.  Both
branches have the same pointwise-union result.
-/

namespace Tile
namespace ATAM
namespace System

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Structural facts about explicit placement histories -/

private theorem placementRun_append (S : System d Label)
    {first middle last : S.State} {left right : List S.Placement}
    (hleft : S.PlacementRun first left middle)
    (hright : S.PlacementRun middle right last) :
    S.PlacementRun first (left ++ right) last := by
  induction hleft with
  | nil => simpa using hright
  | @cons before finish placement rest enabled tail ih =>
      simp only [List.cons_append]
      exact PlacementRun.cons enabled (ih hright)

theorem placementRun_splitAt (S : System d Label)
    {first last : S.State} {placements : List S.Placement}
    (run : S.PlacementRun first placements last) (count : ℕ) :
    ∃ middle : S.State,
      S.PlacementRun first (placements.take count) middle ∧
        S.PlacementRun middle (placements.drop count) last := by
  induction run generalizing count with
  | @nil state =>
      refine ⟨state, ?_, ?_⟩
      · simpa using PlacementRun.nil _
      · simpa using PlacementRun.nil _
  | @cons before finish placement rest enabled tail ih =>
      cases count with
      | zero =>
          refine ⟨before, ?_, ?_⟩
          · simpa using PlacementRun.nil _
          · simpa using PlacementRun.cons enabled tail
      | succ count =>
          rcases ih count with ⟨middle, hleading, htrailing⟩
          exact ⟨middle, PlacementRun.cons enabled hleading, htrailing⟩

theorem placementRun_finish_unique (S : System d Label)
    {first leftFinish rightFinish : S.State}
    {placements : List S.Placement}
    (left : S.PlacementRun first placements leftFinish)
    (right : S.PlacementRun first placements rightFinish) :
    leftFinish = rightFinish := by
  induction left with
  | nil =>
      cases right
      rfl
  | @cons before leftFinish placement rest leftEnabled leftTail ih =>
      cases right with
      | @cons _ rightFinish _ _ rightEnabled rightTail =>
          have hnext :
              S.attachState before placement.position placement.tile leftEnabled =
                S.attachState before placement.position placement.tile rightEnabled := by
            apply Subtype.ext
            simp only [S.attachState_val]
          cases hnext
          exact ih rightTail

private theorem placementRun_unsnoc (S : System d Label)
    {first finish : S.State} {leading : List S.Placement}
    {last : S.Placement}
    (run : S.PlacementRun first (leading ++ [last]) finish) :
    ∃ middle : S.State,
      ∃ enabled : S.CanAttach middle last.position last.tile,
        S.PlacementRun first leading middle ∧
          finish = S.attachState middle last.position last.tile enabled := by
  rcases placementRun_splitAt S run leading.length with
    ⟨middle, hleading, hlast⟩
  have htake : (leading ++ [last]).take leading.length = leading := by simp
  have hdrop : (leading ++ [last]).drop leading.length = [last] := by simp
  rw [htake] at hleading
  rw [hdrop] at hlast
  cases hlast with
  | @cons _ finish _ _ enabled tail =>
      cases tail
      exact ⟨middle, enabled, hleading, rfl⟩

/-! ## Finite block chains and their immutable union -/

/-- A sequence of finite production blocks beginning at `initial`.

The block relation is reflexive, so consecutive boundary states may coincide.
The later compression counts the genuine placements inside the blocks rather
than treating every block index as a physical assembly step. -/
structure FiniteBlockChain (S : System d Label) (initial : S.State) where
  boundary : ℕ → S.State
  boundary_zero : boundary 0 = initial
  block : ∀ n, S.FiniteProduces (boundary n) (boundary (n + 1))

namespace FiniteBlockChain

variable {S : System d Label} {initial : S.State}

/-- A fixed chronological placement list selected from the `n`th finite
production block.  Classical choice only exposes a history already guaranteed
by `FiniteProduces`; it does not select a new transition. -/
noncomputable def blockPlacements
    (chain : FiniteBlockChain S initial) (n : ℕ) : List S.Placement :=
  Classical.choose
    (PlacementRun.exists_of_finiteProduces S (chain.block n))

/-- The selected list for a block is an exact explicit placement run between
the advertised boundary states. -/
theorem blockPlacements_isRun
    (chain : FiniteBlockChain S initial) (n : ℕ) :
    S.PlacementRun (chain.boundary n) (chain.blockPlacements n)
      (chain.boundary (n + 1)) :=
  Classical.choose_spec
    (PlacementRun.exists_of_finiteProduces S (chain.block n))

/-- All genuine placements in the blocks strictly before boundary `n`, in
chronological order. -/
def placementsBefore (chain : FiniteBlockChain S initial) : ℕ → List S.Placement
  | 0 => []
  | n + 1 => chain.placementsBefore n ++ chain.blockPlacements n

/-- No placement occurs before the zeroth block boundary. -/
@[simp]
theorem placementsBefore_zero (chain : FiniteBlockChain S initial) :
    chain.placementsBefore 0 = [] := rfl

/-- Advancing one block appends precisely that block's selected placement
history to the preceding flattened history. -/
@[simp]
theorem placementsBefore_succ (chain : FiniteBlockChain S initial) (n : ℕ) :
    chain.placementsBefore (n + 1) =
      chain.placementsBefore n ++ chain.blockPlacements n := rfl

/-- Flattening the first `n` blocks gives one explicit finite placement run
from the initial state to the `n`th boundary. -/
theorem placementsBefore_isRun
    (chain : FiniteBlockChain S initial) (n : ℕ) :
    S.PlacementRun initial (chain.placementsBefore n) (chain.boundary n) := by
  induction n with
  | zero =>
      rw [chain.boundary_zero]
      exact PlacementRun.nil initial
  | succ n ih =>
      rw [placementsBefore_succ]
      exact placementRun_append S ih (chain.blockPlacements_isRun n)

/-- Flattened placement histories grow by list prefix as more blocks are
included. -/
theorem placementsBefore_mono (chain : FiniteBlockChain S initial)
    {m n : ℕ} (h : m ≤ n) :
    chain.placementsBefore m <+: chain.placementsBefore n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step n h ih =>
      exact ih.trans (List.prefix_append
        (chain.placementsBefore n) (chain.blockPlacements n))

/-- Cumulative number of genuine one-tile attachments before boundary `n`.
Empty finite blocks contribute zero. -/
def emittedCount (chain : FiniteBlockChain S initial) (n : ℕ) : ℕ :=
  (chain.placementsBefore n).length

/-- Cumulative placement count is monotone in the block index. -/
theorem emittedCount_mono (chain : FiniteBlockChain S initial) :
    Monotone chain.emittedCount := by
  intro m n h
  exact (chain.placementsBefore_mono h).length_le

/-- The boundary raw assemblies form an immutable configuration chain. -/
def toOmegaChain (chain : FiniteBlockChain S initial) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (chain.boundary n).1
  mono_succ n := (chain.block n).isSubconfiguration S

/-- Pointwise union of all finite block-boundary assemblies. -/
noncomputable def limitRaw (chain : FiniteBlockChain S initial) :
    RawAssembly d (GluePort Label) :=
  chain.toOmegaChain.limit

/-- The chain contains unboundedly many genuine placements.  This condition
allows empty blocks but rules out eventual stabilization of the flattened
physical history. -/
def UnboundedPlacements (chain : FiniteBlockChain S initial) : Prop :=
  ∀ k, ∃ n, k ≤ chain.emittedCount n

/-! ## Strict compression of the unbounded branch -/

/-- First block boundary whose flattened history contains at least `k`
genuine placements. -/
noncomputable def coverIndex (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : ℕ :=
  Nat.find (hunbounded k)

/-- The selected covering boundary contains the requested placement prefix. -/
theorem le_emittedCount_coverIndex (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    k ≤ chain.emittedCount (chain.coverIndex hunbounded k) :=
  Nat.find_spec (hunbounded k)

/-- Canonical first `k` placements of an unbounded flattened block history. -/
noncomputable def compressedPlacements (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : List S.Placement :=
  (chain.placementsBefore (chain.coverIndex hunbounded k)).take k

/-- Any sufficiently long block boundary has the same first `k` flattened
placements as the canonical compressed prefix. -/
theorem compressedPlacements_eq_take (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) {k n : ℕ}
    (hkn : k ≤ chain.emittedCount n) :
    chain.compressedPlacements hunbounded k =
      (chain.placementsBefore n).take k := by
  have hcover : chain.coverIndex hunbounded k ≤ n :=
    Nat.find_min' (hunbounded k) hkn
  have hprefix := chain.placementsBefore_mono hcover
  have htake := hprefix.take k
  have hcoverLength :
      k ≤ (chain.placementsBefore (chain.coverIndex hunbounded k)).length := by
    exact chain.le_emittedCount_coverIndex hunbounded k
  have hnLength : k ≤ (chain.placementsBefore n).length := hkn
  apply htake.eq_of_length
  simp only [List.length_take]
  rw [Nat.min_eq_left hcoverLength, Nat.min_eq_left hnLength]

/-- The canonical compressed prefix contains exactly `k` placements. -/
theorem compressedPlacements_length (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    (chain.compressedPlacements hunbounded k).length = k := by
  unfold compressedPlacements
  rw [List.length_take, Nat.min_eq_left]
  exact chain.le_emittedCount_coverIndex hunbounded k

/-- The `(k+1)`st covering boundary supplies the next genuine flattened
placement. -/
noncomputable def compressedPlacement (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : S.Placement :=
  let history := chain.placementsBefore (chain.coverIndex hunbounded (k + 1))
  history[k]'(by
    have h := chain.le_emittedCount_coverIndex hunbounded (k + 1)
    change k + 1 ≤ history.length at h
    exact Nat.lt_of_succ_le h)

/-- Successive canonical prefixes differ by exactly the next genuine
placement; no empty finite block becomes a stuttering omega transition. -/
theorem compressedPlacements_succ (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    chain.compressedPlacements hunbounded (k + 1) =
      chain.compressedPlacements hunbounded k ++
        [chain.compressedPlacement hunbounded k] := by
  let history := chain.placementsBefore (chain.coverIndex hunbounded (k + 1))
  have hk : k < history.length := by
    have h := chain.le_emittedCount_coverIndex hunbounded (k + 1)
    change k + 1 ≤ history.length at h
    exact Nat.lt_of_succ_le h
  have hcurrent : chain.compressedPlacements hunbounded k = history.take k := by
    apply chain.compressedPlacements_eq_take hunbounded
    exact Nat.le_trans (Nat.le_succ k)
      (chain.le_emittedCount_coverIndex hunbounded (k + 1))
  have hnext : chain.compressedPlacements hunbounded (k + 1) =
      history.take (k + 1) := by
    exact chain.compressedPlacements_eq_take hunbounded
      (chain.le_emittedCount_coverIndex hunbounded (k + 1))
  rw [hnext, hcurrent]
  symm
  exact List.take_concat_get' history k hk

/-- State reached after the canonical first `k` flattened placements. -/
noncomputable def compressedState (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : S.State :=
  Classical.choose (by
    let n := chain.coverIndex hunbounded k
    rcases placementRun_splitAt S (chain.placementsBefore_isRun n) k with
      ⟨middle, hleading, _htrailing⟩
    exact ⟨middle, hleading⟩ :
      ∃ middle, S.PlacementRun initial
        (chain.compressedPlacements hunbounded k) middle)

/-- The compressed state is reached by exactly its canonical placement
prefix. -/
theorem compressedState_isRun (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    S.PlacementRun initial (chain.compressedPlacements hunbounded k)
      (chain.compressedState hunbounded k) :=
  Classical.choose_spec (by
    let n := chain.coverIndex hunbounded k
    rcases placementRun_splitAt S (chain.placementsBefore_isRun n) k with
      ⟨middle, hleading, _htrailing⟩
    exact ⟨middle, hleading⟩ :
      ∃ middle, S.PlacementRun initial
        (chain.compressedPlacements hunbounded k) middle)

/-- Consecutive compressed states are related by one genuine aTAM
attachment. -/
theorem compressedState_step (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    S.OneStep (chain.compressedState hunbounded k)
      (chain.compressedState hunbounded (k + 1)) := by
  have hrun : S.PlacementRun initial
      (chain.compressedPlacements hunbounded k ++
        [chain.compressedPlacement hunbounded k])
      (chain.compressedState hunbounded (k + 1)) := by
    rw [← chain.compressedPlacements_succ hunbounded k]
    exact chain.compressedState_isRun hunbounded (k + 1)
  rcases placementRun_unsnoc S hrun with
    ⟨middle, enabled, hleading, hfinish⟩
  have hmiddle : middle = chain.compressedState hunbounded k :=
    placementRun_finish_unique S hleading
      (chain.compressedState_isRun hunbounded k)
  subst middle
  rw [hfinish]
  exact S.canAttach_oneStep _ _ _ enabled

/-- Strict omega sequence obtained by deleting all empty finite blocks and
retaining every genuine flattened placement. -/
noncomputable def compressedRun (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) : S.OmegaSequence initial where
  state := chain.compressedState hunbounded
  start := by
    have hempty : chain.compressedPlacements hunbounded 0 = [] :=
      List.length_eq_zero_iff.mp
        (chain.compressedPlacements_length hunbounded 0)
    apply placementRun_finish_unique S
      (chain.compressedState_isRun hunbounded 0)
    simpa [hempty] using PlacementRun.nil initial
  step := chain.compressedState_step hunbounded

/-- Every block boundary occurs exactly at the compressed time equal to its
cumulative genuine-placement count. -/
theorem compressedRun_state_emittedCount
    (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (n : ℕ) :
    (chain.compressedRun hunbounded).state (chain.emittedCount n) =
      chain.boundary n := by
  apply placementRun_finish_unique S
    (chain.compressedState_isRun hunbounded (chain.emittedCount n))
  have hp : chain.compressedPlacements hunbounded (chain.emittedCount n) =
      chain.placementsBefore n := by
    rw [chain.compressedPlacements_eq_take hunbounded (Nat.le_refl _)]
    simp [emittedCount]
  rw [hp]
  exact chain.placementsBefore_isRun n

/-- Every compressed state is a prefix of some finite block boundary. -/
theorem compressedRun_state_le_some_boundary
    (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    ∃ n, Configuration.IsSubconfiguration
      ((chain.compressedRun hunbounded).state k).1
      (chain.boundary n).1 := by
  let n := chain.coverIndex hunbounded k
  rcases placementRun_splitAt S (chain.placementsBefore_isRun n) k with
    ⟨middle, hleading, htrailing⟩
  have hmiddle : middle = chain.compressedState hunbounded k := by
    apply placementRun_finish_unique S
    · exact hleading
    · exact chain.compressedState_isRun hunbounded k
  subst middle
  exact ⟨n, htrailing.isSubconfiguration S⟩

/-- The strict compressed omega run has exactly the pointwise union of the
finite block boundaries. -/
theorem compressedRun_limitRaw (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) :
    (chain.compressedRun hunbounded).limitRaw S = chain.limitRaw := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply (chain.compressedRun hunbounded).toOmegaChain S |>.limit_least
    intro k
    rcases chain.compressedRun_state_le_some_boundary hunbounded k with
      ⟨n, hstate⟩
    exact hstate.trans (chain.toOmegaChain.stage_le_limit n)
  · apply chain.toOmegaChain.limit_least
    intro n
    change Configuration.IsSubconfiguration (chain.boundary n).1
      ((chain.compressedRun hunbounded).limitRaw S)
    rw [← chain.compressedRun_state_emittedCount hunbounded n]
    exact (chain.compressedRun hunbounded).stage_le_limitRaw S
      (chain.emittedCount n)

/-! ## The finite-or-strict-omega dichotomy -/

private theorem monotone_nat_eventually_constant_of_bounded
    (f : ℕ → ℕ) (hmono : Monotone f) (bound : ℕ)
    (hbound : ∀ n, f n < bound) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  induction bound with
  | zero => exact (Nat.not_lt_zero _ (hbound 0)).elim
  | succ bound ih =>
      by_cases htop : ∃ N, f N = bound
      · rcases htop with ⟨N, hN⟩
        refine ⟨N, ?_⟩
        intro n hn
        apply Nat.le_antisymm
        · calc
            f n ≤ bound := Nat.lt_succ_iff.mp (hbound n)
            _ = f N := hN.symm
        · exact hmono hn
      · have hsmaller : ∀ n, f n < bound := by
          intro n
          have hle : f n ≤ bound := Nat.lt_succ_iff.mp (hbound n)
          have hne : f n ≠ bound := fun heq => htop ⟨n, heq⟩
          omega
        exact ih hsmaller

/-- If the flattened placement count is bounded, all boundary states are
eventually equal.  Empty blocks after the stabilization index are genuine
reflexive productions, not hidden omega stutters. -/
theorem boundary_eventually_constant_of_not_unbounded
    (chain : FiniteBlockChain S initial)
    (hbounded : ¬chain.UnboundedPlacements) :
    ∃ N, ∀ n, N ≤ n → chain.boundary n = chain.boundary N := by
  classical
  rw [UnboundedPlacements] at hbounded
  push Not at hbounded
  rcases hbounded with ⟨bound, hbound⟩
  rcases monotone_nat_eventually_constant_of_bounded chain.emittedCount
      chain.emittedCount_mono bound hbound with ⟨N, hcount⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hprefix := chain.placementsBefore_mono hn
  have hlists : chain.placementsBefore N = chain.placementsBefore n :=
    hprefix.eq_of_length (by
      change chain.emittedCount N = chain.emittedCount n
      exact (hcount n hn).symm)
  apply (placementRun_finish_unique S
    (chain.placementsBefore_isRun N) ?_).symm
  rw [hlists]
  exact chain.placementsBefore_isRun n

/-- In the bounded branch, one finite boundary is the exact pointwise union
of the whole block chain. -/
theorem exists_finite_limit_of_not_unbounded
    (chain : FiniteBlockChain S initial)
    (hbounded : ¬chain.UnboundedPlacements) :
    ∃ N, S.FiniteProduces initial (chain.boundary N) ∧
      (chain.boundary N).1 = chain.limitRaw := by
  rcases chain.boundary_eventually_constant_of_not_unbounded hbounded with
    ⟨N, hstable⟩
  refine ⟨N, (chain.placementsBefore_isRun N).toFiniteProduces S, ?_⟩
  apply Configuration.IsSubconfiguration.antisymm
  · exact chain.toOmegaChain.stage_le_limit N
  · apply chain.toOmegaChain.limit_least
    intro n
    rcases le_total n N with hn | hn
    · exact chain.toOmegaChain.mono hn
    · change Configuration.IsSubconfiguration (chain.boundary n).1
        (chain.boundary N).1
      rw [hstable n hn]
      exact Configuration.isSubconfiguration_refl _

/-- A finite block chain has either a finitely produced stabilized union or a
strict `Nat`-indexed omega run with that same union.  The alternatives are
classified by the cumulative number of actual one-tile placements, not by
the number of source blocks. -/
theorem finite_or_strictOmega_limit
    (chain : FiniteBlockChain S initial) :
    (∃ N, S.FiniteProduces initial (chain.boundary N) ∧
      (chain.boundary N).1 = chain.limitRaw) ∨
      (∃ run : S.OmegaSequence initial,
        run.limitRaw S = chain.limitRaw) := by
  classical
  by_cases hunbounded : chain.UnboundedPlacements
  · exact Or.inr ⟨chain.compressedRun hunbounded,
      chain.compressedRun_limitRaw hunbounded⟩
  · exact Or.inl (chain.exists_finite_limit_of_not_unbounded hunbounded)

/-- Paper-facing consequence: the immutable union of any finite production
block chain is a legal finite-or-omega production result of its initial
state. -/
theorem exists_produces_limit (chain : FiniteBlockChain S initial) :
    ∃ finish : S.State,
      S.Produces initial finish ∧ finish.1 = chain.limitRaw := by
  rcases chain.finite_or_strictOmega_limit with hfinite | homega
  · rcases hfinite with ⟨N, hproduce, hlimit⟩
    exact ⟨chain.boundary N, hproduce.toProduces S, hlimit⟩
  · rcases homega with ⟨run, hlimit⟩
    refine ⟨run.limitState S, ?_, ?_⟩
    · exact (show S.OmegaProduces initial (run.limitState S) from
        ⟨run, rfl⟩).toProduces S
    · exact hlimit

end FiniteBlockChain

end

end System
end ATAM
end Tile
