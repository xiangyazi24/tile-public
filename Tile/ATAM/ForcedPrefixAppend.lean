/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.ForcedPrefix
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section


/-! # Concatenation of same-system forced prefixes

Retain the left state table and the right successor states, identifying only
the common endpoint. This preserves both exact frontiers and broad-production
consequences, including zero-length prefixes.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace ForcedPrefix

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} {M N : ℕ}

/-!
The state table keeps all left states and then the right successors:

  a 0, ..., a (last M), b 1, ..., b (last N).

Its natural append length is (M + 1) + N. The public length is
M + N + 1, so transport only the Fin index, not the result type.
-/

def appendState {α : Type*}
    (a : Fin (M + 1) → α) (b : Fin (N + 1) → α)
    (i : Fin (M + N + 1)) : α :=
  Fin.append a (fun j : Fin N => b j.succ)
    (Fin.cast (Nat.succ_add M N).symm i)

theorem appendState_castAdd {α : Type*}
    (a : Fin (M + 1) → α) (b : Fin (N + 1) → α)
    (i : Fin (M + 1)) :
    appendState a b
        (Fin.cast (Nat.succ_add M N) (Fin.castAdd N i)) = a i := by
  change Fin.append a (fun j : Fin N => b j.succ)
    (Fin.castAdd N i) = a i
  exact Fin.append_left a (fun j : Fin N => b j.succ) i

theorem appendState_natAdd {α : Type*}
    (a : Fin (M + 1) → α) (b : Fin (N + 1) → α)
    (hjoin : a (Fin.last M) = b 0)
    (i : Fin (N + 1)) :
    appendState a b (Fin.natAdd M i) = b i := by
  cases i using Fin.cases with
  | zero =>
      have hi :
          Fin.natAdd M (0 : Fin (N + 1)) =
            Fin.cast (Nat.succ_add M N)
              (Fin.castAdd N (Fin.last M)) := by
        apply Fin.ext
        simp
      rw [hi, appendState_castAdd]
      exact hjoin
  | succ j =>
      unfold appendState
      have hi :
          Fin.cast (Nat.succ_add M N).symm (Fin.natAdd M j.succ) =
            Fin.natAdd (M + 1) j := by
        apply Fin.ext
        change M + (j.val + 1) = (M + 1) + j.val
        omega
      rw [hi, Fin.append_right]

/-- Concatenate two forced prefixes in the same system, identifying their
shared endpoint/start state. No frontier at the new endpoint is required. -/
def append
    (left : ForcedPrefix S M)
    (right : ForcedPrefix S N)
    (hjoin : left.state (Fin.last M) = right.state 0) :
    ForcedPrefix S (M + N) := by
  let st : Fin (M + N + 1) → S.State :=
    appendState left.state right.state
  have hL (j : Fin (M + 1)) :
      st (Fin.cast (Nat.succ_add M N) (Fin.castAdd N j)) =
        left.state j :=
    appendState_castAdd left.state right.state j
  have hR (j : Fin (N + 1)) :
      st (Fin.natAdd M j) = right.state j :=
    appendState_natAdd left.state right.state hjoin j
  refine
    { state := st
      pos := Fin.append left.pos right.pos
      tile := Fin.append left.tile right.tile
      legal := ?_
      next := ?_
      unique := ?_ }
  · intro i
    refine Fin.addCases (fun j : Fin M => ?_)
      (fun j : Fin N => ?_) i
    · have hs : st ((Fin.castAdd N j).castSucc) =
          left.state j.castSucc := hL j.castSucc
      simpa only [hs, Fin.append_left] using left.legal j
    · have hs : st ((Fin.natAdd M j).castSucc) =
          right.state j.castSucc := hR j.castSucc
      simpa only [hs, Fin.append_right] using right.legal j
  · intro i
    apply Subtype.ext
    rw [S.attachState_val]
    refine Fin.addCases (fun j : Fin M => ?_)
      (fun j : Fin N => ?_) i
    · have hs : st ((Fin.castAdd N j).castSucc) =
          left.state j.castSucc := hL j.castSucc
      have ht : st ((Fin.castAdd N j).succ) =
          left.state j.succ := hL j.succ
      simpa only [hs, ht, Fin.append_left] using
        (left.state_succ_raw j).symm
    · have hs : st ((Fin.natAdd M j).castSucc) =
          right.state j.castSucc := hR j.castSucc
      have ht : st ((Fin.natAdd M j).succ) =
          right.state j.succ := hR j.succ
      simpa only [hs, ht, Fin.append_right] using
        (right.state_succ_raw j).symm
  · intro i p t
    refine Fin.addCases (fun j : Fin M => ?_)
      (fun j : Fin N => ?_) i
    · have hs : st ((Fin.castAdd N j).castSucc) =
          left.state j.castSucc := hL j.castSucc
      simpa only [hs, Fin.append_left] using left.unique j p t
    · have hs : st ((Fin.natAdd M j).castSucc) =
          right.state j.castSucc := hR j.castSucc
      simpa only [hs, Fin.append_right] using right.unique j p t

variable (left : ForcedPrefix S M) (right : ForcedPrefix S N)
variable (hjoin : left.state (Fin.last M) = right.state 0)

/-- Every left stage, including the shared endpoint, is retained. -/
@[simp] theorem append_state_castAdd (i : Fin (M + 1)) :
    (append left right hjoin).state
        (Fin.cast (Nat.succ_add M N) (Fin.castAdd N i)) =
      left.state i :=
  appendState_castAdd left.state right.state i

/-- Every right stage, including its start, occurs at offset M. -/
@[simp] theorem append_state_natAdd (i : Fin (N + 1)) :
    (append left right hjoin).state (Fin.natAdd M i) =
      right.state i :=
  appendState_natAdd left.state right.state hjoin i

/-- Concatenation preserves the initial state of the left trace. -/
@[simp] theorem append_state_zero :
    (append left right hjoin).state 0 = left.state 0 := by
  have hi :
      (0 : Fin (M + N + 1)) =
        Fin.cast (Nat.succ_add M N)
          (Fin.castAdd N (0 : Fin (M + 1))) := by
    apply Fin.ext
    simp
  rw [hi, append_state_castAdd]

/-- Concatenation ends at the last state of the right trace. -/
@[simp] theorem append_state_last :
    (append left right hjoin).state (Fin.last (M + N)) =
      right.state (Fin.last N) := by
  have hi :
      Fin.last (M + N) = Fin.natAdd M (Fin.last N) := by
    apply Fin.ext
    rfl
  rw [hi, append_state_natAdd]

/-- Exact union of the two sets of recorded states, not a disjoint union. -/
@[simp] theorem append_mem_iff (s : S.State) :
    (append left right hjoin).Mem s ↔ left.Mem s ∨ right.Mem s := by
  constructor
  · rintro ⟨i, hs⟩
    revert hs
    refine Fin.addCases (m := M) (n := N + 1) (fun j : Fin M => ?_)
      (fun j : Fin (N + 1) => ?_) i
    · intro hs
      exact Or.inl ⟨j.castSucc,
        hs.trans (append_state_castAdd left right hjoin j.castSucc)⟩
    · intro hs
      exact Or.inr ⟨j,
        hs.trans (append_state_natAdd left right hjoin j)⟩
  · rintro (⟨i, hs⟩ | ⟨j, hs⟩)
    · exact ⟨Fin.cast (Nat.succ_add M N) (Fin.castAdd N i),
        hs.trans (append_state_castAdd left right hjoin i).symm⟩
    · exact ⟨Fin.natAdd M j,
        hs.trans (append_state_natAdd left right hjoin j).symm⟩

/-- The requested seed-rooted statement, retaining the appended endpoint
literally in the conclusion. -/
theorem append_all_runs
    (hstart : left.state 0 = S.seedState) :
    ∀ finish : S.State, S.Producible finish →
      (append left right hjoin).Mem finish ∨
        S.Produces
          ((append left right hjoin).state (Fin.last (M + N)))
          finish := by
  intro finish hfinish
  exact (append left right hjoin).mem_or_beyond_of_producible
    ((append_state_zero left right hjoin).trans hstart) hfinish

include hjoin in
/-- The same conclusion with both membership and the endpoint simplified. -/
theorem append_all_runs_split
    (hstart : left.state 0 = S.seedState)
    {finish : S.State} (hfinish : S.Producible finish) :
    (left.Mem finish ∨ right.Mem finish) ∨
      S.Produces (right.state (Fin.last N)) finish := by
  simpa only [append_mem_iff, append_state_last] using
    append_all_runs left right hjoin hstart finish hfinish

/-!
Raw monotonicity for broad production. This proof handles both constructors
of Produces directly, rather than assuming a broad monotonicity theorem
name that is not supplied by Sequence.lean.
-/

private theorem produces_raw_mono
    {before finish : S.State} (h : S.Produces before finish) :
    Configuration.IsSubconfiguration before.1 finish.1 := by
  rcases h with hfinite | homega
  · change Relation.ReflTransGen S.OneStep before finish at hfinite
    induction hfinite with
    | refl =>
        exact Configuration.isSubconfiguration_refl _
    | tail _ hstep ih =>
        exact ih.trans (hstep.isSubconfiguration S)
  · rcases homega with ⟨run, rfl⟩
    have hzero := run.stage_le_limitRaw S 0
    rw [run.start] at hzero
    exact hzero

/-- Keep exact membership/production and add the associated raw containment
facts. In particular, the second branch is more than mere containment. -/
theorem mem_or_beyond_with_subconfiguration
    {K : ℕ} (P : ForcedPrefix S K)
    (hstart : P.state 0 = S.seedState)
    {finish : S.State} (hfinish : S.Producible finish) :
    (∃ i : Fin (K + 1),
      finish = P.state i ∧
        Configuration.IsSubconfiguration finish.1 (P.state i).1) ∨
    (S.Produces (P.state (Fin.last K)) finish ∧
      Configuration.IsSubconfiguration
        (P.state (Fin.last K)).1 finish.1) := by
  rcases P.mem_or_beyond_of_producible hstart hfinish with hmem | hbeyond
  · rcases hmem with ⟨i, rfl⟩
    exact Or.inl ⟨i, rfl, Configuration.isSubconfiguration_refl _⟩
  · exact Or.inr ⟨hbeyond, produces_raw_mono hbeyond⟩

/-- The requested geometric form: below some recorded stage, or extending
the endpoint as a raw configuration. -/
theorem subconfiguration_or_extends_of_producible
    {K : ℕ} (P : ForcedPrefix S K)
    (hstart : P.state 0 = S.seedState)
    {finish : S.State} (hfinish : S.Producible finish) :
    (∃ i : Fin (K + 1),
      Configuration.IsSubconfiguration finish.1 (P.state i).1) ∨
    Configuration.IsSubconfiguration
      (P.state (Fin.last K)).1 finish.1 := by
  rcases mem_or_beyond_with_subconfiguration P hstart hfinish with
    ⟨i, _heq, hsub⟩ | ⟨_hproduces, hsub⟩
  · exact Or.inl ⟨i, hsub⟩
  · exact Or.inr hsub

/-- For a producible state, exact prefix membership is equivalent to raw
containment in the final prefix state. Producibility is essential here. -/
theorem mem_iff_subconfiguration_endpoint_of_producible
    {K : ℕ} (P : ForcedPrefix S K)
    (hstart : P.state 0 = S.seedState)
    {finish : S.State} (hfinish : S.Producible finish) :
    P.Mem finish ↔
      Configuration.IsSubconfiguration
        finish.1 (P.state (Fin.last K)).1 := by
  constructor
  · rintro ⟨i, rfl⟩
    apply P.state_isSubconfiguration_of_le
    change i.val ≤ K
    have hi := i.isLt
    omega
  · intro hsub
    rcases P.mem_or_beyond_of_producible hstart hfinish with hmem | hbeyond
    · exact hmem
    · have heq : finish = P.state (Fin.last K) := by
        apply Subtype.ext
        exact Configuration.IsSubconfiguration.antisymm
          hsub (produces_raw_mono hbeyond)
      exact ⟨Fin.last K, heq⟩

/-- Instantiation with an already-established 43-step source prefix and
any continuation length N, all in the same system. -/
example {sys : System d Label} {prefixState : sys.State}
    (source : ForcedPrefix sys 43)
    (continuation : ForcedPrefix sys N)
    (hsourceStart : source.state 0 = sys.seedState)
    (hsourceEnd : source.state (Fin.last 43) = prefixState)
    (hcontinuationStart : continuation.state 0 = prefixState) :
    let P := append source continuation
      (hsourceEnd.trans hcontinuationStart.symm)
    ∀ finish : sys.State, sys.Producible finish →
      P.Mem finish ∨
        sys.Produces (P.state (Fin.last (43 + N))) finish := by
  exact append_all_runs source continuation
    (hsourceEnd.trans hcontinuationStart.symm) hsourceStart

#print axioms append
#print axioms append_state_castAdd
#print axioms append_state_natAdd
#print axioms append_state_zero
#print axioms append_state_last
#print axioms append_mem_iff
#print axioms append_all_runs
#print axioms append_all_runs_split
#print axioms mem_or_beyond_with_subconfiguration
#print axioms subconfiguration_or_extends_of_producible
#print axioms mem_iff_subconfiguration_endpoint_of_producible

end ForcedPrefix
end ATAM
end Tile
