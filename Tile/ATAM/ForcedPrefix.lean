/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Terminal
public import Tile.ATAM.FiniteRun

@[expose] public section


/-!
# Forced prefixes of a growth

A construction whose first `N` attachments are *forced* — from the seed exactly
one attachment is possible, from the result exactly one, and so on — is the
normal way a protocol establishes that its intended run is the only run.

The obvious way to record that is one uniqueness theorem per stage plus a
disjunction over the stages reached so far:

    def InPrefix (s : State) : Prop := s = seed ∨ s = afterHub ∨ … ∨ s = afterLanding

    theorem step_of_inPrefix (hb : InPrefix s) (h : s.Step s') : InPrefix s' ∨ …

At fifteen stages that disjunction has fifteen disjuncts, its elimination has
fifteen branches, and a tactic block that offers each branch every stage's proof
is a fifteen-by-fifteen search.  Writing it that way once cost 140.9s of
elaboration in this development, against 36.7s for the same theorem with the
branches written out — and the construction is going to be far longer than
fifteen.

## What this file does instead

`ForcedPrefix` packages the whole trace: the states, the placements, that each
placement is legal, that it produces the next state, and that it is the *only*
attachment available.  Membership becomes an existential over one index, and
"a step from the prefix stays in the prefix" is proved **once**, by splitting a
`Fin (N+1)` at its last element rather than by eliminating a disjunction.

## What it does not do

It does not make the mathematics cheaper.  The `unique` field still has to be
supplied, and supplying it by `fin_cases` followed by `N` unrelated proofs
leaves exactly the `N` mathematical obligations that were there before.  What
this removes is the *control flow*: the disjunction, its elimination, and the
combinatorial tactic search over it.  Real sharing between the stages has to
come from a frontier certificate that each stage instantiates, which is a
separate and larger piece of work; this structure is what that certificate would
feed.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A forced prefix of length `N`**: `N + 1` states joined by `N` placements,
each of which is the unique attachment available at its state.

The states are indexed by `Fin (N + 1)` and the placements by `Fin N`, so a
placement's source is `i.castSucc` and its target `i.succ`, and the two
endpoints of the trace are `0` and `Fin.last N`. -/
structure ForcedPrefix (S : System d Label) (N : ℕ) where
  /-- The states of the trace, from the initial one to the last forced one. -/
  state : Fin (N + 1) → S.State
  /-- Where the `i`-th attachment happens. -/
  pos : Fin N → Geometry.Position d
  /-- What the `i`-th attachment places. -/
  tile : Fin N → TileType d (GluePort Label)
  /-- Each placement is a legal attachment at its source state. -/
  legal : ∀ i, S.CanAttach (state i.castSucc) (pos i) (tile i)
  /-- And it produces the next state. -/
  next : ∀ i, S.attachState (state i.castSucc) (pos i) (tile i) (legal i) = state i.succ
  /-- **Forced**: at each source state it is the *only* attachment available.
  This is the field that carries the content; everything below is bookkeeping
  on top of it. -/
  unique : ∀ i p t, S.CanAttach (state i.castSucc) p t ↔ (p = pos i ∧ t = tile i)

/-- **The legality proof does not affect the resulting state.**  `attachState`
consumes its premise only to build the stability component, and that component
is a proposition, so two proofs of the same attachment give the same state.
Needed whenever an attachment is recovered from a step and has to be matched
against one recorded in advance. -/
theorem System.attachState_congr (S : System d Label) {before : S.State}
    {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h₁ h₂ : S.CanAttach before p t) :
    S.attachState before p t h₁ = S.attachState before p t h₂ := by
  apply Subtype.ext
  simp only [S.attachState_val]

namespace ForcedPrefix

variable {S : System d Label} {N : ℕ} (P : ForcedPrefix S N)

/-- The empty forced prefix consists of one state and no placements. -/
def nil (state : S.State) : ForcedPrefix S 0 where
  state := fun _ => state
  pos := Fin.elim0
  tile := Fin.elim0
  legal := fun i => i.elim0
  next := fun i => i.elim0
  unique := fun i => i.elim0

/-- Prepend one globally forced attachment to an existing forced prefix.

This is the structural constructor used by long physical traces.  It avoids a
fresh `Fin` table and a repeated `fin_cases` proof every time a new leading
stage is added. -/
def prepend
    (tail : ForcedPrefix S N)
    (before : S.State)
    (pos : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (legal : S.CanAttach before pos tile)
    (unique : ∀ p t, S.CanAttach before p t ↔ (p = pos ∧ t = tile))
    (next : S.attachState before pos tile legal = tail.state 0) :
    ForcedPrefix S (N + 1) where
  state := Fin.cons before tail.state
  pos := Fin.cons pos tail.pos
  tile := Fin.cons tile tail.tile
  legal i := by
    cases i using Fin.cases with
    | zero => exact legal
    | succ j => exact tail.legal j
  next i := by
    cases i using Fin.cases with
    | zero => simpa using next
    | succ j => simpa using tail.next j
  unique i p t := by
    cases i using Fin.cases with
    | zero => simpa using unique p t
    | succ j => simpa using tail.unique j p t

/-- **A state lies on the prefix** when it is one of the trace's states.  One
existential over an index, in place of an `N + 1`-fold disjunction. -/
def Mem (s : S.State) : Prop := ∃ i : Fin (N + 1), s = P.state i

theorem mem_state (i : Fin (N + 1)) : P.Mem (P.state i) := ⟨i, rfl⟩

/-! ## Raw-state lookup along a recorded prefix -/

/-- One recorded successor differs from its source by exactly the advertised
placement.  This uses `next`, not the global forcing field `unique`. -/
@[simp]
theorem state_succ_raw (j : Fin N) :
    (P.state j.succ).1 =
      (P.state j.castSucc).1.place (P.pos j) (P.tile j) := by
  rw [← P.next j]
  exact S.attachState_val
    (P.state j.castSucc) (P.pos j) (P.tile j) (P.legal j)

/-- A coordinate missed by every earlier recorded placement retains its
initial value. -/
theorem state_apply_eq_initial_of_no_prior_hit
    (i : Fin (N + 1)) (position : Geometry.Position d)
    (hmiss : ∀ j : Fin N,
      j.val < i.val → position ≠ P.pos j) :
    (P.state i).1 position = (P.state 0).1 position := by
  revert hmiss
  induction i using Fin.induction with
  | zero =>
      intro _hmiss
      rfl
  | succ j ih =>
      intro hmiss
      rw [P.state_succ_raw j]
      rw [Configuration.place_of_ne _ _
        (hmiss j (by simp))]
      apply ih
      intro k hk
      apply hmiss k
      simpa using Nat.lt_trans hk (Nat.lt_succ_self j.val)

/-- Once event `j` has occurred, its exact value persists to state `i` when
no intervening recorded placement reuses its coordinate. -/
theorem state_apply_eq_tile_of_hit
    (j : Fin N) (i : Fin (N + 1))
    (hji : j.val < i.val)
    (hnoOverwrite : ∀ k : Fin N,
      j.val < k.val → k.val < i.val → P.pos j ≠ P.pos k) :
    (P.state i).1 (P.pos j) = some (P.tile j) := by
  revert hji hnoOverwrite
  induction i using Fin.induction with
  | zero =>
      intro hji _hnoOverwrite
      exact (Nat.not_lt_zero _ hji).elim
  | succ k ih =>
      intro hji hnoOverwrite
      have hjle : j.val ≤ k.val := Nat.le_of_lt_succ hji
      rcases Nat.eq_or_lt_of_le hjle with hjk | hjk
      · have hjk' : j = k := Fin.ext hjk
        subst k
        rw [P.state_succ_raw j, Configuration.place_same]
      · rw [P.state_succ_raw k]
        rw [Configuration.place_of_ne _ _
          (hnoOverwrite k hjk (by simp))]
        apply ih
        · exact hjk
        · intro l hjl hlk
          apply hnoOverwrite l hjl
          simpa using Nat.lt_trans hlk (Nat.lt_succ_self k.val)

/-- Vacancy is the special case of initial-value preservation used before a
scheduled read event. -/
theorem vacant_of_no_prior_hit
    (i : Fin (N + 1)) (position : Geometry.Position d)
    (hinit : Configuration.Vacant (P.state 0).1 position)
    (hmiss : ∀ j : Fin N,
      j.val < i.val → position ≠ P.pos j) :
    Configuration.Vacant (P.state i).1 position := by
  unfold Configuration.Vacant at hinit ⊢
  rw [P.state_apply_eq_initial_of_no_prior_hit i position hmiss]
  exact hinit

/-- Every recorded edge of a forced prefix is a genuine one-step. -/
theorem state_oneStep (j : Fin N) :
    S.OneStep (P.state j.castSucc) (P.state j.succ) := by
  rw [← P.next j]
  exact S.canAttach_oneStep
    (P.state j.castSucc) (P.pos j) (P.tile j) (P.legal j)

/-- Consecutive forced-prefix states are raw subconfigurations. -/
theorem state_castSucc_isSubconfiguration (j : Fin N) :
    Configuration.IsSubconfiguration
      (P.state j.castSucc).1 (P.state j.succ).1 :=
  (P.state_oneStep j).isSubconfiguration S

/-- Forced-prefix states are monotone in their `Fin` index. -/
theorem state_isSubconfiguration_of_le
    {i j : Fin (N + 1)} (hij : i ≤ j) :
    Configuration.IsSubconfiguration (P.state i).1 (P.state j).1 := by
  induction j using Fin.induction generalizing i with
  | zero =>
      have hi : i = 0 := le_antisymm hij i.zero_le
      subst i
      exact Configuration.isSubconfiguration_refl _
  | succ j ih =>
      by_cases hi : i = j.succ
      · subst i
        exact Configuration.isSubconfiguration_refl _
      · have hlt : i < j.succ := lt_of_le_of_ne hij hi
        have hij' : i ≤ j.castSucc := by
          change i.val ≤ j.val
          change i.val < j.val + 1 at hlt
          exact Nat.le_of_lt_succ hlt
        exact (ih hij').trans
          (P.state_castSucc_isSubconfiguration j)

/-- Distinct steps of a legal forced prefix use distinct placement positions.
An earlier tile persists into every later source state, whereas the later
attachment requires its target to be vacant. -/
theorem pos_injective : Function.Injective P.pos := by
  intro i j hpos
  by_contra hne
  by_cases hij : i < j
  · have hafter :
        (P.state i.succ).1 (P.pos i) = some (P.tile i) := by
      rw [← P.next i, S.attachState_val, Configuration.place_same]
    have hsub :
        Configuration.IsSubconfiguration
          (P.state i.succ).1 (P.state j.castSucc).1 :=
      P.state_isSubconfiguration_of_le (by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_iff.mpr hij)
    have hpresent :
        (P.state j.castSucc).1 (P.pos j) = some (P.tile i) := by
      rw [← hpos]
      exact hsub (P.pos i) (P.tile i) hafter
    have hvacant := (P.legal j).2.1
    unfold Configuration.Vacant at hvacant
    rw [hpresent] at hvacant
    contradiction
  · have hji : j < i :=
      lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hne)
    have hafter :
        (P.state j.succ).1 (P.pos j) = some (P.tile j) := by
      rw [← P.next j, S.attachState_val, Configuration.place_same]
    have hsub :
        Configuration.IsSubconfiguration
          (P.state j.succ).1 (P.state i.castSucc).1 :=
      P.state_isSubconfiguration_of_le (by
        change j.val + 1 ≤ i.val
        exact Nat.succ_le_iff.mpr hji)
    have hpresent :
        (P.state i.castSucc).1 (P.pos i) = some (P.tile j) := by
      rw [hpos]
      exact hsub (P.pos j) (P.tile j) hafter
    have hvacant := (P.legal i).2.1
    unfold Configuration.Vacant at hvacant
    rw [hpresent] at hvacant
    contradiction

/-- Vacancy descends from a later prefix state to every earlier one. -/
theorem vacant_of_le
    {i j : Fin (N + 1)} (hij : i ≤ j)
    {position : Geometry.Position d}
    (hvac : Configuration.Vacant (P.state j).1 position) :
    Configuration.Vacant (P.state i).1 position := by
  unfold Configuration.Vacant at hvac ⊢
  cases hi : (P.state i).1 position with
  | none => rfl
  | some tile =>
      have hj : (P.state j).1 position = some tile :=
        P.state_isSubconfiguration_of_le hij position tile hi
      rw [hvac] at hj
      contradiction

#print axioms state_succ_raw
#print axioms state_apply_eq_initial_of_no_prior_hit
#print axioms state_apply_eq_tile_of_hit
#print axioms vacant_of_no_prior_hit
#print axioms state_isSubconfiguration_of_le
#print axioms pos_injective
#print axioms vacant_of_le

/-- **From a non-final state of the prefix, the step is determined.**  This is
where `unique` is spent, and it is spent once. -/
theorem step_castSucc (j : Fin N) {s' : S.State}
    (h : S.OneStep (P.state j.castSucc) s') : s' = P.state j.succ := by
  rw [S.oneStep_iff_exists_canAttach] at h
  obtain ⟨p, t, hattach, rfl⟩ := h
  obtain ⟨hp, ht⟩ := (P.unique j p t).mp hattach
  subst hp
  subst ht
  rw [S.attachState_congr hattach (P.legal j)]
  exact P.next j

/-- **A step from the prefix either stays on it or leaves from its end.**

Proved by splitting the state index at `Fin.last`, not by eliminating a
disjunction — which is the whole reason for the structure.  The statement is
also the useful one: it says the *only* way to leave the forced prefix is from
its final state, so the prefix really is a prefix. -/
theorem mem_step {s s' : S.State} (h : P.Mem s) (hstep : S.OneStep s s') :
    P.Mem s' ∨ s = P.state (Fin.last N) := by
  obtain ⟨i, rfl⟩ := h
  induction i using Fin.lastCases with
  | last => exact Or.inr rfl
  | cast j => exact Or.inl ⟨j.succ, P.step_castSucc j hstep⟩

/-- **Every state reachable from the start is on the prefix or beyond its end.**
The reflexive-transitive closure of `mem_step`: a run from the initial state
either is still inside the forced region, or it passed through the final forced
state and continued from there. -/
theorem mem_or_beyond {s : S.State} (h : Relation.ReflTransGen S.OneStep (P.state 0) s) :
    P.Mem s ∨ Relation.ReflTransGen S.OneStep (P.state (Fin.last N)) s := by
  induction h with
  | refl => exact Or.inl (P.mem_state 0)
  | tail _ hstep ih =>
      rcases ih with hmem | hbeyond
      · rcases P.mem_step hmem hstep with hmem' | hlast
        · exact Or.inl hmem'
        · exact Or.inr (Relation.ReflTransGen.single (hlast ▸ hstep))
      · exact Or.inr (hbeyond.tail hstep)

/-- **Every finite or omega production from the recorded start is on the
forced prefix or is produced from its final state.**

The finite branch is `mem_or_beyond`.  For a strict omega history, the first
`N` stages are forced onto the recorded prefix.  Dropping those stages leaves
a strict omega run from the final prefix state with the same pointwise-union
result.  Unlike the seed-specialized wrapper below, this theorem works from
an arbitrary legal start state. -/
theorem mem_or_beyond_of_produces {finish : S.State}
    (hproduces : S.Produces (P.state 0) finish) :
    P.Mem finish ∨
      S.Produces (P.state (Fin.last N)) finish := by
  rcases hproduces with hfinite | homega
  · rcases P.mem_or_beyond hfinite with hmem | hbeyond
    · exact Or.inl hmem
    · exact Or.inr (System.FiniteProduces.toProduces S hbeyond)
  · rcases homega with ⟨run, hresult⟩
    have hstate : ∀ i : Fin (N + 1), run.state i.val = P.state i := by
      intro i
      induction i using Fin.induction with
      | zero => exact run.start
      | succ j ih =>
          have ih' : run.state j.val = P.state j.castSucc := by
            simpa using ih
          have hstep := run.step j.val
          rw [ih'] at hstep
          simpa using P.step_castSucc j hstep
    have hlast := hstate (Fin.last N)
    simp only [Fin.val_last] at hlast
    let tail : S.OmegaSequence (P.state (Fin.last N)) :=
      { state := fun k => run.state (N + k)
        start := by simpa using hlast
        step := fun k => by
          simpa [Nat.add_assoc] using run.step (N + k) }
    have hlimitRaw : tail.limitRaw S = run.limitRaw S := by
      apply Configuration.IsSubconfiguration.antisymm
      · apply (tail.toOmegaChain S).limit_least
        intro k
        exact run.stage_le_limitRaw S (N + k)
      · apply (run.toOmegaChain S).limit_least
        intro k
        exact ((run.toOmegaChain S).mono (Nat.le_add_left k N)).trans
          (tail.stage_le_limitRaw S k)
    have hlimitState : tail.limitState S = run.limitState S := by
      apply Subtype.ext
      exact hlimitRaw
    exact Or.inr (System.OmegaProduces.toProduces S ⟨tail,
      hlimitState.trans hresult⟩)

#print axioms mem_or_beyond_of_produces

/-- **Every broadly producible state is on the forced prefix or is produced
from its final state.**

This is the seed-rooted specialization of `mem_or_beyond_of_produces`. -/
theorem mem_or_beyond_of_producible
    (hstart : P.state 0 = S.seedState)
    {finish : S.State}
    (hproduces : S.Producible finish) :
    P.Mem finish ∨
      S.Produces (P.state (Fin.last N)) finish := by
  apply P.mem_or_beyond_of_produces
  change S.Produces S.seedState finish at hproduces
  rw [hstart]
  exact hproduces

#print axioms mem_or_beyond_of_producible

/-- If the final state of a forced prefix is terminal, every finite production
from its first state is still one of the prefix states. -/
theorem mem_of_finiteProduces_of_terminal
    (hterminal : S.Terminal (P.state (Fin.last N)))
    {finish : S.State}
    (hproduces : S.FiniteProduces (P.state 0) finish) :
    P.Mem finish := by
  rcases P.mem_or_beyond hproduces with hmem | hbeyond
  · exact hmem
  · exact ⟨Fin.last N, hterminal.eq_of_finiteProduces S hbeyond⟩

/-- **Broad producibility is still confined to a terminal forced prefix.**

Both branches of `System.Produces` are already handled by
`mem_or_beyond_of_producible`; this theorem only adds terminality, which
collapses the residual production from the final forced state.  The `Fin`
induction over the recorded stages is not repeated here.

No finite-support premise is taken.  An arbitrary legal `S.State` carries
`UsesOnly` and stability, not support finiteness, so the omega branch may not
be routed through `Produces.toFiniteProduces_of_finite_result`. -/
theorem mem_of_producible
    (hstart : P.state 0 = S.seedState)
    (hterminal : S.Terminal (P.state (Fin.last N)))
    {finish : S.State}
    (hproduces : S.Producible finish) :
    P.Mem finish := by
  rcases P.mem_or_beyond_of_producible hstart hproduces with
    hmem | hbeyond
  · exact hmem
  · exact ⟨Fin.last N, hterminal.eq_of_produces S hbeyond⟩

#print axioms mem_of_producible

/-! ## The chronological placement run of a forced prefix

`ForcedPrefix` records its trace as `Fin`-indexed tables; `System.PlacementRun`
records the same dynamics as a chronological list.  The bridge below produces
the literal list of the recorded positions and tiles, from the first state to
the last, so a forced prefix can be handed to anything that consumes explicit
runs without re-deriving a single attachment. -/

/-- **Drop the first placement.**  The tail records the same trace from state
`1` onwards, which is what lets the run be built one `cons` at a time. -/
def tail (P : ForcedPrefix S (N + 1)) : ForcedPrefix S N where
  state i := P.state i.succ
  pos i := P.pos i.succ
  tile i := P.tile i.succ
  legal i := by
    rw [Fin.succ_castSucc]
    exact P.legal i.succ
  next i := by
    apply Subtype.ext
    rw [S.attachState_val, Fin.succ_castSucc]
    exact (P.state_succ_raw i.succ).symm
  unique i p t := by
    rw [Fin.succ_castSucc]
    exact P.unique i.succ p t

@[simp]
theorem tail_state (P : ForcedPrefix S (N + 1)) (i : Fin (N + 1)) :
    P.tail.state i = P.state i.succ := rfl

@[simp]
theorem tail_pos (P : ForcedPrefix S (N + 1)) (i : Fin N) :
    P.tail.pos i = P.pos i.succ := rfl

@[simp]
theorem tail_tile (P : ForcedPrefix S (N + 1)) (i : Fin N) :
    P.tail.tile i = P.tile i.succ := rfl

/-- **A forced prefix is a chronological placement run.**

The list is the recorded data itself — position `P.pos i` carrying tile
`P.tile i`, in index order — and the endpoints are the recorded first and last
states, not existentially quantified ones.  No `CanAttach` premise is carried
alongside: legality comes from `P.legal` and the intermediate states from
`P.next`. -/
theorem placementRun {N : ℕ} (P : ForcedPrefix S N) :
    S.PlacementRun
      (P.state 0)
      (List.ofFn (fun i : Fin N =>
        ({ position := P.pos i, tile := P.tile i } : S.Placement)))
      (P.state (Fin.last N)) := by
  induction N with
  | zero =>
      simpa using System.PlacementRun.nil (P.state 0)
  | succ N ih =>
      have hcast : ((0 : Fin (N + 1)).castSucc) = (0 : Fin (N + 2)) := by simp
      have hlegal : S.CanAttach (P.state 0) (P.pos 0) (P.tile 0) := by
        rw [← hcast]
        exact P.legal 0
      have hstep :
          S.attachState (P.state 0) (P.pos 0) (P.tile 0) hlegal
            = P.state ((0 : Fin (N + 1)).succ) := by
        apply Subtype.ext
        rw [S.attachState_val, P.state_succ_raw 0, hcast]
      rw [List.ofFn_succ]
      refine System.PlacementRun.cons
        (placement := { position := P.pos 0, tile := P.tile 0 }) hlegal ?_
      rw [hstep]
      simpa using ih P.tail

#print axioms placementRun

end ForcedPrefix
end ATAM
end Tile
