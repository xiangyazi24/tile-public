/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Witness.FlippedL.Frontier

/-!
# The flipped-L witness: finite and omega productions

Plan §7.10 row `Witness/FlippedL/Production` (contract: *genuine finite/omega
productions, no fairness replacement*), nodes W3 and W4.
Paper proof: F r01 §4.2 (W6, W7 there), P r07 C2.2, D r08 C4.

W3.  Every one-step production from `K_n` is the step to `K_{n+1}`
(`oneStep_canonical_iff`, from the W2 frontier), so by induction on the
reflexive-transitive history a legal state is finitely produced from the seed iff it is
`K_n`, for a unique `n` (`canonical_injective`: the cell `pos N n` is occupied in `K_n`
and vacant in every `K_m`, `m < n`).

W4.  An omega sequence adds a tile at every step, so by the same frontier fact its stage
`n` is exactly `K_n`; its pointwise-union limit is therefore the limit of the canonical
sequence `K_0, K_1, …` (`canonicalRun`), which is the full typed L, `full N`.  The
canonical sequence is itself a genuine omega run (each step is an actual one-tile
production), so `full N` is omega-produced.  No fairness or stabilization premise is
used.

## Exported declarations (plan §7.10 row `Witness/FlippedL/Production`)

* `Tile.Witness.FlippedL.canonical_zero` — `K_0` is the seed state [W3].
* `Tile.Witness.FlippedL.canonical_injective` — `n ↦ K_n` is injective [W3].
* `Tile.Witness.FlippedL.oneStep_canonical_iff` — the only step from `K_n` is to
  `K_{n+1}` [W3].
* `Tile.Witness.FlippedL.finiteProduces_canonical` — each `K_n` is finitely produced [W3].
* `Tile.Witness.FlippedL.finiteProduced_iff_prefix` — finitely produced from the seed iff
  `β = K_n` for a unique `n` [W3].
* `Tile.Witness.FlippedL.canonicalRun` — the canonical omega sequence `K_0, K_1, …` [W4].
* `Tile.Witness.FlippedL.full` (+ `full_eq_some_iff`, `full_pos`, `full_eq_none_iff`,
  `full_ne_canonical`) — the full typed L `K_∞` [W4].
* `Tile.Witness.FlippedL.omegaSequence_state` — stage `n` of every omega sequence from the
  seed is `K_n` [W4].
* `Tile.Witness.FlippedL.omegaSequence_limit` — every omega sequence from the seed has
  limit `K_∞` [W4].
* `Tile.Witness.FlippedL.omegaProduced_iff_full` — omega-produced from the seed iff
  `β = K_∞` [W4].
* `Tile.Witness.FlippedL.canonical_omegaRun` — the canonical run has stages `K_n`, limit
  `K_∞`, and omega-produces `K_∞` [W4].
-/

namespace Tile
namespace Witness
namespace FlippedL

open ATAM Geometry

universe u

/-! ### W3: finite productions -/

theorem canonical_zero (N : ℕ) : canonical.{u} N 0 = (system N).seedState :=
  Subtype.ext rfl

theorem canonical_injective (N : ℕ) : Function.Injective (canonical.{u} N) := by
  intro n m h
  have hv : rawPrefix.{u} N n (pos N n) = rawPrefix N m (pos N n) :=
    congrArg (fun s : (system.{u} N).State => s.1 (pos N n)) h
  have hw : rawPrefix.{u} N n (pos N m) = rawPrefix N m (pos N m) :=
    congrArg (fun s : (system.{u} N).State => s.1 (pos N m)) h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rw [rawPrefix_pos_eq_none hlt, rawPrefix_pos (le_refl m)] at hw
    cases hw
  · rw [rawPrefix_pos (le_refl n), rawPrefix_pos_eq_none hlt] at hv
    cases hv

/-- The only one-step production from `K_n` is the step to `K_{n+1}`. -/
theorem oneStep_canonical_iff (N n : ℕ) (γ : (system.{u} N).State) :
    (system N).OneStep (canonical N n) γ ↔ γ = canonical N (n + 1) := by
  rw [System.oneStep_iff_exists_canAttach]
  constructor
  · rintro ⟨p, t, h, rfl⟩
    obtain ⟨rfl, rfl⟩ := (canAttach_canonical_iff N n p t).mp h
    apply Subtype.ext
    rw [System.attachState_val]
    rfl
  · rintro rfl
    refine ⟨pos N (n + 1), typeAt N (n + 1), canAttach_next _ rfl, ?_⟩
    apply Subtype.ext
    rw [System.attachState_val]
    rfl

theorem finiteProduces_canonical (N n : ℕ) :
    (system.{u} N).FiniteProduces (system N).seedState (canonical N n) := by
  change Relation.ReflTransGen (system.{u} N).OneStep _ _
  induction n with
  | zero =>
      rw [canonical_zero]
  | succ n ih => exact ih.tail ((oneStep_canonical_iff N n _).mpr rfl)

/-- W3: a legal state is finitely produced from the seed iff it is `K_n` for a unique
`n`. -/
theorem finiteProduced_iff_prefix (N : ℕ) (β : (system.{u} N).State) :
    (system N).FiniteProduces (system N).seedState β ↔ ∃! n, β = canonical N n := by
  constructor
  · intro h
    change Relation.ReflTransGen (system.{u} N).OneStep _ _ at h
    have hex : ∃ n, β = canonical N n := by
      induction h with
      | refl => exact ⟨0, (canonical_zero N).symm⟩
      | tail _ hstep ih =>
          obtain ⟨n, rfl⟩ := ih
          exact ⟨n + 1, (oneStep_canonical_iff N n _).mp hstep⟩
    obtain ⟨n, hn⟩ := hex
    exact ⟨n, hn, fun m hm => canonical_injective N (hm.symm.trans hn)⟩
  · rintro ⟨n, rfl, _⟩
    exact finiteProduces_canonical N n

/-! ### W4: omega productions -/

/-- The canonical omega sequence `K_0, K_1, …`; every step is a genuine one-tile
production. -/
def canonicalRun (N : ℕ) : (system.{u} N).OmegaSequence (system N).seedState where
  state := canonical N
  start := canonical_zero N
  step n := (oneStep_canonical_iff N n _).mpr rfl

/-- The full typed L, `K_∞`: the limit of the canonical omega sequence. -/
noncomputable def full (N : ℕ) : (system.{u} N).State :=
  (canonicalRun N).limitState (system N)

theorem full_eq_some_iff {N : ℕ} {p : Position 2} {t : TileType 2 (GluePort (Label.{u} N))} :
    (full.{u} N).1 p = some t ↔ ∃ r, pos N r = p ∧ typeAt N r = t := by
  show (canonicalRun N).limitRaw (system N) p = some t ↔ _
  rw [System.OmegaSequence.limitRaw_eq_some_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨r, _, h⟩ := rawPrefix_eq_some_iff.mp hn
    exact ⟨r, h⟩
  · rintro ⟨r, h⟩
    exact ⟨r, rawPrefix_eq_some_iff.mpr ⟨r, le_rfl, h⟩⟩

theorem full_pos (N r : ℕ) : (full.{u} N).1 (pos N r) = some (typeAt N r) :=
  full_eq_some_iff.mpr ⟨r, rfl, rfl⟩

theorem full_eq_none_iff {N : ℕ} {p : Position 2} :
    (full.{u} N).1 p = none ↔ ∀ r, pos N r ≠ p := by
  constructor
  · intro h r hr
    rw [← hr, full_pos] at h
    cases h
  · intro h
    cases hq : (full.{u} N).1 p with
    | none => rfl
    | some t =>
        obtain ⟨r, hr, _⟩ := full_eq_some_iff.mp hq
        exact (h r hr).elim

theorem full_ne_canonical (N n : ℕ) : full.{u} N ≠ canonical N n := by
  intro h
  have hq : (full.{u} N).1 (pos N (n + 1)) = rawPrefix N n (pos N (n + 1)) :=
    congrArg (fun s : (system.{u} N).State => s.1 (pos N (n + 1))) h
  rw [full_pos, rawPrefix_pos_eq_none (Nat.lt_succ_self n)] at hq
  cases hq

/-- Stage `n` of every omega sequence from the seed is `K_n`. -/
theorem omegaSequence_state (N : ℕ) (run : (system.{u} N).OmegaSequence (system N).seedState)
    (n : ℕ) : run.state n = canonical N n := by
  induction n with
  | zero =>
      rw [run.start]
      exact (canonical_zero N).symm
  | succ n ih =>
      have h := run.step n
      rw [ih] at h
      exact (oneStep_canonical_iff N n _).mp h

/-- W4: every omega sequence from the seed has limit `K_∞`. -/
theorem omegaSequence_limit (N : ℕ) (run : (system.{u} N).OmegaSequence (system N).seedState) :
    run.limitState (system N) = full N := by
  apply Subtype.ext
  show run.limitRaw (system N) = (canonicalRun N).limitRaw (system N)
  funext p
  apply Option.ext
  intro t
  rw [System.OmegaSequence.limitRaw_eq_some_iff, System.OmegaSequence.limitRaw_eq_some_iff]
  simp only [omegaSequence_state]

/-- W4: a legal state is omega-produced from the seed iff it is `K_∞`. -/
theorem omegaProduced_iff_full (N : ℕ) (β : (system.{u} N).State) :
    (system N).OmegaProduces (system N).seedState β ↔ β = full N := by
  constructor
  · rintro ⟨run, rfl⟩
    exact omegaSequence_limit N run
  · rintro rfl
    exact ⟨canonicalRun N, rfl⟩

/-- W4: the canonical omega run exists, has stages `K_n` and limit `K_∞`. -/
theorem canonical_omegaRun (N : ℕ) :
    (∀ n, (canonicalRun.{u} N).state n = canonical N n) ∧
      (canonicalRun.{u} N).limitState (system N) = full N ∧
        (system.{u} N).OmegaProduces (system N).seedState (full N) :=
  ⟨fun _ => rfl, rfl, ⟨canonicalRun N, rfl⟩⟩

end FlippedL
end Witness
end Tile
