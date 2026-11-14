/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Witness.FlippedL.Production
import Tile.Simulation.Productions

/-!
# The flipped-L witness: terminal and support classification

Plan §7.10 row `Witness/FlippedL/Terminal` (contract: *canonical produced-state/terminal
classification*), node W5.  Paper proof: F r01 §4.2 (W8–W11 there), P r07 C2.2,
D r08 C4.

A produced state (finite or omega, from the seed) is some `K_n` or `K_∞`
(`producible_iff`, from W3 and W4).  Each `K_n` has the canonical next placement (W2), so
it is not terminal; `K_∞` is terminal because every positive side of a candidate
attachment points at a neighbour `pos N r` whose matching cell is `pos N (r ± 1)`
(`neighbor_cases`), which `K_∞` occupies.  Supports lie in the intended support
`L_N = {(x,0) | 0 ≤ x ≤ N+1} ∪ {(N+1,y) | y ≥ 0}`, which is exactly the set of canonical
cells (`mem_L_iff`), and contain the origin; the seed support is `{(0,0)}`.  The raw
configuration forms (`RawProducible`, `RawTerminal`) follow by unpacking.

## Exported declarations (plan §7.10 row `Witness/FlippedL/Terminal`)

* `Tile.Witness.FlippedL.L`, `Tile.Witness.FlippedL.mem_L_iff` — the intended support
  `L_N` and its canonical-cell description [W5].
* `Tile.Witness.FlippedL.producible_iff` — produced from the seed iff `K_n` for some `n`
  or `K_∞` [W5].
* `Tile.Witness.FlippedL.full_producible`, `Tile.Witness.FlippedL.full_terminal`,
  `Tile.Witness.FlippedL.canonical_not_terminal` [W5].
* `Tile.Witness.FlippedL.produced_terminal_iff_full` — a produced state is terminal iff
  it is `K_∞` [W5].
* `Tile.Witness.FlippedL.support_subset_L` — produced supports lie in `L_N` [W5].
* `Tile.Witness.FlippedL.origin_mem_support` — produced supports contain the origin [W5].
* `Tile.Witness.FlippedL.full_support` — `supp K_∞ = L_N` [W5].
* `Tile.Witness.FlippedL.seed_support` — the seed support is `{(0,0)}` [W5].
* `Tile.Witness.FlippedL.rawProducible_support`, `Tile.Witness.FlippedL.rawTerminal_iff`,
  `Tile.Witness.FlippedL.rawTerminal_support` — raw-configuration corollaries [W5].
-/

namespace Tile
namespace Witness
namespace FlippedL

open ATAM Geometry

universe u

/-- The intended support `L_N = {(x,0) | 0 ≤ x ≤ N+1} ∪ {(N+1,y) | y ≥ 0}`. -/
def L (N : ℕ) : Set (Position 2) :=
  {p | ∃ x : ℤ, 0 ≤ x ∧ x ≤ N + 1 ∧ p = point x 0} ∪
    {p | ∃ y : ℤ, 0 ≤ y ∧ p = point (N + 1) y}

/-- `L_N` is exactly the set of canonical cells. -/
theorem mem_L_iff {N : ℕ} {p : Position 2} : p ∈ L N ↔ ∃ r, pos N r = p := by
  constructor
  · rintro (⟨x, hx0, hx1, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
      exact ⟨r, pos_of_le (by omega)⟩
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      refine ⟨N + 1 + k, ?_⟩
      by_cases hk : k = 0
      · subst hk
        rw [pos_of_le (by omega), point_eq_point]
        constructor <;> push_cast <;> omega
      · rw [pos_of_lt (by omega), point_eq_point]
        constructor <;> push_cast <;> omega
  · rintro ⟨r, rfl⟩
    by_cases hr : r ≤ N + 1
    · left
      exact ⟨r, by omega, by omega, pos_of_le hr⟩
    · right
      exact ⟨(r : ℤ) - (N + 1), by omega, pos_of_lt (by omega)⟩

/-- W5 classification: a state produced from the seed (finite or omega) is some `K_n` or
`K_∞`. -/
theorem producible_iff (N : ℕ) (β : (system.{u} N).State) :
    (system N).Producible β ↔ (∃ n, β = canonical N n) ∨ β = full N := by
  unfold System.Producible System.Produces
  rw [finiteProduced_iff_prefix, omegaProduced_iff_full]
  constructor
  · rintro (⟨n, hn, _⟩ | h)
    · exact Or.inl ⟨n, hn⟩
    · exact Or.inr h
  · rintro (⟨n, hn⟩ | h)
    · exact Or.inl ⟨n, hn, fun m hm => canonical_injective N (hm.symm.trans hn)⟩
    · exact Or.inr h

theorem full_producible (N : ℕ) : (system.{u} N).Producible (full N) :=
  (producible_iff N _).mpr (Or.inr rfl)

theorem canonical_not_terminal (N n : ℕ) : ¬ (system.{u} N).Terminal (canonical N n) :=
  fun h => h _ ((oneStep_canonical_iff N n _).mpr rfl)

/-- `K_∞` is terminal: no tile attaches anywhere. -/
theorem full_terminal (N : ℕ) : (system.{u} N).Terminal (full N) := by
  rw [System.terminal_iff_no_canAttach]
  intro v t h
  rw [canAttach_iff] at h
  obtain ⟨ht, hvac, e, hside⟩ := h
  have hvac' : (full.{u} N).1 v = none := hvac
  obtain ⟨nb, ℓ, hq, h1, h2⟩ := supportingSide_exposes hside
  obtain ⟨r, hpr, rfl⟩ := full_eq_some_iff.mp hq
  obtain ⟨s, rfl⟩ := mem_tileSet_iff.mp ht
  have h2' : typeAt.{u} N s e.opposite.opposite = some ℓ := by
    rw [Direction.opposite_opposite]
    exact h1
  have hv : Position.translate e.opposite.step (pos N r) = v := by
    rw [hpr]
    exact translate_opposite_step e v
  rcases neighbor_cases h2 h2' with ⟨hstep, _⟩ | ⟨_, hstep⟩
  · rw [hstep] at hv
    have hocc := full_pos.{u} N (r + 1)
    rw [hv, hvac'] at hocc
    cases hocc
  · rw [hstep] at hv
    have hocc := full_pos.{u} N (r - 1)
    rw [hv, hvac'] at hocc
    cases hocc

/-- W5: a produced state is terminal iff it is `K_∞`. -/
theorem produced_terminal_iff_full (N : ℕ) (β : (system.{u} N).State)
    (hβ : (system N).Producible β) : (system N).Terminal β ↔ β = full N := by
  constructor
  · intro hterm
    rcases (producible_iff N β).mp hβ with ⟨n, rfl⟩ | h
    · exact (canonical_not_terminal N n hterm).elim
    · exact h
  · rintro rfl
    exact full_terminal N

theorem canonical_support_subset (N n : ℕ) : (canonical.{u} N n).1.support ⊆ L N := by
  intro p hp
  cases hq : (canonical.{u} N n).1 p with
  | none => exact (hp hq).elim
  | some t =>
      obtain ⟨r, _, hr, _⟩ := rawPrefix_eq_some_iff.mp hq
      exact mem_L_iff.mpr ⟨r, hr⟩

/-- W5: `supp K_∞ = L_N`. -/
theorem full_support (N : ℕ) : (full.{u} N).1.support = L N := by
  ext p
  rw [Configuration.mem_support, mem_L_iff]
  constructor
  · intro hp
    cases hq : (full.{u} N).1 p with
    | none => exact (hp hq).elim
    | some t =>
        obtain ⟨r, hr, _⟩ := full_eq_some_iff.mp hq
        exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    rw [full_pos]
    simp

/-- W5: every produced support lies in `L_N`. -/
theorem support_subset_L (N : ℕ) (β : (system.{u} N).State)
    (hβ : (system N).Producible β) : β.1.support ⊆ L N := by
  rcases (producible_iff N β).mp hβ with ⟨n, rfl⟩ | rfl
  · exact canonical_support_subset N n
  · exact (full_support N).le

/-- W5: every produced support contains the origin. -/
theorem origin_mem_support (N : ℕ) (β : (system.{u} N).State)
    (hβ : (system N).Producible β) : Position.origin ∈ β.1.support := by
  rw [Configuration.mem_support, ← pos_zero N]
  rcases (producible_iff N β).mp hβ with ⟨n, rfl⟩ | rfl
  · show rawPrefix N n (pos N 0) ≠ none
    rw [rawPrefix_pos (Nat.zero_le n)]
    simp
  · rw [full_pos]
    simp

/-- W5: the seed support is exactly `{(0,0)}`. -/
theorem seed_support (N : ℕ) : (system.{u} N).seed.support = {Position.origin} :=
  rawSeed_support N

/-- W5, raw form: a raw producible configuration has support in `L_N` containing the
origin. -/
theorem rawProducible_support (N : ℕ) {γ : RawAssembly 2 (GluePort (Label.{u} N))}
    (h : (system N).RawProducible γ) : γ.support ⊆ L N ∧ Position.origin ∈ γ.support := by
  obtain ⟨β, hβ, rfl⟩ := h
  exact ⟨support_subset_L N β hβ, origin_mem_support N β hβ⟩

/-- W5, raw form: the unique raw terminal configuration is `K_∞`. -/
theorem rawTerminal_iff (N : ℕ) (γ : RawAssembly 2 (GluePort (Label.{u} N))) :
    (system N).RawTerminal γ ↔ γ = (full N).1 := by
  constructor
  · rintro ⟨β, hβ, hterm, rfl⟩
    rw [(produced_terminal_iff_full N β hβ).mp hterm]
  · rintro rfl
    exact ⟨full N, full_producible N, full_terminal N, rfl⟩

/-- W5, raw form: a raw terminal configuration has support exactly `L_N`. -/
theorem rawTerminal_support (N : ℕ) {γ : RawAssembly 2 (GluePort (Label.{u} N))}
    (h : (system N).RawTerminal γ) : γ.support = L N := by
  rw [(rawTerminal_iff N γ).mp h]
  exact full_support N

end FlippedL
end Witness
end Tile
