/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Pump
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Pump certificate: copy separation gives the full seed-anchored pump ray (B3)

MRW20 PLAN v10 §5.11.1 row **B3** (module A2 `ATAM/Paths/PumpCertificate`, shared layer
SL6), frozen text P6-1 row S2 (`plans/mrw20/rounds/r06-pro-P6-1.md` §3, seam interface
§3.1, full ray §3.2), signed by P (P10-1:109, check §6.1) and D (r10-dot:124, D7-1:64).

Data: a temperature-one system `S`, a seed-anchored typed path `P` through `parent`,
indices `i < j < |P|`, and the existing PUMP3 seam (`hei`: the child-to-parent direction
`e` from `P_{i+1}` to `P_i`; `hlab`: `P_j` and `P_i` carry the same port on
`e.opposite`).  Let `q = P.pumpWord i j`.  The retained prefix is `K = pos q[0..i]` and the
half-open copies are `B_c = pos q[i+1+(j−i)c .. i+(j−i)(c+1)]`.  If the copies are pairwise
disjoint and every copy `B_c` with `c ≥ 1` avoids the seed support and `K`, then `q` is the
node sequence of a seed-anchored typed ray through `parent`, the seed state omega-produces a
state `β`, `β` carries every node of `q`, and `β` agrees with the seed off the positions of
`q`.

Proof (P6-1 §3, P10-1 §6.1): apply `pumpWord_maximalPrefixOrRay`; its bad-index branch
gives `r > j` in some copy `B_c`, `c ≥ 1`, with `q_r` on the seed or at the position of an
earlier `q_s`.  The seed case contradicts seed avoidance of `B_c`; an earlier `s ≤ i` lies
in `K`; an earlier `s` in a copy `c' < c` contradicts copy disjointness; an earlier `s` in
the same copy has the same translate, hence the same position of `P`, so `s = r` by
simplicity of `P`.  The remaining branch is the conclusion.  `v ≠ 0` is a consequence
(`pumpVector_ne_zero_of_disjoint`), not a premise.  No seed shape, directedness or
dimension hypothesis is used.
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

namespace TypedPath

section Blocks

variable (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)

/-- The `c`-th half-open copy `B_c`: positions of `q_{i+1+(j−i)c+ρ}`, `ρ < j − i`. -/
def pumpBlock (c : ℕ) : Set (Position d) :=
  {x | ∃ ρ < j - i, (P.pumpWord i j hij hj (i + 1 + ((j - i) * c + ρ))).1 = x}

/-- The retained prefix `K`: positions of `q_n`, `n ≤ i`. -/
def pumpRetained : Set (Position d) :=
  {x | ∃ n ≤ i, (P.pumpWord i j hij hj n).1 = x}

/-- The pump displacement is nonzero once two consecutive copies are disjoint. -/
theorem pumpVector_ne_zero_of_disjoint
    (h01 : Disjoint (P.pumpBlock i j hij hj 0) (P.pumpBlock i j hij hj 1)) :
    P.pumpVector i j (by omega) hj ≠ 0 := by
  intro hv
  have h0 : (P.pumpWord i j hij hj (i + 1 + ((j - i) * 0 + 0))).1 ∈ P.pumpBlock i j hij hj 0 :=
    ⟨0, by omega, rfl⟩
  have h1 : (P.pumpWord i j hij hj (i + 1 + ((j - i) * 0 + 0))).1 ∈ P.pumpBlock i j hij hj 1 := by
    refine ⟨0, by omega, ?_⟩
    rw [P.pumpWord_eq i j hij hj 1 0 (by omega), P.pumpWord_eq i j hij hj 0 0 (by omega)]
    simp [hv, Node.translate, Position.translate]
  exact Set.disjoint_left.1 h01 h0 h1

end Blocks

variable {Label : Type*} [DecidableEq Label]

/-- **B3 (pump certificate).**  Copy separation turns the pump word into the full
seed-anchored typed ray with its exact omega limit. -/
theorem pumpCertificate_ray (S : System d Label) (htemperature : S.TemperatureOne)
    {parent : Node d (GluePort Label)} (P : TypedPath d S.glue.interactionLaw)
    (hP : SeedAnchored S parent P) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)
    (e : Direction d)
    (hei : Position.translate e.step (P.nodes[i + 1]'(by omega)).1 = (P.nodes[i]'(by omega)).1)
    (hlab : (P.nodes[j]).2 e.opposite = (P.nodes[i]'(by omega)).2 e.opposite)
    (hcopies : ∀ c c', c < c' →
      Disjoint (P.pumpBlock i j hij hj c) (P.pumpBlock i j hij hj c'))
    (hseed : ∀ c, 1 ≤ c → Disjoint (P.pumpBlock i j hij hj c) S.seed.support)
    (hret : ∀ c, 1 ≤ c → Disjoint (P.pumpBlock i j hij hj c) (P.pumpRetained i j hij hj)) :
    ∃ R : TypedRay d S.glue.interactionLaw,
      R.node = P.pumpWord i j hij hj ∧ RayAnchored S S.seedState parent R ∧
        ∃ β : S.State, S.OmegaProduces S.seedState β ∧
          (∀ n, β.1 (P.pumpWord i j hij hj n).1 = some (P.pumpWord i j hij hj n).2) ∧
          ∀ x, (∀ n, (P.pumpWord i j hij hj n).1 ≠ x) → β.1 x = S.seed x := by
  rcases P.pumpWord_maximalPrefixOrRay S htemperature hP i j hij hj e hei hlab with
    ⟨r, hjr, hbad, -⟩ | ⟨-, hray⟩
  · exfalso
    obtain ⟨c, ρ, hρ, rfl⟩ := pump_decomp hij (show i < r by omega)
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · omega
      · exact hc
    have hrB : (P.pumpWord i j hij hj (i + 1 + ((j - i) * c + ρ))).1 ∈
        P.pumpBlock i j hij hj c := ⟨ρ, hρ, rfl⟩
    rcases hbad with hs | ⟨s, hsr, hpos⟩
    · exact Set.disjoint_left.1 (hseed c hc) hrB hs
    · by_cases hsi : s ≤ i
      · exact Set.disjoint_left.1 (hret c hc) hrB ⟨s, hsi, hpos⟩
      · obtain ⟨c', ρ', hρ', rfl⟩ := pump_decomp hij (show i < s by omega)
        have hsB : (P.pumpWord i j hij hj (i + 1 + ((j - i) * c + ρ))).1 ∈
            P.pumpBlock i j hij hj c' := ⟨ρ', hρ', hpos⟩
        rcases lt_trichotomy c' c with hlt | heq | hgt
        · exact Set.disjoint_left.1 (hcopies c' c hlt) hsB hrB
        · subst heq
          -- same copy: equal translates force equal positions of `P`
          rw [P.pumpWord_eq i j hij hj c' ρ' hρ', P.pumpWord_eq i j hij hj c' ρ hρ] at hpos
          simp only [Node.translate, Position.translate] at hpos
          have hpe : (P.nodes[i + 1 + ρ']'(by omega)).1 = (P.nodes[i + 1 + ρ]'(by omega)).1 :=
            add_left_cancel hpos
          have hinj := (List.Nodup.getElem_inj_iff P.nodup (i := i + 1 + ρ') (j := i + 1 + ρ)
            (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using hpe)
          omega
        · -- `s < r` with `c < c'` is impossible
          have : (j - i) * c + ρ < (j - i) * c' + ρ' := by
            have : (j - i) * (c + 1) ≤ (j - i) * c' := Nat.mul_le_mul_left _ hgt
            rw [Nat.mul_succ] at this
            omega
          omega
  · obtain ⟨R, hR, hanch, β, hβ, hon, hoff⟩ := hray
    exact ⟨R, hR, hanch, β, hβ, hon, hoff⟩

end TypedPath

/-! ## Non-vacuity

The line system of `Tile.ATAM.Paths.Example` (one tile type with glue on both faces,
seed tile at `0`) with `P = 1, 2, 3`, `i = 0`, `j = 1`: the pump word is `1, 2, 3, …`, the
copies are the singletons `{c + 2}`, all disjoint, off the seed `{0}` and off `K = {1}`.
-/

namespace Example

open TypedPath

/-- The seed state carries the seed (stated at a variable system, then rewritten). -/
theorem seedState_val' {Label : Type*} [DecidableEq Label] (S : System d Label) :
    S.seedState.1 = S.seed := rfl

theorem threePath_word (n : ℕ) :
    (threePath.pumpWord 0 1 (by decide) (by decide) n).1 = pt ((n : ℤ) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [threePath.pumpWord_prefix 0 1 (by decide) (by decide) (by omega)]; rfl
  · obtain ⟨c, ρ, hρ, rfl⟩ := pump_decomp (show 0 < 1 by decide) hn
    have hρ0 : ρ = 0 := by omega
    subst hρ0
    rw [threePath.pumpWord_eq 0 1 (by decide) (by decide) c 0 (by decide)]
    simp only [Node.translate, Position.translate, pumpVector]
    funext k
    fin_cases k
    simp [threePath, pt]
    push_cast
    ring

theorem threePath_block (c : ℕ) :
    threePath.pumpBlock 0 1 (by decide) (by decide) c = {pt ((c : ℤ) + 2)} := by
  ext x
  simp only [pumpBlock, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have : ρ = 0 := by omega
    subst this
    rw [threePath_word]; push_cast; ring_nf
  · rintro rfl
    refine ⟨0, by decide, ?_⟩
    rw [threePath_word]; push_cast; ring_nf

/-- The certificate fires on the line example: the pump ray through the seed exists. -/
example : ∃ R : TypedRay 1 lineSystem.glue.interactionLaw,
    R.node = threePath.pumpWord 0 1 (by decide) (by decide) ∧
      RayAnchored lineSystem lineSystem.seedState seedNode R ∧
        ∃ β : lineSystem.State, lineSystem.OmegaProduces lineSystem.seedState β ∧
          (∀ n, β.1 (threePath.pumpWord 0 1 (by decide) (by decide) n).1 =
            some (threePath.pumpWord 0 1 (by decide) (by decide) n).2) ∧
          ∀ x, (∀ n, (threePath.pumpWord 0 1 (by decide) (by decide) n).1 ≠ x) →
            β.1 x = lineSystem.seed x := by
  obtain ⟨hei, hlab⟩ := threePath_seam
  refine pumpCertificate_ray lineSystem lineSystem_temperatureOne threePath threePath_anchored
    0 1 (by decide) (by decide) ⟨0, AxisSign.negative⟩ hei hlab ?_ ?_ ?_
  · intro c c' hcc
    rw [threePath_block, threePath_block, Set.disjoint_singleton]
    intro h
    have := congrFun h 0
    simp [pt] at this
    omega
  · intro c _
    rw [threePath_block, Set.disjoint_singleton_left]
    intro h
    have hv : Configuration.Vacant lineSystem.seedState.1 (pt ((c : ℤ) + 2)) :=
      pt_vacant (by omega)
    rw [seedState_val'] at hv
    exact h hv
  · intro c hc
    rw [threePath_block, Set.disjoint_singleton_left]
    rintro ⟨n, hn, hx⟩
    have hn0 : n = 0 := by omega
    subst hn0
    rw [threePath_word] at hx
    have := congrFun hx 0
    simp [pt] at this
    omega

end Example

end Paths
end ATAM
end Tile
