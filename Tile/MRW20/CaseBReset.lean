/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ShieldLemmaProof
import Tile.MRW20.ResetCut
import Tile.MRW20.Route.Candidate

/-!
# MRW20 Lemma 3.1, row 36j: the Case-B reset from its two geometric parts

MRW20 PLAN v10 §2 row **36j** (mrw. 2246–2360), architecture of reading the source analysis
§1.5–§1.7.

* `CommonRoute h` (piece 3, the source analysis §1.5): a typed word over the route `r̂ =
  Route.cutRoute h` agreeing in tile type with both copies `P_{i+1..k}` and `P_{j+1..k} − w`, whose
  two lifts after `P_{0..i}` and after `P_{0..j}` are seed-anchored.  This is the no-conflict branch
  of row 34 (`TwoWay.common_route_or_conflict` on lean/mrw20-route3, `pos(R) = r̂`), stated in the
  vocabulary of this branch; `CommonRouteStatement` asks it for every non-fragile `P`.
* `ResetDichotomy h m₀` (the source analysis §4 `caseB_direct_or_claimR`, Lemma A): a Case-B step
  resets directly to an ordinary or special state at `m'`, or is the Claim-R pattern
  `b = u, t = 1, m' = v`, `m < v`, with condition L.
* `ClaimRContinue h m₀` (the source analysis §1.6): in the Claim-R pattern with `¬Ẽ1`, the second
  contact and the second reset give a pump, an ordinary state with middle index `> v`, or a special
  state.

`IsShield.caseBReset_of` assembles `CaseBReset h m₀` from them, with branch R3
(`claimR_pump`, Ẽ1) and the special exit (`special_pumps` is applied by the macro step).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36j, piece 3 — the typed common route** (the source analysis §1.5; row 34, no-conflict
branch). -/
def CommonRoute (h : IsShield S P i j k) : Prop :=
  ∃ R : TypedWord 2 (GluePort Label), TypedWord.positions R = Route.cutRoute h ∧
    (∀ n ∈ R, ∀ r, i + 1 ≤ r → r ≤ k → n.1 = pathPos P r → n.2 = (pathNode P r).2) ∧
    (∀ n ∈ R, ∀ r, j + 1 ≤ r → r ≤ k → n.1 = pathPos P r - (pathPos P j - pathPos P i) →
      n.2 = (pathNode P r).2) ∧
    (∃ (parent : Node 2 (GluePort Label)) (W : TypedPath 2 S.glue.interactionLaw),
      SeedAnchored S parent W ∧ W.nodes = P.nodes.take (i + 1) ++ R) ∧
    ∃ (parent : Node 2 (GluePort Label)) (W : TypedPath 2 S.glue.interactionLaw),
      SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (pathPos P j - pathPos P i) R

/-- **Row 36j, Lemma A dichotomy** (the source analysis §4 `caseB_direct_or_claimR`, §1.7 steps
1–5). -/
def ResetDichotomy (h : IsShield S P i j k) (m₀ : ℕ) : Prop :=
  ∀ u m v s : ℕ, ∀ a : ℤ, ∀ f : ℤ → Point, ∀ b t m' : ℕ,
    OrdinaryState h m₀ u m v s a f → ExtremalContact P i j k u m b t m' → m < m' →
      PumpsWithVector S P i j ∨
        (∃ u' v', OrdinaryState h m₀ u' m' v' (s + t) (caseBCutoff b m a)
          (caseBCurve P i j b m t f)) ∨
        (∃ u', SpecialState h m₀ u' m' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f)) ∨
        (b = u ∧ t = 1 ∧ m' = v ∧ m < v ∧ NoIntermediateContact P i j k m v)

/-- **Row 36j, Claim R continued** (the source analysis §1.4, §1.6: R4–R9).  Claim-R pattern with
`¬Ẽ1`. -/
def ClaimRContinue (h : IsShield S P i j k) (m₀ : ℕ) : Prop :=
  ∀ u m v s : ℕ, ∀ a : ℤ, ∀ f : ℤ → Point,
    OrdinaryState h m₀ u m v s a f → ExtremalContact P i j k u m u 1 v → m < v →
      NoIntermediateContact P i j k m v → ¬NoHigherContact P i j k m v →
      PumpsWithVector S P i j ∨
        (∃ u₂ m₂ v₂ s₂ : ℕ, ∃ a₂ : ℤ, ∃ f₂ : ℤ → Point,
          v < m₂ ∧ OrdinaryState h m₀ u₂ m₂ v₂ s₂ a₂ f₂) ∨
        ∃ u₂ m₂ s₂ : ℕ, ∃ a₂ : ℤ, ∃ f₂ : ℤ → Point, SpecialState h m₀ u₂ m₂ s₂ a₂ f₂

end Defs

section Assemble

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

/-- **Row 36j, Case-B reset** (the source analysis §1.7).  Lemma A gives a direct reset (ordinary or
special) or the Claim-R pattern; there Ẽ1 gives a pump (branch R3, `claimR_pump`) and `¬Ẽ1`
the continuation. -/
theorem IsShield.caseBReset_of (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀) (hD : ResetDichotomy h m₀) (hC : ClaimRContinue h m₀) :
    CaseBReset h m₀ := by
  intro u m v s a f b t m' hst hext hB
  rcases hD u m v s a f b t m' hst hext hB with hp | ⟨u', v', hst'⟩ | ⟨u', hsp⟩ |
      ⟨hbu, ht1, hmv', hmv, hL⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨u', m', v', _, _, _, hB, hst'⟩)
  · exact Or.inr (Or.inr ⟨u', m', _, _, _, hsp⟩)
  · subst hbu ht1 hmv'
    by_cases hE : NoHigherContact P i j k m m'
    · exact Or.inl (h.claimR_pump htemperature hP hm hst hext hmv hL hE)
    · rcases hC b m m' s a f hst hext hmv hL hE with hp | ⟨u₂, m₂, v₂, s₂, a₂, f₂, hv, hst₂⟩ |
          hsp
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨u₂, m₂, v₂, s₂, a₂, f₂, by omega, hst₂⟩)
      · exact Or.inr (Or.inr hsp)

end Assemble

variable (Label) in
/-- **Row 34, no-conflict branch, as a named hypothesis** (same scope as `InitStatement`). -/
def CommonRouteStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
    (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
    ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k → ¬FragilePath S P →
      CommonRoute h

variable (Label) in
/-- **Row 36j, the two geometric parts**, for every non-fragile seed-anchored `P` in prefix
normal form with its typed common route. -/
def ResetPartsStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
    (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
    ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k → ¬FragilePath S P →
      CommonRoute h → ∀ m₀, IsDominant P i j k m₀ → ResetDichotomy h m₀ ∧ ClaimRContinue h m₀

/-- `CaseBReset` from the typed route (row 34) and the two geometric parts, for `j < k` (the
case `j = k` is Claim 3.11 and never reaches the reset). -/
theorem caseBReset_of_parts (hroute : CommonRouteStatement Label)
    (hparts : ResetPartsStatement Label) {S : System 2 Label} (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} {P : TypedPath 2 S.glue.interactionLaw}
    (hP : SeedAnchored S parent P) {i j k : ℕ} (h : IsShield S P i j k)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) (hnf : ¬FragilePath S P) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) : CaseBReset h m₀ := by
  obtain ⟨hD, hC⟩ := hparts S htemperature parent P hP i j k h hlen hjk hnf
    (hroute S htemperature parent P hP i j k h hlen hjk hnf) m₀ hm
  exact h.caseBReset_of htemperature hP hm hD hC

/-- **Lemma 3.1 (row 16)** from `InitStatement` (rows 33–35, 36a), the typed route (row 34)
and the two geometric parts of row 36j. -/
theorem shieldLemma_of_init_parts (hinit : InitStatement Label)
    (hroute : CommonRouteStatement Label) (hparts : ResetPartsStatement Label) :
    ShieldLemmaStatement Label := by
  intro S htemperature P hP i j k h
  have hk := h.lt_len
  obtain ⟨hQP, hQ, hQlen, -, -, hQfrag⟩ := shield_prefix_wlog hP h
  have hlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by
    have : k + 1 < (P.take (k + 2) (by omega)).nodes.length := hQ.lt_len
    omega
  obtain ⟨parent, hQa⟩ := hQP
  have hlift : PumpsWithVector S (P.take (k + 2) (by omega)) i j →
      ∃ p q, ∃ (hpq : p < q) (hq : q < P.nodes.length), PumpsAt S P p q hpq hq ∧
        pathPos P q - pathPos P p = pathPos P j - pathPos P i := by
    rintro ⟨p, q, hpq, hq, hpump, hvec⟩
    refine ⟨p, q, hpq, by rw [hlen] at hq; omega, pumpsAt_of_take P _ hpq hq hpump, ?_⟩
    have hq' : q < k + 2 := by rw [hlen] at hq; exact hq
    have hij := h.lt_ij
    have hjk := h.le_jk
    rw [pathPos_take P _ hq' (by omega), pathPos_take P _ (by omega) (by omega),
      pathPos_take P _ (by omega : j < k + 2) (by omega),
      pathPos_take P _ (by omega : i < k + 2) (by omega)] at hvec
    exact hvec
  rcases eq_or_lt_of_le h.le_jk with hjk | hjk
  · obtain ⟨hij, hj, hpump⟩ := hQ.claim311 htemperature hQa hjk
    exact Or.inl (hlift ⟨i, j, hij, hj, hpump, rfl⟩)
  · obtain ⟨m₀, hm, hfr | hinit'⟩ := hinit S htemperature parent _ hQa i j k hQ hlen hjk
    · exact Or.inr (hQfrag hfr)
    · by_cases hnf : FragilePath S (P.take (k + 2) (by omega))
      · exact Or.inr (hQfrag hnf)
      · exact Or.inl (hlift (hQ.pumps_of_init_reset htemperature hQa hm hinit'
          (caseBReset_of_parts hroute hparts htemperature hQa hQ hlen hjk hnf hm)))

end MRW20
end Tile
