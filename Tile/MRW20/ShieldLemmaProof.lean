/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Special
import Tile.MRW20.ClaimR
import Tile.MRW20.Sides

/-!
# MRW20 Lemma 3.1: the macro step and the assembly (rows 36a, 36b, 36 macro step, row 16)

MRW20 PLAN v10 §2, rows 36a/36b and the assembly of `ShieldLemmaStatement` (Sides.lean),
following the architecture reading the source analysis.

What is proved here, unconditionally from compiled rows:
* `IsShield.initial_state` (row 36b): from the row-35 initial contact (ordinary or special) and
  H1–H3 of `f₀` (`initial_partialState`), an ordinary state at `m₀`, or a pump (row 36c).
* `IsShield.ordinary_state_macro_step` (row 36 macro step, the `hstep` of
  `ordinary_state_termination`): from an ordinary state, Case A (row 36h) pumps; in Case B the
  curve of row 36i is a partial state at `m'`, and the reset of row 36j (`CaseBReset`) gives a
  pump, a larger ordinary state, or a special state, which pumps (row 36c).
* `shieldLemma_of_init_reset`: `ShieldLemmaStatement` from two named hypotheses.

Named hypotheses (not proved here):
* `InitStatement` — rows 33, 34, 35 together with the fragility exit 36a: in prefix normal form
  with `j < k`, some dominant `m₀` has `P` fragile (row 34 conflict branch, compiled on
  lean/mrw20-route3 as `TwoWay.common_route_or_conflict` with `RouteConflict.fragile`), or an
  initial ordinary contact `(u₀, m₀, v₀)` for `f₀`, or a special initial state (row 35, partial on
  lean/mrw20-route3 as `claim315_partial`; `m₀ ≤ v₀` and the cut/boundary conditions open there).
* `CaseBResetStatement` — row 36j, the reset after Case B (direct reset and Claim R with its
  continuation, the source analysis §1.2–§1.7).  Open: the route-crossing argument for a curve that
  is not the initial one.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Step

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

/-- **Row 36b** (mrw. 1977–1993; the source analysis §3.4: the initial state may be special).  Given
the row-35 initial contact for `f₀ = L_{m₀}^←` (ordinary H4 at `(u₀, m₀, v₀)`, or a special state),
`P` pumps with vector `P_iP_j` (row 36c) or `(u₀, m₀, v₀, f₀)` is an ordinary state. -/
theorem IsShield.initial_state (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hinit : (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
      ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀)) :
    PumpsWithVector S P i j ∨ ∃ u₀ v₀, OrdinaryState h m₀ u₀ m₀ v₀ 0 0 (initialCurve P m₀) := by
  rcases hinit with ⟨u₀, v₀, hc⟩ | ⟨u₀, hsp⟩
  · exact Or.inr ⟨u₀, v₀, ⟨h.initial_partialState hm, hc⟩⟩
  · exact Or.inl (h.special_pumps htemperature hP hm hsp)

/-- **Row 36j, the reset after Case B** (mrw. 2246–2360; the source analysis §1.2–§1.7, the source
analysis §3).  For an ordinary state whose extremal contact `(b, t, m')` has `m < m'` (Case B; by
row 36i the translated curve is then H1–H3 at `m'`, `IsShield.caseB_partialState`), and `P` not
fragile: `P` pumps with vector `P_iP_j`, or there is an ordinary state with middle index `> m`, or a
special state.  This is the open part of row 36j; `IsShield.claimR_pump` (ClaimR.lean) is its
branch R3. -/
def CaseBReset (h : IsShield S P i j k) (m₀ : ℕ) : Prop :=
  ∀ u m v s : ℕ, ∀ a : ℤ, ∀ f : ℤ → Point, ∀ b t m' : ℕ,
    OrdinaryState h m₀ u m v s a f → ExtremalContact P i j k u m b t m' → m < m' →
      PumpsWithVector S P i j ∨
        (∃ u' m'' v' s' : ℕ, ∃ a' : ℤ, ∃ f' : ℤ → Point,
          m < m'' ∧ OrdinaryState h m₀ u' m'' v' s' a' f') ∨
        ∃ u' m'' s' : ℕ, ∃ a' : ℤ, ∃ f' : ℤ → Point, SpecialState h m₀ u' m'' s' a' f'

/-- **Row 36, the macro step** (X4-1 §8, the source analysis §6: the `hstep` of
`ordinary_state_termination`).  From an ordinary state: by row 36e there is an extremal contact
`(b, t, m')` with `m ≤ m'` (row 36g); `m' = m` is Case A and pumps (row 36h); `m < m'` is Case B,
reset by row 36j (`CaseBReset`), where a special outcome pumps (row 36c). -/
theorem IsShield.ordinary_state_macro_step (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀) (hreset : CaseBReset h m₀) {u m v s : ℕ} {a : ℤ}
    {f : ℤ → Point} (hst : OrdinaryState h m₀ u m v s a f) : MacroTransition h m₀ m := by
  obtain ⟨b, t, m', hext⟩ := h.exists_extremal_contact hst.contact
  obtain ⟨hmv, hvm'⟩ := h.next_index_monotone hm hst hext
  rcases eq_or_lt_of_le (le_trans hmv hvm') with hA | hB
  · exact Or.inl (h.caseA_pumps htemperature hP hm hst hext hA.symm)
  · rcases hreset u m v s a f b t m' hst hext hB with hp | hord | ⟨u', m'', s', a', f', hsp⟩
    · exact Or.inl hp
    · exact Or.inr hord
    · exact Or.inl (h.special_pumps htemperature hP hm hsp)

/-- **Row 36** (mrw. 1923–2366): from the initial contact and the Case-B reset, `P` pumps with
vector `P_iP_j`. -/
theorem IsShield.pumps_of_init_reset (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hinit : (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
      ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀))
    (hreset : CaseBReset h m₀) : PumpsWithVector S P i j := by
  rcases h.initial_state htemperature hP hm hinit with hp | ⟨u₀, v₀, hst⟩
  · exact hp
  · exact h.ordinary_state_termination
      (fun _ _ _ _ _ _ hst' => h.ordinary_state_macro_step htemperature hP hm hreset hst') hst

end Step

/-! ## The assembly of `ShieldLemmaStatement` -/

variable (Label) in
/-- **Rows 33–35 with the fragility exit 36a, as one named hypothesis** (the source analysis §2,
§7).  For a seed-anchored `P` in prefix normal form (`|P| = k + 2`) with shield `(i, j, k)`, `j <
k`: some dominant index `m₀` has `P` fragile (row 34, conflict branch), or the initial ordinary
contact `(u₀, m₀, v₀)` for `f₀`, or a special initial state (row 35). -/
def InitStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
    (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
    ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k →
      ∃ m₀, IsDominant P i j k m₀ ∧
        (FragilePath S P ∨ (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
          ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀))

variable (Label) in
/-- **Row 36j as a named hypothesis**: `CaseBReset` for every non-fragile seed-anchored `P` in
prefix normal form with shield `(i, j, k)` and dominant index `m₀`. -/
def CaseBResetStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
    (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
    ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → ¬FragilePath S P →
      ∀ m₀, IsDominant P i j k m₀ → CaseBReset h m₀

/-- **Lemma 3.1 (row 16), assembled** (mrw. 712–2366).  Prefix normal form (row 17,
`shield_prefix_wlog`); `j = k` pumps at `(i, j)` (row 30, Claim 3.11); for `j < k`, either `P`
is fragile, or the induction of row 36 pumps.  Conditional on `InitStatement` (rows 33–35, 36a)
and `CaseBResetStatement` (row 36j). -/
theorem shieldLemma_of_init_reset (hinit : InitStatement Label)
    (hreset : CaseBResetStatement Label) : ShieldLemmaStatement Label := by
  intro S htemperature P hP i j k h
  have hk := h.lt_len
  obtain ⟨hQP, hQ, hQlen, -, -, hQfrag⟩ := shield_prefix_wlog hP h
  have hlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by
    have : k + 1 < (P.take (k + 2) (by omega)).nodes.length := hQ.lt_len
    omega
  obtain ⟨parent, hQa⟩ := hQP
  -- a pump of `Q` lifts to `P` with the same displacement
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
  · obtain ⟨m₀, hm, hfr | hinit'⟩ := hinit S htemperature parent (P.take (k + 2) (by omega)) hQa i j
      k hQ hlen hjk
    · exact Or.inr (hQfrag hfr)
    · by_cases hnf : FragilePath S (P.take (k + 2) (by omega))
      · exact Or.inr (hQfrag hnf)
      · exact Or.inl (hlift (hQ.pumps_of_init_reset htemperature hQa hm hinit'
          (hreset S htemperature parent (P.take (k + 2) (by omega)) hQa i j k hQ hlen hnf m₀ hm)))

end MRW20
end Tile
