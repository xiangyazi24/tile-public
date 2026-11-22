/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ShieldConflict
import Tile.MRW20.ResetClaimR

/-!
# MRW20 Lemma 3.1, the full repaired statement (errata S43)

The repaired public Lemma 3.1 (S43): for a producible path `P` with shield `(i, j, k)` at
temperature one, `P` pumps with vector `P_iP_j`, or there is a workspace conflict witness
(`ShieldConflictWitness h`: a seed-anchored continuation `P_{0..i} Q` with `Q` in the workspace
`C` and a tile of `Q` conflicting with `P_{i+1..k}`).

Architecture (Pro the source analysis §§2, 5, 6): reduce to the prefix `P_{0..k+1}` (row 17); `j =
k` is Claim 3.11 (pump); for `j < k` run row 34 once.  Its conflict arm gives the witness (F1, then
F2 back to `P`), keeping the `RouteConflict`; its common-route arm runs Claim 3.15 and the shield
induction (rows 36a–36k with `resetPartsFullStatement`) to a pump.  There is no independent
`by_cases FragilePath` exit: the source analysis §3 gives a fragile `P` (seed `S@(−1,0)`, `P =
A,C,C,C`, shield `(0,1,2)`, `B` attachable at `(0,0)`) with a clean row 34 and no workspace witness.

* `shieldLemmaFull_of_rows (hD) : ShieldLemmaFullStatement Label` — conditional only on row 33.
* `shieldLemmaStatement_of_full`, `shieldLemma_of_rows_full`: the old `ShieldLemmaStatement`
  (pumpable with vector or fragile) as a corollary.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

variable (Label) in
/-- **Lemma 3.1, repaired** (S43; mrw. 712–717): pump with the shield vector, or a workspace
conflict witness. -/
def ShieldLemmaFullStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne →
    ∀ (P : TypedPath 2 S.glue.interactionLaw), ProduciblePath S P →
      ∀ i j k (h : IsShield S P i j k), PumpsWithVector S P i j ∨ ShieldConflictWitness h

section Adapters

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- A full agreeing route word forces the canonical clean prefix to be full (public copy of
`InitBridge.initBridge_cleanPrefix_eq`). -/
theorem cleanPrefix_eq_of_full_word (h : IsShield S P i j k) {R : TypedWord 2 (GluePort Label)}
    (hpos : TypedWord.positions R = Route.cutRoute h)
    (hagrees : ∀ n ∈ R, TwoWay.AgreesBoth P i j k n) :
    TwoWay.cleanPrefix h = Route.cutRoute h := by
  classical
  by_contra hne
  obtain ⟨x, rest, hr, hc⟩ := TwoWay.exists_first_conflict h hne
  have hx : x ∈ TypedWord.positions R := by
    rw [hpos, hr]
    simp
  obtain ⟨n, hn, rfl⟩ := TypedWord.mem_positions.mp hx
  rcases hc with ⟨a, b, ha1, ha2, hb1, hb2, ha, hb, hneType⟩
  have hA : (pathNode P a).2 = n.2 := (hagrees n hn).1 a ha1 ha2 ha
  have hB : (pathNode P b).2 = n.2 := (hagrees n hn).2 b hb1 hb2 hb
  exact hneType (hA.trans hB.symm)

/-- Claim 3.15's ordinary/special alternatives as the induction's initial contact or special
state (public copy of `InitBridge.initBridge_contact_or_special`). -/
theorem contact_or_special_of_full_word (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (h33 : Route.TranslatedRouteInD h) (hfull : TwoWay.cleanPrefix h = Route.cutRoute h) :
    (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
      ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀) := by
  obtain ⟨b, a, u₀, v₀, hab, hb, hlo, hum, hmv, hvk,
      hrun, hbam, hshift, hseam, hcontact, huniq, hnc, hcases⟩ :=
    Init.claim315 h hP hlen hjk hm h33 hfull
  have htyped : (pathNode P u₀).2 = (pathNode P v₀).2 := by
    have := congrArg Prod.snd hseam
    exact this
  have hshift1 : shiftPt P i j 1 = scale4Position (Route.fwdShift P i j) := by
    simp only [shiftPt, scale4Position, Route.fwdShift, Pi.sub_apply, one_mul]
  have hboundary : ∀ x, StateBoundaryPoint P k m₀ (initialCurve P m₀) x →
      Init.InitBoundaryPoint P k m₀ x := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩ | hrest
    · exact Or.inl ⟨rfl, by simp only [initialCurve]; omega⟩
    · exact Or.inr hrest
  rcases hcases with ⟨hcut, hbdry⟩ | ⟨hvk_eq, hnext, hcut, hbdry⟩
  · refine Or.inl ⟨u₀, v₀, ?_⟩
    refine
      { lo := hlo
        um := hum.le
        mv := hmv
        hi := hvk
        shift := hshift
        typed := htyped
        cut_once := ?_
        bdry_once := ?_ }
    · rintro x ⟨t, ht1, ht2, rfl⟩ hon
      rw [hshift1] at hon ⊢
      exact hcut t ht1 ht2 hon
    · rintro x ⟨t, ht1, ht2, rfl⟩ hbd
      rw [hshift1] at hbd ⊢
      exact hbdry t ht1 ht2 (hboundary _ hbd)
  · refine Or.inr ⟨u₀, ?_⟩
    refine
      { toPartialState := h.initial_partialState hm
        lo := hlo
        um := hum.le
        m_le_k := hm.eligible.hi
        shift_k := by simpa only [hvk_eq] using hshift
        typed := by simpa only [hvk_eq] using htyped
        shift_k1 := ?_
        cut_half := ?_
        bdry_half := ?_ }
    · funext c
      have he := congrFun hnext c
      simp only [Position.translate, Route.fwdShift, Pi.add_apply, Pi.sub_apply] at he ⊢
      omega
    · rintro x ⟨t, ht1, ht2, rfl⟩ hon
      rw [hshift1] at hon ⊢
      exact hcut t ht1 ht2 hon
    · rintro x ⟨t, ht1, ht2, rfl⟩ hbd
      rw [hshift1] at hbd ⊢
      exact hbdry t ht1 ht2 (hboundary _ hbd)

/-- A pump with the shield vector on the prefix `P_{0..k+1}` is one on `P` (row 17). -/
theorem pumpsWithVector_of_take (h : IsShield S P i j k)
    (hp : PumpsWithVector S (P.take (k + 2) (by have := h.lt_len; omega)) i j) :
    PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by simp; omega
  rcases hp with ⟨p, q, hpq, hq, hpump, hvec⟩
  have hq' : q < k + 2 := by rw [hlen] at hq; exact hq
  refine ⟨p, q, hpq, by omega, pumpsAt_of_take P _ hpq hq hpump, ?_⟩
  rw [pathPos_take P _ hq' (by omega), pathPos_take P _ (by omega : p < k + 2) (by omega),
    pathPos_take P _ (by omega : j < k + 2) (by omega),
    pathPos_take P _ (by omega : i < k + 2) (by omega)] at hvec
  exact hvec

end Adapters

/-- **Lemma 3.1, repaired, at one shield in prefix normal form** (`|P| = k + 2`, `j < k`), given
row 33 for this shield only: row 34 once, the conflict arm kept, the common-route arm through
Claim 3.15 and the shield induction. -/
theorem IsShield.pumps_or_conflict_of_route {S : System 2 Label} (htemperature : S.TemperatureOne)
    {P : TypedPath 2 S.glue.interactionLaw} {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) {i j k : ℕ} (h : IsShield S P i j k)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) (h33 : Route.TranslatedRouteInD h) :
    PumpsWithVector S P i j ∨ ShieldConflictWitness h := by
  obtain ⟨R, -, hagrees, ⟨Wi, hWi, hWi'⟩, ⟨Wj, hWj, hWj'⟩, hcases⟩ :=
    TwoWay.common_route_or_conflict htemperature hP h h33
  rcases hcases with hpos | ⟨-, hconflict, -⟩
  · have hfull : TwoWay.cleanPrefix h = Route.cutRoute h :=
      cleanPrefix_eq_of_full_word h hpos hagrees
    have hR : CommonRoute h := by
      refine ⟨R, hpos, ?_, ?_, ⟨parent, Wi, hWi, hWi'⟩, ⟨parent, Wj, hWj, hWj'⟩⟩
      · intro n hn r hr1 hr2 hnr
        exact ((hagrees n hn).1 r hr1 hr2 hnr.symm).symm
      · intro n hn r hr1 hr2 hnr
        refine ((hagrees n hn).2 r hr1 hr2 ?_).symm
        rw [hnr]
        funext c
        simp only [Position.translate, Route.backShift, Pi.add_apply, Pi.sub_apply]
        omega
    obtain ⟨m₀, hm⟩ := h.exists_dominant
    have hinit := contact_or_special_of_full_word h hP hlen hjk hm h33 hfull
    obtain ⟨hresetD, hcontinue⟩ :=
      resetPartsFullStatement S htemperature parent P hP i j k h hlen hjk h33 hR m₀ hm
    exact Or.inl (h.pumps_of_init_reset htemperature hP hm hinit
      (h.caseBReset_of htemperature hP hm hresetD hcontinue))
  · exact Or.inr (shieldConflictWitness_of_routeConflict h hjk h33 hconflict)

/-- **Lemma 3.1, repaired (S43), from row 33.**  Row 34 is run once on the prefix: its conflict
arm gives the workspace conflict witness (F1, F2); its common-route arm runs Claim 3.15 and the
shield induction to a pump with vector `P_iP_j`.  No `FragilePath` case split. -/
theorem shieldLemmaFull_of_rows
    (hD : ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
      (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
      ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k →
        Route.TranslatedRouteInD h) :
    ShieldLemmaFullStatement Label := by
  intro S htemperature P hP i j k h
  have hk := h.lt_len
  obtain ⟨hQP, hQ, -, -, -, -⟩ := shield_prefix_wlog hP h
  have hlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by simp; omega
  obtain ⟨parent, hQa⟩ := hQP
  rcases eq_or_lt_of_le h.le_jk with hjk | hjk
  · obtain ⟨hij, hj, hpump⟩ := hQ.claim311 htemperature hQa hjk
    exact Or.inl (pumpsWithVector_of_take h ⟨i, j, hij, hj, hpump, rfl⟩)
  · have h33 : Route.TranslatedRouteInD hQ := hD S htemperature parent _ hQa i j k hQ hlen hjk
    obtain ⟨R, -, hagrees, ⟨Wi, hWi, hWi'⟩, ⟨Wj, hWj, hWj'⟩, hcases⟩ :=
      TwoWay.common_route_or_conflict htemperature hQa hQ h33
    rcases hcases with hpos | ⟨-, hconflict, -⟩
    · -- the common-route arm: Claim 3.15 and the shield induction
      have hfull : TwoWay.cleanPrefix hQ = Route.cutRoute hQ :=
        cleanPrefix_eq_of_full_word hQ hpos hagrees
      have hR : CommonRoute hQ := by
        refine ⟨R, hpos, ?_, ?_, ⟨parent, Wi, hWi, hWi'⟩, ⟨parent, Wj, hWj, hWj'⟩⟩
        · intro n hn r hr1 hr2 hnr
          exact ((hagrees n hn).1 r hr1 hr2 hnr.symm).symm
        · intro n hn r hr1 hr2 hnr
          refine ((hagrees n hn).2 r hr1 hr2 ?_).symm
          rw [hnr]
          funext c
          simp only [Position.translate, Route.backShift, Pi.add_apply, Pi.sub_apply]
          omega
      obtain ⟨m₀, hm⟩ := hQ.exists_dominant
      have hinit := contact_or_special_of_full_word hQ hQa hlen hjk hm h33 hfull
      obtain ⟨hresetD, hcontinue⟩ :=
        resetPartsFullStatement S htemperature parent _ hQa i j k hQ hlen hjk h33 hR m₀ hm
      exact Or.inl (pumpsWithVector_of_take h (hQ.pumps_of_init_reset htemperature hQa hm hinit
        (hQ.caseBReset_of htemperature hQa hm hresetD hcontinue)))
    · -- the conflict arm: keep the actual row-34 conflict
      exact Or.inr (h.shieldConflictWitness_of_take
        (shieldConflictWitness_of_routeConflict hQ hjk h33 hconflict))

/-- The repaired Lemma 3.1 gives the old `ShieldLemmaStatement` (pumpable with vector, or
fragile): a workspace conflict witness makes `P` fragile. -/
theorem shieldLemmaStatement_of_full (hfull : ShieldLemmaFullStatement Label) :
    ShieldLemmaStatement Label := by
  intro S htemperature P hP i j k h
  rcases hfull S htemperature P hP i j k h with hp | hw
  · exact Or.inl hp
  · exact Or.inr (hw.fragile htemperature)

/-- `ShieldLemmaStatement` from row 33 through the repaired statement. -/
theorem shieldLemma_of_rows_full
    (hD : ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
      (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
      ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k →
        Route.TranslatedRouteInD h) :
    ShieldLemmaStatement Label :=
  shieldLemmaStatement_of_full (shieldLemmaFull_of_rows hD)

end MRW20
end Tile
