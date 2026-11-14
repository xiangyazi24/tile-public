/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ShieldLemmaProof
import Tile.MRW20.Init
import Tile.MRW20.CaseBReset

/-!
# Tile.MRW20.InitBridge

Bridge the full row-34/35 conclusions into InitStatement.
Intended for the merge of:
* lean/mrw20-int at e2b9f244b9db3f076f0cf30ce7dddd7d8aa7ce49;
* lean/mrw20-route3 at 63e1480204f0d4a8ad6352c17338c921c775fb22.

Row 33 remains the explicit hypothesis hD of initStatement_of_rows.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Adapters

variable {S : System 2 Label}
variable {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- A full agreeing route word forces the canonical clean prefix to be full.
The existential word returned by row 34 need not be identified with commonWord. -/
private theorem initBridge_cleanPrefix_eq
    (h : IsShield S P i j k)
    {R : TypedWord 2 (GluePort Label)}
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
  have hA : (pathNode P a).2 = n.2 :=
    (hagrees n hn).1 a ha1 ha2 ha
  have hB : (pathNode P b).2 = n.2 :=
    (hagrees n hn).2 b hb1 hb2 hb
  exact hneType (hA.trans hB.symm)

/-- Convert Claim 3.15's actual ordinary/special alternatives into the
induction's contact/state structures, with every field supplied. -/
private theorem initBridge_contact_or_special
    (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P)
    (hlen : P.nodes.length = k + 2)
    (hjk : j < k)
    {m₀ : ℕ}
    (hm : IsDominant P i j k m₀)
    (h33 : Route.TranslatedRouteInD h)
    (hfull : TwoWay.cleanPrefix h = Route.cutRoute h) :
    (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
      ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀) := by
  obtain ⟨b, a, u₀, v₀, hab, hb, hlo, hum, hmv, hvk,
      hrun, hbam, hshift, hseam, hcontact, huniq, hnc, hcases⟩ :=
    Init.claim315 h hP hlen hjk hm h33 hfull

  have htyped : (pathNode P u₀).2 = (pathNode P v₀).2 :=
    by have := congrArg Prod.snd hseam; exact this

  have hshift1 :
      shiftPt P i j 1 = scale4Position (Route.fwdShift P i j) := by
    simp only [shiftPt, scale4Position, Route.fwdShift,
      Pi.sub_apply, one_mul]

  have hboundary :
      ∀ x, StateBoundaryPoint P k m₀ (initialCurve P m₀) x →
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
      simp only [Position.translate, Route.fwdShift,
        Pi.add_apply, Pi.sub_apply] at he ⊢
      omega
    · rintro x ⟨t, ht1, ht2, rfl⟩ hon
      rw [hshift1] at hon ⊢
      exact hcut t ht1 ht2 hon
    · rintro x ⟨t, ht1, ht2, rfl⟩ hbd
      rw [hshift1] at hbd ⊢
      exact hbdry t ht1 ht2 (hboundary _ hbd)

end Adapters

/-- InitStatement from the universally quantified row-33 predicate and the
compiled rows 34/35. Prefix normalization and the j = k case are already
handled by shieldLemma_of_init_reset before it calls InitStatement. -/
theorem initStatement_of_rows
    (hD :
      ∀ (S : System 2 Label), S.TemperatureOne →
        ∀ (parent : Node 2 (GluePort Label))
          (P : TypedPath 2 S.glue.interactionLaw),
        SeedAnchored S parent P →
        ∀ i j k (h : IsShield S P i j k),
          P.nodes.length = k + 2 → j < k →
          Route.TranslatedRouteInD h) :
    InitStatement Label := by
  intro S htemperature parent P hP i j k h hlen hjk
  have h33 : Route.TranslatedRouteInD h :=
    hD S htemperature parent P hP i j k h hlen hjk
  obtain ⟨m₀, hm⟩ := h.exists_dominant
  refine ⟨m₀, hm, ?_⟩
  obtain ⟨R, hpre, hagrees, hWi, hWj, hcases⟩ :=
    TwoWay.common_route_or_conflict htemperature hP h h33
  rcases hcases with hpos | ⟨hne, hconflict, hfragile⟩
  · have hfull : TwoWay.cleanPrefix h = Route.cutRoute h :=
      initBridge_cleanPrefix_eq h hpos hagrees
    exact Or.inr
      (initBridge_contact_or_special h hP hlen hjk hm h33 hfull)
  · exact Or.inl
      (TwoWay.RouteConflict.fragile htemperature hconflict)

/-- `CommonRouteStatement` from row 33 and row 34 (`TwoWay.common_route_or_conflict`). -/
theorem commonRouteStatement_of_rows
    (hD :
      ∀ (S : System 2 Label), S.TemperatureOne →
        ∀ (parent : Node 2 (GluePort Label))
          (P : TypedPath 2 S.glue.interactionLaw),
        SeedAnchored S parent P →
        ∀ i j k (h : IsShield S P i j k),
          P.nodes.length = k + 2 → j < k →
          Route.TranslatedRouteInD h) :
    CommonRouteStatement Label := by
  intro S htemperature parent P hP i j k h hlen hjk hnf
  have h33 : Route.TranslatedRouteInD h :=
    hD S htemperature parent P hP i j k h hlen hjk
  obtain ⟨R, -, hagrees, hWi, hWj, hcases⟩ :=
    TwoWay.common_route_or_conflict htemperature hP h h33
  rcases hcases with hpos | ⟨-, -, hfragile⟩
  · refine ⟨R, hpos, fun n hn r h1 h2 hr => ((hagrees n hn).1 r h1 h2 hr.symm).symm, ?_,
      ⟨parent, hWi⟩, ⟨parent, hWj⟩⟩
    intro n hn r h1 h2 hr
    refine ((hagrees n hn).2 r h1 h2 ?_).symm
    rw [hr]
    funext c
    simp only [Position.translate, Route.backShift, Pi.add_apply, Pi.sub_apply]
    omega
  · exact absurd hfragile hnf

/-- Lemma 3.1 from row 33 and the reset parts. -/
theorem shieldLemma_of_rows
    (hD :
      ∀ (S : System 2 Label), S.TemperatureOne →
        ∀ (parent : Node 2 (GluePort Label))
          (P : TypedPath 2 S.glue.interactionLaw),
        SeedAnchored S parent P →
        ∀ i j k (h : IsShield S P i j k),
          P.nodes.length = k + 2 → j < k →
          Route.TranslatedRouteInD h)
    (hparts : ResetPartsStatement Label) : ShieldLemmaStatement Label :=
  shieldLemma_of_init_parts (initStatement_of_rows hD) (commonRouteStatement_of_rows hD) hparts

end MRW20
end Tile
