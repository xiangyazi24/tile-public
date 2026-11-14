/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.CaseB
import Tile.MRW20.CaseA

/-!
# MRW20 Lemma 3.1, Claim R, branch R3 (row 36j, part)

MRW20 PLAN v10 §2 row **36j** (Claim R of F4-2 §1.5, R3; second party P4-2 §2).  At a `t = 1`
Case-B step with extremal contact `(u, 1, v)` and `m < v`, Lemma A's last-contact condition **L**
(`P_b + w ∉ M` for `b ∈ (m, v)`) together with **Ẽ1** (`P_b + q·w ∉ M` for `b ∈ (m, v]`,
`q ≥ 2`) gives pumpability between `u` and `v` with vector `P_iP_j`
(`IsShield.claimR_pump`).

Proof (P4-2 §2.2–2.4, on the original region `H_n`; no transient H4′ is used):
* `OrdinaryState.claimR_noJ`: with E1, E2, L, Ẽ1, the translates `A + q·w` of the block
  `A = P_{u..v}` (`q ≥ 1`) meet `M = P_{i+1..k}` only in `P_u + w = P_v`;
* `IsShield.claimR_confined` (strong induction on `q`): `E[P_{u..v}] + q·w ⊆ H_n` — on
  `[4u, 4m]` this is row 36f; on `(4m, 4v]` every point is off `h_n` (`claimR_off`) and the
  anchor `P_v + q·w = P_u + (q + 1)·w` is strictly right of `h_n`;
* the pump certificate B3 for the half-open block `P_{u+1..v}`, as in Case A (row 36h).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

/-- No translate `P_b + q·P_iP_j` is a position of `M = P_{i+1..k}`. -/
def NoContactFrom (P : TypedPath 2 law) (i j k b q : ℕ) : Prop :=
  ∀ d, i + 1 ≤ d → d ≤ k → pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) ≠ pathPos P d

/-- **Row 36j, Lemma A's condition L** (F4-2 §1.3; X4-1 §3): `P_b + w ∉ M` for `m < b < v`. -/
def NoIntermediateContact (P : TypedPath 2 law) (i j k m v : ℕ) : Prop :=
  ∀ b, m < b → b < v → NoContactFrom P i j k b 1

/-- **Row 36j, Claim R's Ẽ1** (F4-2 §1.5): `P_b + q·w ∉ M` for `m < b ≤ v` and every `q ≥ 2`. -/
def NoHigherContact (P : TypedPath 2 law) (i j k m v : ℕ) : Prop :=
  ∀ b, m < b → b ≤ v → ∀ q, 2 ≤ q → NoContactFrom P i j k b q

end Defs

section R3

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem shiftPt_natZero (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j ((0 : ℕ) : ℤ) = 0 :=
  Prod.ext (by simp [shiftPt]) (by simp [shiftPt])

/-- Q22 (F2 §3): in an ordinary state `u < m` (`u = m` puts `P_m + w = P_v` on `c`, against H3). -/
theorem OrdinaryState.u_lt_m {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    u < m := by
  rcases eq_or_lt_of_le hst.contact.um with heq | hlt
  · exfalso
    have hk := h.lt_len
    have hlo := hst.contact.lo
    have hmv := hst.contact.mv
    have hvk := hst.contact.hi
    have hon : h.cut.OnCut (f 0 + shiftPt P i j 1) := by
      rw [hst.shape.endpoint, ← heq, hst.uv, ← embPt_tile P (by omega)]
      exact h.onCut_embPt (by omega) (by omega)
    exact hst.sep1 le_rfl hon
  · exact hlt

/-- **Claim R, the block exclusion** (P4-2 §1 item 5, §2.3).  With E1, E2 for the extremal
contact `(u, 1, v)`, L and Ẽ1: no `P_b + q·w` (`u < b ≤ v`, `q ≥ 1`) is in `M`. -/
theorem OrdinaryState.claimR_noJ {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    (hext : ExtremalContact P i j k u m u 1 v) (hL : NoIntermediateContact P i j k m v)
    (hE : NoHigherContact P i j k m v) {b q d : ℕ} (hb1 : u < b) (hb2 : b ≤ v) (hq : 1 ≤ q)
    (hd1 : i + 1 ≤ d) (hd2 : d ≤ k)
    (e : pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P d) : False := by
  rcases le_or_gt b m with hbm | hbm
  · exact hext.no_later hb1 hbm hq hd1 hd2 e
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rcases lt_or_eq_of_le hb2 with hbv | rfl
    · exact hL b hbm hbv d hd1 hd2 e
    · -- `P_v + w = P_u + 2·w`, against E2
      refine hext.no_higher (q := 2) (c := d) (by norm_num) hd1 hd2 ?_
      have hs := hst.contact.shift
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      simp only [Pi.sub_apply] at h0 h1
      rw [transEq_iff] at e ⊢
      push_cast at e ⊢
      constructor <;> linarith [e.1, e.2]
  · exact hE b hbm hb2 q hq2 d hd1 hd2 e

/-- The translate `E[P_{u..v}] + q·w` lies in `H_n`. -/
def ConfinedA (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) (q : ℕ) : Prop :=
  ∀ τ, 4 * u ≤ τ → τ ≤ 4 * v → (h.sideCut hst).ClosedRight (embPt P τ + shiftPt P i j q)

/-- A point of `E[P_{m..v}] + q·w` after its start is not a point of `E[P_{v..k}]` or of the
exit half-edge. -/
theorem OrdinaryState.claimR_noE {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    (hext : ExtremalContact P i j k u m u 1 v) (hL : NoIntermediateContact P i j k m v)
    (hE : NoHigherContact P i j k m v) {q τ t' : ℕ} (hq : 1 ≤ q) (h1 : 4 * m < τ)
    (h2 : τ ≤ 4 * v) (h1' : 4 * v ≤ t') (h2' : t' ≤ 4 * k + 2)
    (e : embPt P τ + shiftPt P i j q = embPt P t') : False := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  by_cases hτ : τ % 4 = 0
  · have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [eb] at e
    have ht' : t' % 4 = 0 := by
      refine embPt_tile_index P (by omega) ?_ e.symm
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at e
    exact hst.claimR_noJ hext hL hE (b := τ / 4) (d := t' / 4) (by omega) (by omega) hq
      (by omega) (by omega) (transEq_of_scale4 P i j _ _ _ e)
  · by_cases ht' : t' % 4 = 0
    · exfalso
      have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [ec] at e
      have e' : embPt P τ = scale4Position (pathPos P (t' / 4)) - shiftPt P i j q := by
        rw [← e]; simp
      refine hτ (embPt_tile_index P (by omega) ?_ e')
      simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
    · have eτ : τ = 4 * (τ / 4) + τ % 4 := (Nat.div_add_mod τ 4).symm
      have et : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ, et] at e
      rcases embPt_overlap P i j q (b := τ / 4) (c := t' / 4) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e with ⟨e1, e2, hl⟩ | ⟨e1, e2, hl⟩
      · by_cases hd : t' / 4 = k
        · rw [hd] at e1
          exact hst.claimR_noJ hext hL hE (b := τ / 4) (d := k) (by omega) (by omega) hq
            (by omega) le_rfl e1
        · exact hst.claimR_noJ hext hL hE (b := τ / 4 + 1) (d := t' / 4 + 1) (by omega)
            (by omega) hq (by omega) (by omega) e2
      · exact hst.claimR_noJ hext hL hE (b := τ / 4 + 1) (d := t' / 4) (by omega) (by omega) hq
          (by omega) (by omega) e2

/-- **Claim R, R3: points of `E[P_{m..v}] + q·w` after its start are off `h_n`**
(P4-2 §2.2 for `q = 1`, §2.3 for `q ≥ 2` under confinement of the translate `q − 1`). -/
theorem OrdinaryState.claimR_off {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) (hE : NoHigherContact P i j k m v) {q : ℕ}
    (hq : 1 ≤ q) (hprev : 2 ≤ q → ConfinedA h hst (q - 1)) {τ : ℕ} (h1 : 4 * m < τ)
    (h2 : τ ≤ 4 * v) : ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hside := h.side_facts hm hst
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub hq]; ring
  -- the translate `q − 1` of the point, in `H_n` when `q ≥ 2`, on `c` when `q = 1`
  have hprevpt : (2 ≤ q → (h.sideCut hst).ClosedRight
      (embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ))) ∧
      (q = 1 → embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = embPt P τ) := by
    refine ⟨fun hq2 => hprev hq2 τ (by omega) h2, fun hq1 => ?_⟩
    rw [hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero]
  have hEc : h.cut.OnCut (embPt P τ) := h.onCut_embPt (by omega) (by omega)
  rcases h.sideCut_onCut hst hon with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
      ⟨r, hr, e⟩
  · -- on `f + w`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have hz0 := (hst.inC z hz).2.mp (by rw [← e']; exact hEc)
      rw [hz0, hst.f0] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      obtain ⟨hz0, -⟩ := hst.f_closedRight hm hz hR
      rw [hz0, hst.shape.endpoint] at e'
      have hτ : τ % 4 = 0 := by
        have e'' : embPt P τ = scale4Position (pathPos P m) -
            shiftPt P i j ((q - 1 : ℕ) : ℤ) := by rw [← e']; simp
        refine embPt_tile_index P (by omega) ?_ e''
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _,
          by rw [← mul_sub]; exact dvd_mul_right _ _⟩
      have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [eb] at e'
      exact hst.claimR_noJ hext hL hE (b := τ / 4) (q := q - 1) (d := m) (by omega) (by omega)
        (by omega) (by omega) (by omega) (transEq_of_scale4 P i j _ _ _ e')
  · -- on `E[P_{u..m}] + w`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      have := (hside.2 t' (by omega) (by omega)).mp hR
      omega
  · -- on `E[P_{v..k}] ∪ [P_k, l^k(0)]`
    exact hst.claimR_noE hext hL hE hq h1 h2 h1' h2' e
  · -- on `l^k`: the translate `q − 1` meets `l^k + P_jP_i` above its base (Claim 3.4)
    have hray : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k r := by
      have e2 : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
          h.cut.cutPt (h.cut.m + r) - shiftPt P i j 1 := by
        rw [← e, hsplit, ← add_assoc, add_sub_cancel_right]
      rw [e2, h.cut.cutPt_ray1' r]
      have hc : h.cut.d1.coefficient = 1 := rfl
      have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by rw [← h.cut_end, embPt_glueMid P hk]
      have hX := congrArg Prod.fst hend
      have hY := congrArg Prod.snd hend
      simp only at hX hY
      rw [hc]
      refine Prod.ext ?_ ?_ <;>
        simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, hX, hY] <;> push_cast <;> ring
    have hL34 := (h.claim34 r).2.2 hr
    rw [← hray] at hL34
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at hL34
      exact hL34.1 hEc
    · exact not_closedRight_of_strictLeft _ hL34 (hside.1 _ (hprevpt.1 hq2))

/-- **Claim R, R3 confinement** (P4-2 §2.2–2.3): `E[P_{u..v}] + q·w ⊆ H_n` for all `q ≥ 1`. -/
theorem IsShield.claimR_confined (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) (hE : NoHigherContact P i j k m v) :
    ∀ q : ℕ, 1 ≤ q → ConfinedA h hst q := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq τ h1 h2
    have hprev : 2 ≤ q → ConfinedA h hst (q - 1) := fun hq2 => ih (q - 1) (by omega) (by omega)
    rcases le_or_gt τ (4 * m) with hτm | hτm
    · exact h.confinement hm hst hext q hq τ h1 hτm
    · have hoff : ∀ τ', 4 * m < τ' → τ' ≤ 4 * v →
          ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) :=
        fun τ' a b => hst.claimR_off hm hext hL hE hq hprev a b
      -- the anchor `P_v + q·w = P_u + (q + 1)·w`
      have hanchor : (h.sideCut hst).StrictRight (embPt P (4 * v) + shiftPt P i j q) := by
        have hCR : (h.sideCut hst).ClosedRight (embPt P (4 * v) + shiftPt P i j q) := by
          have := h.confinement hm hst hext (q + 1) (by omega) (4 * u) le_rfl (by omega)
          rwa [embPt_tile P (by omega), show ((q + 1 : ℕ) : ℤ) = 1 + q by push_cast; ring,
            shiftPt_add, ← add_assoc, hst.uv, ← embPt_tile P (by omega)] at this
        rcases hCR with hon | hR
        · exact absurd hon (hoff (4 * v) (by omega) le_rfl)
        · exact hR
      -- walk from `P_v + q·w` back to the point
      have hstep : ∀ r < 4 * v - τ, UnitStep (embPt P (4 * v - r) + shiftPt P i j q)
          (embPt P (4 * v - (r + 1)) + shiftPt P i j q) := by
        intro r hr
        apply unitStep_add
        rw [show 4 * v - r = 4 * v - (r + 1) + 1 by omega]
        exact (embPt_step P (by omega)).symm
      have hpar := (h.sideCut hst).pointParity_walk
        (fun r => embPt P (4 * v - r) + shiftPt P i j q) (4 * v - τ) hstep
        (fun r hr => hoff _ (by omega) (by omega)) (4 * v - τ) le_rfl
      simp only [Nat.sub_zero] at hpar
      rw [show 4 * v - (4 * v - τ) = τ by omega] at hpar
      exact Or.inr ⟨hoff τ hτm h2, by rw [hpar]; exact hanchor.2⟩

/-- **Row 36j, Claim R, R3** (F4-2 §1.5 R3; P4-2 §2, HOLDS).  At a `t = 1` Case-B step with
extremal contact `(u, 1, v)`, `m < v`, condition L and Ẽ1, `P` pumps between `u` and `v` with
pumping vector `P_uP_v = P_iP_j`. -/
theorem IsShield.claimR_pump (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hmv : m < v) (hL : NoIntermediateContact P i j k m v) (hE : NoHigherContact P i j k m v) :
    PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hshift := hst.contact.shift
  have huv : u < v := by omega
  have hside := h.side_facts hm hst
  have hconf := h.claimR_confined hm hst hext hL hE
  have hvec : pathPos P v - pathPos P u = pathPos P j - pathPos P i := hshift
  have hblock : ∀ c x, x ∈ P.pumpBlock u v huv (by omega) c →
      ∃ b', u < b' ∧ b' ≤ v ∧ x = pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i) := by
    intro c x hx
    obtain ⟨ρ, hρ, rfl⟩ := pumpBlock_pos P huv (by omega) hx
    exact ⟨u + 1 + ρ, by omega, by omega, by rw [hvec]⟩
  have hinH : ∀ c b' : ℕ, 1 ≤ c → u ≤ b' → b' ≤ v →
      (h.sideCut hst).ClosedRight
        (scale4Position (pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i))) := by
    intro c b' hc hb1 hb2
    have := hconf c hc (4 * b') (by omega) (by omega)
    rwa [embPt_tile P (by omega), ← scale4_translate] at this
  have hei' : Adjacent (pathPos P (u + 1)) (pathPos P u) := (pathPos_adjacent P (by omega)).symm
  obtain ⟨e, he, -⟩ := Adjacent.existsUnique_direction hei'
  have hei : Position.translate e.step (P.nodes[u + 1]'(by omega)).1 =
      (P.nodes[u]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := u + 1) (by omega), ← pathPos_eq_getElem P (n := u) (by omega)]
    exact he.symm
  have hlab : (P.nodes[v]'(by omega)).2 e.opposite = (P.nodes[u]'(by omega)).2 e.opposite := by
    have ty := hst.contact.typed
    rw [pathNode_eq_getElem P (n := u) (by omega), pathNode_eq_getElem P (n := v) (by omega)] at ty
    rw [ty]
  have hprod : ProduciblePath S P := ⟨parent, hP⟩
  have h33 := h.claim33 hprod
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP u v huv (by omega) e hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      obtain ⟨b2, hb2, hb2', e2⟩ := hblock c' _ hx'
      have e3 : pathPos P b2 + ((c' - c : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P b1 := by
        have := congrArg (fun y => y - (c : ℤ) • (pathPos P j - pathPos P i)) e2
        simp only [add_sub_cancel_right] at this
        rw [this]
        funext d
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast [Nat.cast_sub hcc.le]
        ring
      have hR := hinH (c' - c) b2 (by omega) (by omega) hb2'
      rw [e3, ← embPt_tile P (by omega)] at hR
      have := (hside.2 (4 * b1) (by omega) (by omega)).mp hR
      exact hst.claimR_noJ hext hL hE hb2 hb2' (by omega) (by omega) (by omega) e3)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx hxs
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      have hR := hside.1 _ (hinH c b1 hc (by omega) hb1')
      exact not_closedRight_of_strictLeft _ (h33.1 _ hxs) hR)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx ⟨n, hn, hnx⟩
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      rw [P.pumpWord_of_le u v huv (by omega) hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hR := hinH c b1 hc (by omega) hb1'
      rw [← hnx] at hR
      by_cases hni : n ≤ i
      · exact not_closedRight_of_strictLeft _ (h33.2 n hni) (hside.1 _ hR)
      · rw [← embPt_tile P (by omega)] at hR
        have := (hside.2 (4 * n) (by omega) (by omega)).mp hR
        omega)
  exact ⟨u, v, huv, by omega, ⟨parent, R, hR, hanch⟩, hshift⟩

end R3

end MRW20
end Tile
