/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Confinement
import Tile.MRW20.JK

/-!
# MRW20 Lemma 3.1, Case A (row 36h)

MRW20 PLAN v10 §2 row **36h** (I8, mrw. 2229–2245; X5: Lemma B.1 is not used, plan §2.2).
If the extremal contact `(a, t, m')` of an ordinary state has `m' = m`, then `m = v`
(row 36g), and `a = u`, `t = 1`: otherwise `P_a + (t − 1)·w = P_u` with `t ≥ 2` puts `P_u` in
`H_n` (row 36f), so `u ≥ v` (row 36d) and `P_iP_j = 0`.  The copies
`B_c = P_{u+1..v} + c·w` of the pump word between `u` and `v` then satisfy the hypotheses of the
pump certificate B3 (`pumpCertificate_ray`):
* `B_c ∩ B_{c'} = ∅` (`c < c'`): a common point is `P_b = P_{b'} + (c' − c)·w ∈ H_n`, so `b = v`
  (row 36d), a contact `(b', c' − c)` with `b' > u = a` against maximality (row 36e);
* `B_c` (`c ≥ 1`) lies in `H_n ⊆ C` (rows 36d, 36f), while the seed and `P_{0..i}` are strictly
  left of `c` (Claim 3.3) and `P_{i+1..u}` is outside `H_n` (row 36d);
* the seam: `P_u` and `P_v` carry the same tile type (typed H4).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

theorem pumpBlock_pos {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    {i j : ℕ} (hij : i < j) (hj : j < P.nodes.length) {c : ℕ} {x : Position 2}
    (hx : x ∈ P.pumpBlock i j hij hj c) :
    ∃ ρ < j - i, x = pathPos P (i + 1 + ρ) + (c : ℤ) • (pathPos P j - pathPos P i) := by
  obtain ⟨ρ, hρ, rfl⟩ := hx
  refine ⟨ρ, hρ, ?_⟩
  rw [P.pumpWord_eq i j hij hj c ρ hρ, pathPos_eq_getElem P (n := i + 1 + ρ) (by omega),
    pathPos_eq_getElem P hj, pathPos_eq_getElem P (n := i) (by omega)]
  funext d
  simp only [Node.translate, Position.translate, TypedPath.pumpVector, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, smul_eq_mul]
  ring

theorem scale4_translate {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j : ℕ) (p : Position 2) (q : ℤ) :
    scale4Position (p + q • (pathPos P j - pathPos P i)) = scale4Position p + shiftPt P i j q := by
  refine Prod.ext ?_ ?_ <;>
    simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul] <;> ring

section CaseA

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36h — Case A** (I8, mrw. 2229–2245; X5: no Lemma B.1).  If the extremal contact
reaches `m' = m`, then `P` pumps between `u` and `v`, with pumping vector
`P_uP_v = P_iP_j`. -/
theorem IsShield.caseA_pumps (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (hext : ExtremalContact P i j k u m b t m') (hA : m' = m) : PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hw := h.vector_east
  have hshift := hst.contact.shift
  have hsh0 := congrFun hshift 0
  simp only [Pi.sub_apply] at hsh0
  obtain ⟨hub, hbm, ht, -, -, he⟩ := hext.cand
  subst hA
  have hvm := (h.next_index_monotone hm hst hext).2
  have hmv' : m' = v := le_antisymm hmv hvm
  subst hmv'
  have huv : u < m' := by
    rcases eq_or_lt_of_le hum with rfl | hlt
    · omega
    · exact hlt
  have hside := h.side_facts hm hst
  have hconf := h.confinement hm hst hext
  -- `t = 1` and `b = u`
  have hbu : b = u := by
    obtain ⟨e0, e1⟩ := (transEq_iff P i j _ _ _).mp he
    rcases eq_or_lt_of_le ht with rfl | ht2
    · have e1 : pathPos P u + (pathPos P j - pathPos P i) = pathPos P m' := by
        rw [← hshift, add_sub_cancel]
      have he' := he
      simp only [Nat.cast_one, one_smul] at he'
      exact pathPos_inj P (by omega) (by omega) (add_right_cancel (he'.trans e1.symm))
    · exfalso
      have hsh1 := congrFun hshift 1
      simp only [Pi.sub_apply] at hsh1
      have e' : pathPos P b + ((t - 1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P u := by
        rw [transEq_iff]
        push_cast [Nat.cast_sub (by omega : 1 ≤ t)]
        constructor <;> nlinarith
      have hR := hconf (t - 1) (by omega) (4 * b) le_rfl (by omega)
      rw [embPt_tile P (by omega), scale4_of_transEq P i j _ _ _ e', ← embPt_tile P (by omega)]
          at hR
      have := (hside.2 (4 * u) (by omega) (by omega)).mp hR
      omega
  subst hbu
  have hmaxc : ∀ b' q' c : ℕ, b < b' → b' ≤ m' → 1 ≤ q' → i + 1 ≤ c → c ≤ k →
      pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P c → False := by
    intro b' q' c hb' hb'm hq' hc1 hc2 e
    rcases hext.max b' q' c ⟨by omega, hb'm, hq', hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega
  -- block points are translates `P_{b'} + c·w`, `b' ∈ [u+1, v]`, inside `H_n` for `c ≥ 1`
  have hvec : pathPos P m' - pathPos P b = pathPos P j - pathPos P i := hshift
  have hblock : ∀ c x, x ∈ P.pumpBlock b m' huv (by omega) c →
      ∃ b', b < b' ∧ b' ≤ m' ∧ x = pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i) := by
    intro c x hx
    obtain ⟨ρ, hρ, rfl⟩ := pumpBlock_pos P huv (by omega) hx
    exact ⟨b + 1 + ρ, by omega, by omega, by rw [hvec]⟩
  have hinH : ∀ c b' : ℕ, 1 ≤ c → b ≤ b' → b' ≤ m' →
      (h.sideCut hst).ClosedRight
        (scale4Position (pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i))) := by
    intro c b' hc hb1 hb2
    have := hconf c hc (4 * b') (by omega) (by omega)
    rwa [embPt_tile P (by omega), ← scale4_translate] at this
  have hei' : Adjacent (pathPos P (b + 1)) (pathPos P b) := (pathPos_adjacent P (by omega)).symm
  obtain ⟨e, he, -⟩ := Adjacent.existsUnique_direction hei'
  have hei : Position.translate e.step (P.nodes[b + 1]'(by omega)).1 =
      (P.nodes[b]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := b + 1) (by omega), ← pathPos_eq_getElem P (n := b) (by omega)]
    exact he.symm
  have hlab : (P.nodes[m']'(by omega)).2 e.opposite = (P.nodes[b]'(by omega)).2 e.opposite := by
    have ty := hst.contact.typed
    rw [pathNode_eq_getElem P (n := b) (by omega), pathNode_eq_getElem P (n := m') (by omega)] at ty
    rw [ty]
  have hprod : ProduciblePath S P := ⟨parent, hP⟩
  have h33 := h.claim33 hprod
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP b m' huv (by omega) e hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      obtain ⟨b2, hb2, hb2', e2⟩ := hblock c' _ hx'
      -- `P_{b1} = P_{b2} + (c' − c)·w`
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
      have hb1v : b1 = m' := by omega
      subst hb1v
      exact hmaxc b2 (c' - c) b1 hb2 hb2' (by omega) (by omega) (by omega) e3)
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
      rw [P.pumpWord_of_le b m' huv (by omega) hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hR := hinH c b1 hc (by omega) hb1'
      rw [← hnx] at hR
      by_cases hni : n ≤ i
      · exact not_closedRight_of_strictLeft _ (h33.2 n hni) (hside.1 _ hR)
      · rw [← embPt_tile P (by omega)] at hR
        have := (hside.2 (4 * n) (by omega) (by omega)).mp hR
        omega)
  exact ⟨b, m', huv, by omega, ⟨parent, R, hR, hanch⟩, hshift⟩

end CaseA

end MRW20
end Tile
