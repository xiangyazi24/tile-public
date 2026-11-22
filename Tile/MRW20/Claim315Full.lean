/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Init

/-!
# MRW20 Claim 3.15: Conclusion 3 and the printed tile intersection

Compiled by the controller (mw17-sync-check int-v, 6 theorems, standard axioms); draft Pro the
source analysis, one fix (seam tile component). Source pin:
35c0947add10c3be5d181537957c5c069ba51f1e. Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d.

The existing claim315 witnesses are retained, including their entire
ordinary/special micro-contact alternative. The full theorem adds
Conclusion 3 and the printed Conclusion 4 for those same witnesses.

Point is the project's micro-grid carrier. A lattice position enters
cPlus through scale4Position.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths Route TwoWay Init

variable {Label : Type*} [DecidableEq Label]

/-- An avoiding unit walk whose final point is on the closed right side
starts on the closed right side as well. -/
theorem claim315_closedRight_start
    (κ : TwoEndedCut) (β : ℕ → Point) (N : ℕ)
    (hstep : ∀ n < N, UnitStep (β n) (β (n + 1)))
    (hoff : ∀ n ≤ N, ¬κ.OnCut (β n))
    (hR : κ.ClosedRight (β N)) :
    κ.ClosedRight (β 0) := by
  rcases hR with hon | hr
  · exact (hoff N le_rfl hon).elim
  · refine Or.inr ⟨hoff 0 (Nat.zero_le _), ?_⟩
    exact (κ.pointParity_walk β N hstep hoff N le_rfl).symm.trans hr.2

/-- Claim 3.15, Conclusion 3, for the route/contact witnesses retained
by the existing claim315 theorem. -/
theorem claim315_conclusion3
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    (hP : ProduciblePath S P) (hlen : P.nodes.length = k + 2)
    {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (h33 : TranslatedRouteInD h)
    {a b u₀ v₀ : ℕ}
    (hab : a < b) (hb : b < (cutRoute h).length)
    (hu : i + 1 ≤ u₀) (hmv : m₀ ≤ v₀)
    (hrun : ∀ d, d ≤ b - a →
      rv (cutRoute h) (a + d) = pathPos P (u₀ + d))
    (hbam : u₀ + (b - a) = m₀)
    (hc : Contact h a v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    ∀ d : ℕ, d ≤ m₀ - u₀ →
      scale4Position
        (Position.translate (fwdShift P i j) (pathPos P (u₀ + d))) ∈
          h.cPlus hm := by
  have hk := h.lt_len
  have hmk := hm.eligible.hi
  have hlo := hm.eligible.lo
  have hum : u₀ < m₀ := by omega
  have hv : j + 1 ≤ v₀ := by
    obtain ⟨parent, hanch⟩ := hP
    exact contact_ge_succ_j h hanch h33 (by omega) hc
  obtain ⟨hcu, hnc', hnot⟩ :=
    run_facts h hbam hab.le hrun hc hv hnc

  -- Contacts with either cut occur only within the initial half bond.
  have hcontact :
      ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
        (h.cut.OnCut
            (embPt P t + scale4Position (fwdShift P i j)) ∨
          (h.dominantCut hm).OnCut
            (embPt P t + scale4Position (fwdShift P i j))) →
        t ≤ 4 * u₀ + 2 := by
    intro t htlo hthi hon
    have hcore :
        ∀ s, 4 * i + 2 ≤ s → s ≤ 4 * k + 2 →
          embPt P s = embPt P t + scale4Position (fwdShift P i j) →
          t ≤ 4 * u₀ + 2 := by
      intro s hslo hshi he
      rcases trans_core_contact hk hu hum.le hmk hnc' hnot
          htlo hthi hslo hshi he.symm with
        ⟨hstart, -, -, -, -⟩ | ⟨-, -, -, -, hstart⟩ <;> omega
    rcases hon with hon | hon
    · rcases glueCut_onCut hon with ⟨s, hslo, hshi, he⟩ | hr | hr
      · exact hcore s hslo hshi he
      · exfalso
        rw [positionPath_vertexAt P (by omega),
          positionPath_vertexAt P (by omega)] at hr
        exact run_misses_south h hP h33 hb hbam hab.le hmk hrun htlo hthi hr
      · exfalso
        rw [positionPath_vertexAt P (by omega),
          positionPath_vertexAt P hk] at hr
        exact trans_misses_north h hu hmk htlo hthi hr
    · rcases h.dominantCut_onCut hm hon with
        ⟨s, hs, he⟩ | ⟨hx, hy⟩ | hr
      · exact hcore (4 * m₀ + s) (by omega) (by omega) he
      · exfalso
        have he := run_domRay h hP hlen hm h33 hb hu hbam hab hrun
          htlo hthi ⟨hx, hy.le⟩
        rw [he] at hy
        exact (lt_irrefl _) hy
      · exact (trans_misses_north h hu hmk htlo hthi hr).elim

  intro d hd
  by_cases hdzero : d = 0
  · subst d
    simpa only [add_zero, hcu] using (h.split hm).2.2 v₀ hmv hc.2.1
  have hdpos : 0 < d := Nat.pos_of_ne_zero hdzero
  have hdlim : u₀ + d ≤ m₀ := by omega
  let N : ℕ := 4 * (m₀ - (u₀ + d))
  let β : ℕ → Point :=
    fun n => embPt P (4 * (u₀ + d) + n) + scale4Position (fwdShift P i j)
  have hWlen :
      MicroPath.len (microWalk (positionPath P)) = 4 * (k + 1) := by
    unfold MicroPath.len
    rw [microWalk_length, positionPath_length]
    omega
  have hrange :
      ∀ n ≤ N,
        4 * u₀ + 2 < 4 * (u₀ + d) + n ∧
          4 * (u₀ + d) + n ≤ 4 * m₀ := by
    intro n hn
    dsimp [N] at hn
    omega
  have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
    intro n hn
    have hstepP :=
      (microWalk (positionPath P)).pt_unitStep
        (n := 4 * (u₀ + d) + n) (by
          rw [hWlen]
          dsimp [N] at hn
          omega)
    simp only [β, embPt]
    rw [show 4 * (u₀ + d) + (n + 1) =
      4 * (u₀ + d) + n + 1 by omega]
    revert hstepP
    generalize
      MicroPath.pt (microWalk (positionPath P)) (4 * (u₀ + d) + n) = p
    generalize
      MicroPath.pt (microWalk (positionPath P)) (4 * (u₀ + d) + n + 1) = q
    intro hpq
    unfold UnitStep at hpq ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hoff :
      ∀ n ≤ N, ¬h.cut.OnCut (β n) := by
    intro n hn hon
    obtain ⟨hlo', hhi'⟩ := hrange n hn
    have hcap := hcontact (4 * (u₀ + d) + n)
      (by omega) hhi' (Or.inl hon)
    omega
  have hoffDom :
      ∀ n ≤ N, ¬(h.dominantCut hm).OnCut (β n) := by
    intro n hn hon
    obtain ⟨hlo', hhi'⟩ := hrange n hn
    have hcap := hcontact (4 * (u₀ + d) + n)
      (by omega) hhi' (Or.inr hon)
    omega
  have hend : β N ∈ domRayShift P i j m₀ 1 := by
    simp only [β]
    rw [show 4 * (u₀ + d) + N = 4 * m₀ by
      dsimp [N]
      omega, embPt_tile P (by omega)]
    simp only [domRayShift, scale4Position, fwdShift, Pi.sub_apply,
      Prod.fst_add, Prod.snd_add, Set.mem_ofPred_eq]
    constructor <;> push_cast <;> linarith
  have hplus : β N ∈ h.cPlus hm :=
    h.claim39 hm 1 one_pos hend
  have hzero :
      β 0 =
        scale4Position
          (Position.translate (fwdShift P i j) (pathPos P (u₀ + d))) := by
    simp only [β, add_zero]
    rw [embPt_tile P (by omega)]
    simp only [scale4Position, Position.translate, Pi.add_apply,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  rw [← hzero]
  exact ⟨claim315_closedRight_start h.cut β N hstep hoff hplus.1,
    claim315_closedRight_start (h.dominantCut hm) β N hstep hoffDom hplus.2⟩

/-- The printed tile intersection for any retained Claim 3.15 run data.
The sets consist of typed nodes, including their actual tile types. -/
theorem claim315_run_tile_intersection
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h)
    {a b u₀ m₀ v₀ : ℕ}
    (hab : a < b) (hb : b < (cutRoute h).length)
    (hbam : u₀ + (b - a) = m₀)
    (hrun : ∀ d, d ≤ b - a →
      rv (cutRoute h) (a + d) = pathPos P (u₀ + d))
    (hseam : pathNode P u₀ =
      Node.translate (backShift P i j) (pathNode P v₀))
    (hc : Contact h a v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    ({z : Node 2 (GluePort Label) |
        ∃ n, u₀ ≤ n ∧ n ≤ m₀ ∧
          Node.translate (fwdShift P i j) (pathNode P n) = z} ∩
      {z : Node 2 (GluePort Label) |
        ∃ v, i + 1 ≤ v ∧ v ≤ k ∧ pathNode P v = z}) =
      {pathNode P v₀} := by
  have hv : j + 1 ≤ v₀ :=
    contact_ge_succ_j h hP h33 (by omega) hc
  obtain ⟨hcu, hnc', -⟩ :=
    run_facts h hbam hab.le hrun hc hv hnc
  have hseamF :
      Node.translate (fwdShift P i j) (pathNode P u₀) = pathNode P v₀ :=
    Prod.ext hcu (by simpa [Node.translate] using congrArg Prod.snd hseam)
  ext z
  constructor
  · rintro ⟨⟨n, hnu, hnm, hnz⟩, ⟨v, hvi, hvk, hvz⟩⟩
    apply Set.mem_singleton_iff.mpr
    by_cases hnu' : n = u₀
    · subst n
      exact hnz.symm.trans hseamF
    · exfalso
      apply hnc' n v (by omega) hnm hvi hvk
      exact congrArg Prod.fst (hnz.trans hvz.symm)
  · intro hz
    have hz' : z = pathNode P v₀ := Set.mem_singleton_iff.mp hz
    subst z
    refine ⟨⟨u₀, le_rfl, ?_, hseamF⟩,
      ⟨v₀, hc.1, hc.2.1, rfl⟩⟩
    omega

/-- The existing Claim 3.15 existential, with every original field and
the ordinary/special micro-contact alternative retained, extended by
Conclusion 3 and the printed tile-set Conclusion 4 for the same witnesses. -/
theorem claim315_full
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h)
    (hfull : cleanPrefix h = cutRoute h) :
    ∃ b a u₀ v₀,
      a < b ∧ b < (cutRoute h).length ∧
      i + 1 ≤ u₀ ∧ u₀ < m₀ ∧ m₀ ≤ v₀ ∧ v₀ ≤ k ∧
      (∀ d, d ≤ b - a →
        rv (cutRoute h) (a + d) = pathPos P (u₀ + d)) ∧
      u₀ + (b - a) = m₀ ∧
      pathPos P v₀ - pathPos P u₀ = pathPos P j - pathPos P i ∧
      pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) ∧
      Contact h a v₀ ∧
      (∀ v, Contact h a v → v = v₀) ∧
      (∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) ∧
      (((∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            h.cut.OnCut (embPt P t + scale4Position (fwdShift P i j)) →
            embPt P t + scale4Position (fwdShift P i j) =
              scale4Position (pathPos P v₀)) ∧
          ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            InitBoundaryPoint P k m₀
              (embPt P t + scale4Position (fwdShift P i j)) →
            embPt P t + scale4Position (fwdShift P i j) =
              scale4Position (pathPos P v₀)) ∨
        (v₀ = k ∧
          Position.translate (fwdShift P i j) (pathPos P (u₀ + 1)) =
            pathPos P (k + 1) ∧
          (∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            h.cut.OnCut (embPt P t + scale4Position (fwdShift P i j)) →
            ExitHalf P k (embPt P t + scale4Position (fwdShift P i j))) ∧
          ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            InitBoundaryPoint P k m₀
              (embPt P t + scale4Position (fwdShift P i j)) →
            ExitHalf P k (embPt P t + scale4Position (fwdShift P i j)))) ∧
      (∀ d : ℕ, d ≤ m₀ - u₀ →
        scale4Position
          (Position.translate (fwdShift P i j) (pathPos P (u₀ + d))) ∈
            h.cPlus hm) ∧
      ({z : Node 2 (GluePort Label) |
          ∃ n, u₀ ≤ n ∧ n ≤ m₀ ∧
            Node.translate (fwdShift P i j) (pathNode P n) = z} ∩
        {z : Node 2 (GluePort Label) |
          ∃ v, i + 1 ≤ v ∧ v ≤ k ∧ pathNode P v = z}) =
        {pathNode P v₀} := by
  obtain ⟨b, a, u₀, v₀, hab, hb, hu, hum, hmv, hvk, hrun, hbam,
    hshift, hseam, hc, huniq, hnc, hmicro⟩ :=
      Init.claim315 h hP hlen hjk hm h33 hfull
  refine ⟨b, a, u₀, v₀, hab, hb, hu, hum, hmv, hvk, hrun, hbam,
    hshift, hseam, hc, huniq, hnc, hmicro, ?_, ?_⟩
  · exact claim315_conclusion3 h ⟨parent, hP⟩ hlen hm h33
      hab hb hu hmv hrun hbam hc hnc
  · exact claim315_run_tile_intersection h hP h33
      hab hb hbam hrun hseam hc hnc

/-- MRW20 Claim 3.15, printed Conclusion 4 as an equality of tile sets,
under exactly the input hypotheses of the existing claim315 theorem.
The witnesses also satisfy Conclusions 1 and 2. -/
theorem claim315_conclusion4_printed
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (hlen : P.nodes.length = k + 2)
    (hjk : j < k) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (h33 : TranslatedRouteInD h) (hfull : cleanPrefix h = cutRoute h) :
    ∃ u₀ v₀, i + 1 ≤ u₀ ∧ u₀ < m₀ ∧ m₀ ≤ v₀ ∧ v₀ ≤ k ∧
      pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) ∧
      ({z : Node 2 (GluePort Label) |
          ∃ n, u₀ ≤ n ∧ n ≤ m₀ ∧
            Node.translate (fwdShift P i j) (pathNode P n) = z} ∩
        {z : Node 2 (GluePort Label) |
          ∃ v, i + 1 ≤ v ∧ v ≤ k ∧ pathNode P v = z}) =
        {pathNode P v₀} := by
  obtain ⟨b, a, u₀, v₀, hab, hb, hu, hum, hmv, hvk,
      hrun, hbam, hshift, hseam, hc, huniq, hnc, hmicro, hplus, hprinted⟩ :=
    claim315_full h hP hlen hjk hm h33 hfull
  exact ⟨u₀, v₀, hu, hum, hmv, hvk, hseam, hprinted⟩

end MRW20
end Tile
