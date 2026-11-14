/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Shield

/-!
# MRW20 workspace: the curve `c`, the region `D` (rows 18, 19, 20, 31, 32)

MRW20 PLAN v10 §2 rows **18** (Claim 3.2, mrw. 796–814: `c` is simple and cuts the plane into
two connected sides; on the carrier `TwoEndedCut` (G1.0), no real-plane Jordan curve theorem),
**19** (Claim 3.3, mrw. 817–852, repaired S02/X1: the seed tiles and `P_{0..i}` are strictly
left of `c`; the proof walks along segments of `O(P,σ)` only), **20** (Claim 3.4, mrw. 859–901,
S38: the translated north ray meets the workspace only at its start point, and only on `c`),
**31** (Definition 9, mrw. 1286–1297: the cut `d` from glue `j` south to glue `k` north and
its closed right shore `D`), **32** (Claim 3.12, mrw. 1325–1328: the seed tiles and `P_{0..j}`
are strictly left of `d`).  Module map §5.2 (`MRW20/Workspace`).

Claims 3.3 and 3.12 are the two instances (glue `i`, glue `j`) of `glueCut_strictLeft`.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## Micro-point bookkeeping -/

/-- A micro-walk point of positive index lies on the bond `c` at index `l ∈ [1, 4]`. -/
theorem microWalk_pt_bond (L : LatticePath 2) {t : ℕ} (h1 : 1 ≤ t)
    (ht : t ≤ 4 * (L.vertices.length - 1)) :
    ∃ c l, c + 1 < L.vertices.length ∧ 1 ≤ l ∧ l ≤ 4 ∧ t = 4 * c + l ∧
      MicroPath.pt (microWalk L) t = segPt (L.vertexAt c) (L.vertexAt (c + 1)) l := by
  refine ⟨(t - 1) / 4, t - 4 * ((t - 1) / 4), by omega, by omega, by omega, by omega, ?_⟩
  have := microWalk_glue L (c := (t - 1) / 4) (by omega) (k := t - 4 * ((t - 1) / 4)) (by omega)
  rwa [show 4 * ((t - 1) / 4) + (t - 4 * ((t - 1) / 4)) = t by omega] at this

/-- Two unit segments through a common micro point share an endpoint. -/
theorem segPt_share {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D) {k l : ℕ}
    (hk : k ≤ 4) (hl : l ≤ 4) (e : segPt A B k = segPt C D l) :
    A = C ∨ A = D ∨ B = C ∨ B = D := by
  have key : (A 0 = C 0 ∧ A 1 = C 1) ∨ (A 0 = D 0 ∧ A 1 = D 1) ∨ (B 0 = C 0 ∧ B 1 = C 1) ∨
      (B 0 = D 0 ∧ B 1 = D 1) := by
    rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
      rcases segPt_cases hCD with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
      rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rcases key with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (position2_ext h0 h1)
  · exact Or.inr (Or.inl (position2_ext h0 h1))
  · exact Or.inr (Or.inr (Or.inl (position2_ext h0 h1)))
  · exact Or.inr (Or.inr (Or.inr (position2_ext h0 h1)))

/-- Two different unit segments from a common endpoint `A` meet only at `A`. -/
theorem segPt_fan {A B C : Position 2} (hAB : Adjacent A B) (hAC : Adjacent A C) (hBC : B ≠ C)
    {k l : ℕ} (hk : k ≤ 4) (hl : l ≤ 4) (e : segPt A B k = segPt A C l) : k = 0 := by
  have hBC' : ¬(B 0 = C 0 ∧ B 1 = C 1) := fun h => hBC (position2_ext h.1 h.2)
  rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
    rcases segPt_cases hAC with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
    rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-- A micro-walk point with index in `[4a + 2, 4b + 2]` is a cut point of the glue cut. -/
theorem glueCut_onCut_core {L : LatticePath 2} {a b : ℕ} {hab : a ≤ b}
    {hb : b + 1 < L.vertices.length} {d0 d1 : AxisSign}
    {hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1))}
    {hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1))}
    {hnd : a = b → d0 ≠ d1} {t : ℕ} (h1 : 4 * a + 2 ≤ t) (h2 : t ≤ 4 * b + 2) :
    (glueCut L hab hb d0 d1 hv0 hv1 hnd).OnCut (MicroPath.pt (microWalk L) t) := by
  refine ⟨((t - (4 * a + 2) : ℕ) : ℤ), ?_⟩
  rw [TwoEndedCut.cutPt_nat (by rw [glueCut_m]; omega)]
  show MicroPath.pt (glueCore L hab hb) _ = _
  rw [glueCore_pt L hab hb (by omega)]
  congr 1
  omega

/-! ## Row 18: Claim 3.2 -/

section Claim32

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 18 — Claim 3.2** (mrw. 796–814; SL2/G1.0).  The cut `c` of the shield is a simple
two-ended curve (`cutPt` injective, mixed tails south/north), every micro point is on `c`,
strictly left or strictly right of it (and not both), each side is connected (cells of equal
side parity are joined by a dual walk avoiding `c`, G1.10) and both sides are nonempty.  The
real-plane Jordan statement of the paper (Theorem B.3) is replaced by this finite parity form. -/
theorem IsShield.claim32 (h : IsShield S P i j k) :
    Function.Injective h.cut.cutPt ∧ h.cut.d0 ≠ h.cut.d1 ∧
      (∀ p, h.cut.OnCut p ∨ h.cut.StrictLeft p ∨ h.cut.StrictRight p) ∧
      (∀ p, ¬(h.cut.StrictLeft p ∧ h.cut.StrictRight p)) ∧
      (∀ c c', h.cut.sideParity c = h.cut.sideParity c' ↔ h.cut.DualReach c c') ∧
      (∃ c, h.cut.LeftCell c) ∧ (∃ c, h.cut.RightCell c) := by
  have hmix : h.cut.d0 ≠ h.cut.d1 := by
    show AxisSign.negative ≠ AxisSign.positive
    decide
  obtain ⟨h10, hl, hr⟩ := h.cut.g1_10 hmix
  have hz : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
  have hz' : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  refine ⟨h.cut.cutPt_injective, hmix, ?_, ?_, h10, hl, hr⟩
  · intro p
    by_cases hon : h.cut.OnCut p
    · exact Or.inl hon
    · rcases hz (h.cut.pointParity p) h.cut.leftValue with e | e
      · exact Or.inr (Or.inl ⟨hon, e⟩)
      · exact Or.inr (Or.inr ⟨hon, e⟩)
  · rintro p ⟨h1, h2⟩
    exact hz' _ (h1.2.symm.trans h2.2)

end Claim32

/-! ## Rows 19 and 32: the seed and the prefix are strictly left of a glue cut -/

section Shielded

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- **Rows 19 / 32, common core** (mrw. 819–852, repaired S02/X1).  Let `a ≤ b`, glue `a`
point east and be visible from the south, glue `b` be visible from the north (against
`O(P,σ)`), and let `P` be producible.  For the glue cut from glue `a` (south tail) to glue `b`
(north tail), every seed tile and every tile `P_n`, `n ≤ a`, is strictly left.

Proof: the micro point just before the midpoint of glue `a` is strictly left (it is incident to
the left cell of the first core step); from there the micro walk back to `P_0`, the anchor
segment to the parent seed tile and the seed–seed segments of a connecting chain (the seed is
an assembly) are walks along segments of `O(P,σ)`.  None of their points is a core point
(simplicity of `P`, vacancy of the seed at the tiles of `P`, and the parent is not `P_1`), and
none is on a tail (the visibility of glues `a` and `b` is against `O(P,σ)`), so the side parity
is constant along them (G1.6). -/
theorem glueCut_strictLeft {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < (positionPath P).vertices.length) (hP : ProduciblePath S P)
    (hva : GlueVisible S P a south) (hea : GluePoints P a east)
    (hvb : GlueVisible S P b north) (hnd : a = b → AxisSign.negative ≠ AxisSign.positive) :
    (∀ x ∈ S.seed.support,
      (glueCut (positionPath P) hab hb .negative .positive hva.lattice hvb.lattice hnd).StrictLeft
        (scale4Position x)) ∧
    ∀ n ≤ a,
      (glueCut (positionPath P) hab hb .negative .positive hva.lattice hvb.lattice hnd).StrictLeft
        (scale4Position (pathPos P n)) := by
  obtain ⟨parent, hanch⟩ := hP
  have hlenP : (positionPath P).vertices.length = P.nodes.length := positionPath_length P
  have VP : ∀ n, n < P.nodes.length → (positionPath P).vertexAt n = pathPos P n :=
    fun n hn => positionPath_vertexAt P hn
  set L := positionPath P with hL
  set κ := glueCut L hab hb .negative .positive hva.lattice hvb.lattice hnd with hκ
  set W := microWalk L with hW
  obtain ⟨M, hM⟩ : ∃ M, L.vertices.length = M + 1 := ⟨L.vertices.length - 1, by omega⟩
  have hWlen : MicroPath.len W = 4 * M := by
    unfold MicroPath.len; rw [hW, microWalk_length]; omega
  have Winj : ∀ t t', t ≤ 4 * M → t' ≤ 4 * M → W.pt t = W.pt t' → t = t' :=
    fun t t' ht ht' h => (e4_micro L).2.2.2 t t' (by omega) (by omega) h
  -- the seed is vacant at every tile of `P`
  have vac : ∀ n, n < P.nodes.length → pathPos P n ∉ S.seed.support := by
    intro n hn hs
    have hmem : pathNode P n ∈ P.nodes := by
      rw [pathNode_eq_getElem P hn]; exact List.getElem_mem hn
    exact hs (hanch.vacant _ hmem)
  have hpar : parent.1 ∈ S.seed.support := by
    have h1 : S.seed parent.1 = some parent.2 := hanch.parent_occupied
    show S.seed parent.1 ≠ none
    rw [h1]; exact Option.some_ne_none _
  have hadjPar : Adjacent (pathPos P 0) parent.1 := by
    obtain ⟨dir, hdir, -⟩ := hanch.parent_step
    rw [pathPos_zero]; exact ⟨dir, hdir.symm⟩
  -- points on a segment of `O(P,σ)` that are not core points are off the cut
  have offO : ∀ x, (∃ s ∈ obstacles S P, SegmentHits s x) →
      (∀ t, 4 * a + 2 ≤ t → t ≤ 4 * b + 2 → W.pt t ≠ x) → ¬κ.OnCut x := by
    rintro x ⟨s, hs, hhit⟩ hcore hon
    rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
    · exact hcore t h1 h2 he
    · rw [VP a (by omega), VP (a + 1) (by omega)] at hr
      exact hva.2 s hs x hr hhit
    · rw [VP b (by omega), VP (b + 1) (by omega)] at hr
      exact hvb.2 s hs x hr hhit
  have Wbond : ∀ t ≤ 4 * M, ∃ s ∈ obstacles S P, SegmentHits s (W.pt t) := by
    intro t ht
    obtain ⟨s, hs, hh⟩ := microWalk_hits L (by omega) (t := t) (by omega)
    exact ⟨s, pathObstacles_subset S P hs, hh⟩
  have offW : ∀ t ≤ 4 * a + 1, ¬κ.OnCut (W.pt t) := by
    intro t ht
    refine offO _ (Wbond t (by omega)) ?_
    intro t' h1 h2 he
    have := Winj t' t (by omega) (by omega) he
    omega
  have coreBond : ∀ t, 4 * a + 2 ≤ t → t ≤ 4 * b + 2 → ∃ c l, c + 1 ≤ M ∧ 1 ≤ l ∧ l ≤ 4 ∧
      W.pt t = segPt (pathPos P c) (pathPos P (c + 1)) l := by
    intro t h1 h2
    obtain ⟨c, l, hc, hl1, hl4, -, hpt⟩ := microWalk_pt_bond L (t := t) (by omega) (by omega)
    rw [VP c (by omega), VP (c + 1) (by omega)] at hpt
    exact ⟨c, l, by omega, hl1, hl4, hpt⟩
  -- seed–seed segments are off the cut
  have seedSegOff : ∀ s s', s ∈ S.seed.support → s' ∈ S.seed.support → Adjacent s s' →
      ∀ k ≤ 4, ¬κ.OnCut (segPt s s' k) := by
    intro s s' hs hs' hadj k hk
    refine offO _ ⟨(s, s'), Or.inl (Or.inr ⟨hadj, hs, hs'⟩),
      (segmentHits_iff hadj _).mpr ⟨k, hk, rfl⟩⟩ ?_
    intro t h1 h2 he
    obtain ⟨c, l, hc, hl1, hl4, hpt⟩ := coreBond t h1 h2
    rw [hpt] at he
    rcases segPt_share (pathPos_adjacent P (by omega)) hadj hl4 hk he with e | e | e | e
    · exact vac c (by omega) (by rw [e]; exact hs)
    · exact vac c (by omega) (by rw [e]; exact hs')
    · exact vac (c + 1) (by omega) (by rw [e]; exact hs)
    · exact vac (c + 1) (by omega) (by rw [e]; exact hs')
  -- the anchor segment is off the cut
  have hP1 : pathPos P 1 ≠ parent.1 := fun e => vac 1 (by omega) (by rw [e]; exact hpar)
  have anchorOff : ∀ k ≤ 4, ¬κ.OnCut (segPt (pathPos P 0) parent.1 k) := by
    intro k hk
    refine offO _ ⟨(pathPos P 0, parent.1), Or.inr ⟨pathPos_zero P, hadjPar, hpar⟩,
      (segmentHits_iff hadjPar _).mpr ⟨k, hk, rfl⟩⟩ ?_
    intro t h1 h2 he
    obtain ⟨c, l, hc, hl1, hl4, hpt⟩ := coreBond t h1 h2
    rw [hpt] at he
    rcases segPt_share (pathPos_adjacent P (by omega)) hadjPar hl4 hk he with e | e | e | e
    · have hc0 : c = 0 := pathPos_inj P (by omega) (by omega) e
      subst hc0
      have := segPt_fan (pathPos_adjacent P (a := 0) (by omega)) hadjPar hP1 hl4 hk he
      omega
    · exact vac c (by omega) (by rw [e]; exact hpar)
    · have := pathPos_inj P (by omega) (by omega) e; omega
    · exact vac (c + 1) (by omega) (by rw [e]; exact hpar)
  -- the germ: the micro point before the midpoint of glue `a` is strictly left
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P a).mp hea
  have hgerm : κ.StrictLeft (W.pt (4 * a + 1)) := by
    refine ⟨offW _ le_rfl, ?_⟩
    have hp : W.pt (4 * a + 1) = (4 * pathPos P a 0 + 1, 4 * pathPos P a 1) := by
      rw [hW, microWalk_glue L (c := a) (by omega) (k := 1) (by norm_num), VP a (by omega),
        VP (a + 1) (by omega)]
      simp only [segPt, hx1, hy1, Nat.cast_one, one_mul, Prod.mk.injEq]
      constructor <;> ring
    have hstart : κ.core.pt 0 = scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1)) :=
      glueCut_start
    rw [VP a (by omega), VP (a + 1) (by omega)] at hstart
    have hc0 : κ.cutPt 0 = (4 * pathPos P a 0 + 2, 4 * pathPos P a 1) := by
      have e2 := κ.cutPt_nat (x := 0) (by omega)
      simp only [Nat.cast_zero] at e2
      rw [e2, hstart]
      simp only [scale4Midpoint, hx1, hy1, Prod.mk.injEq]
      constructor <;> ring
    have hcm1 : κ.cutPt (-1) = (4 * pathPos P a 0 + 2, 4 * pathPos P a 1 - 1) := by
      have e1 := κ.cutPt_ray0' 1
      have hd : κ.d0.coefficient = -1 := rfl
      rw [hd] at e1
      simp only [Nat.cast_one, mul_one] at e1
      rw [e1]
      unfold TwoEndedCut.X0 TwoEndedCut.y0
      rw [hstart]
      simp only [scale4Midpoint, hx1, hy1, Prod.mk.injEq]
      constructor <;> ring
    have hcell : leftCell (κ.cutPt (-1)) (κ.cutPt 0) =
        (4 * pathPos P a 0 + 1, 4 * pathPos P a 1 - 1) := by
      rw [hcm1, hc0]
      unfold leftCell
      rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
        if_pos (by dsimp only; constructor <;> omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    have hinc : CellIncident (W.pt (4 * a + 1)) (4 * pathPos P a 0 + 1, 4 * pathPos P a 1 - 1) := by
      rw [hp]; unfold CellIncident; dsimp only; omega
    rw [κ.leftValue_eq, hcell, κ.g1_5.2.1 _ (offW _ le_rfl) _ hinc]
  -- the tiles `P_n`, `n ≤ a`
  have tileW : ∀ n, n ≤ a → W.pt (4 * n) = scale4Position (pathPos P n) := by
    intro n hn
    have := microWalk_glue L (c := n) (by omega) (k := 0) (by norm_num)
    rw [add_zero, segPt_zero, VP n (by omega)] at this
    exact this
  have walkLeft : ∀ n ≤ a, κ.StrictLeft (W.pt (4 * n)) := by
    intro n hn
    have hw := κ.pointParity_walk (fun i => W.pt (4 * n + i)) (4 * a + 1 - 4 * n)
      (fun i hi => W.pt_unitStep (by rw [hWlen]; omega))
      (fun i hi => offW _ (by omega)) _ le_rfl
    simp only [add_zero] at hw
    rw [show 4 * n + (4 * a + 1 - 4 * n) = 4 * a + 1 by omega] at hw
    exact ⟨offW _ (by omega), by rw [← hw]; exact hgerm.2⟩
  -- the parent seed tile
  have parLeft : κ.StrictLeft (scale4Position parent.1) := by
    have hw := κ.pointParity_walk (fun k => segPt (pathPos P 0) parent.1 k) 4
      (fun k _ => segPt_unitStep hadjPar k) (fun k hk => anchorOff k hk) _ le_rfl
    simp only [segPt_zero, segPt_four] at hw
    have h0 := walkLeft 0 (Nat.zero_le _)
    rw [tileW 0 (Nat.zero_le _)] at h0
    have hoff := anchorOff 4 le_rfl
    rw [segPt_four] at hoff
    exact ⟨hoff, by rw [hw]; exact h0.2⟩
  -- every seed tile, along a chain of seed–seed segments
  have seedLeft : ∀ x, Relation.ReflTransGen (RestrictedEdge Adjacent S.seed.support) parent.1 x →
      κ.StrictLeft (scale4Position x) := by
    intro x hr
    induction hr with
    | refl => exact parLeft
    | tail _ hbc ih =>
      obtain ⟨hb1, hc1, hadj⟩ := hbc
      have hw := κ.pointParity_walk (fun k => segPt _ _ k) 4
        (fun k _ => segPt_unitStep hadj k) (fun k hk => seedSegOff _ _ hb1 hc1 hadj k hk) _ le_rfl
      simp only [segPt_zero, segPt_four] at hw
      have hoff := seedSegOff _ _ hb1 hc1 hadj 4 le_rfl
      rw [segPt_four] at hoff
      exact ⟨hoff, by rw [hw]; exact ih.2⟩
  refine ⟨fun x hx => seedLeft x (S.seed_isAssembly.connected hpar hx), fun n hn => ?_⟩
  rw [← tileW n hn]
  exact walkLeft n hn

variable {i j k : ℕ}

/-- **Row 19 — Claim 3.3** (mrw. 817–852, repaired S02/X1).  For a shield `(i, j, k)` of a
producible path, every seed tile and every tile of `P_{0..i}` is strictly left of the cut `c`;
hence `dom(σ ∪ asm(P_{0..i}))` misses the workspace `C` (`claim33_not_workspace`). -/
theorem IsShield.claim33 (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support, h.cut.StrictLeft (scale4Position x)) ∧
      ∀ n ≤ i, h.cut.StrictLeft (scale4Position (pathPos P n)) :=
  glueCut_strictLeft h.lt_ik.le h.len_pos hP h.vis_i h.east_i h.vis_k _

/-- A strictly left point is not in the closed right shore. -/
theorem not_closedRight_of_strictLeft (κ : TwoEndedCut) {p : Point}
    (h : κ.StrictLeft p) : ¬κ.ClosedRight p := by
  rintro (hon | hr)
  · exact h.1 hon
  · have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
    exact hz _ (h.2.symm.trans hr.2)

/-- **Row 19 — Claim 3.3, set form** (mrw. 817–818): `dom(σ ∪ asm(P_{0..i})) ⊆ ℝ² \ C`. -/
theorem IsShield.claim33_not_workspace (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support, scale4Position x ∉ h.workspace) ∧
      ∀ n ≤ i, scale4Position (pathPos P n) ∉ h.workspace :=
  ⟨fun x hx => not_closedRight_of_strictLeft h.cut ((h.claim33 hP).1 x hx),
    fun n hn => not_closedRight_of_strictLeft h.cut ((h.claim33 hP).2 n hn)⟩

end Shielded

/-! ## Row 20: Claim 3.4 -/

section Claim34

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 20 data.** The micro point at height `n` of the closed translated ray
`l^k + P_j P_i` (start `shieldBase`, direction north). -/
def shieldRayPt {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j k n : ℕ) : Point :=
  ((shieldBase P i j k).1, (shieldBase P i j k).2 + n)

/-- **Row 20 — Claim 3.4** (mrw. 859–901, S38).  On the translated ray `l^k + P_j P_i` a point
is in the workspace `C` iff it is on `c`, and only the start point can be on `c`:
`(l^k + P_jP_i) ∩ C = (l^k + P_jP_i) ∩ c ⊆ {l^k(0) + P_jP_i}`.  Every point above the start is
strictly left of `c`. -/
theorem IsShield.claim34 (h : IsShield S P i j k) (n : ℕ) :
    (h.cut.ClosedRight (shieldRayPt P i j k n) ↔ h.cut.OnCut (shieldRayPt P i j k n)) ∧
      (h.cut.OnCut (shieldRayPt P i j k n) → n = 0) ∧
      (1 ≤ n → h.cut.StrictLeft (shieldRayPt P i j k n)) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hv := h.vector_east
  have hlenP : (positionPath P).vertices.length = P.nodes.length := positionPath_length P
  have VP : ∀ n, n < P.nodes.length → (positionPath P).vertexAt n = pathPos P n :=
    fun n hn => positionPath_vertexAt P hn
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  have hkx : pathPos P (k + 1) 0 = pathPos P k 0 + 1 ∨ pathPos P (k + 1) 0 = pathPos P k 0 - 1 := by
    rcases adjacent_coords (pathPos_adjacent P hk) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      omega
  have hb1 : (shieldBase P i j k).1 =
      2 * (pathPos P k 0 + pathPos P (k + 1) 0) + 4 * (pathPos P i 0 - pathPos P j 0) := rfl
  have hb2 : (shieldBase P i j k).2 =
      2 * (pathPos P k 1 + pathPos P (k + 1) 1) + 4 * (pathPos P i 1 - pathPos P j 1) := rfl
  have hr1 : ∀ n, (shieldRayPt P i j k n).1 = (shieldBase P i j k).1 := fun _ => rfl
  have hr2 : ∀ n : ℕ, (shieldRayPt P i j k n).2 = (shieldBase P i j k).2 + n := fun _ => rfl
  -- the open translated ray is off the cut
  have offc : ∀ n : ℕ, 1 ≤ n → ¬h.cut.OnCut (shieldRayPt P i j k n) := by
    intro n hn hon
    have hray : OnOpenRay (shieldBase P i j k) north (shieldRayPt P i j k n) := by
      rw [onOpenRay_north_iff]; exact ⟨hr1 n, by rw [hr2]; omega⟩
    rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
    · by_cases htk : t ≤ 4 * k
      · obtain ⟨c, l, hc, hl1, hl4, ht, hpt⟩ :=
          microWalk_pt_bond (positionPath P) (t := t) (by omega) (by omega)
        rw [VP c (by omega), VP (c + 1) (by omega)] at hpt
        apply h.clear c (by omega) (by omega) _ hray
        rw [← he, hpt]
        exact (segmentHits_iff (pathPos_adjacent P (by omega)) _).mpr ⟨l, hl4, rfl⟩
      · have hpt := microWalk_glue (positionPath P) (c := k) (by omega) (k := t - 4 * k) (by omega)
        rw [show 4 * k + (t - 4 * k) = t by omega, VP k (by omega), VP (k + 1) hk] at hpt
        have e1 := congrArg Prod.fst (he.symm.trans hpt)
        rw [hr1, hb1] at e1
        rcases segPt_cases (pathPos_adjacent P hk) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
            ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] at e1 <;> dsimp only at e1 <;> omega
    · rw [onOpenRay_vert_iff, VP i (by omega), VP (i + 1) (by omega)] at hr
      obtain ⟨hx, hy⟩ := hr
      apply h.clear i le_rfl (by omega) (scale4Midpoint (pathPos P i) (pathPos P (i + 1)))
      · rw [onOpenRay_north_iff]
        refine ⟨by rw [← hx, hr1], ?_⟩
        have : AxisSign.negative.coefficient = -1 := rfl
        rw [this, hr2] at hy
        omega
      · exact hits_mid (pathPos_adjacent P (by omega))
    · rw [onOpenRay_vert_iff, VP k (by omega), VP (k + 1) hk] at hr
      have hx := hr.1
      rw [hr1, hb1] at hx
      simp only [scale4Midpoint] at hx
      omega
  -- strictly left above the start (G1.18 upward)
  have hX1 : h.cut.X1 = 2 * (pathPos P k 0 + pathPos P (k + 1) 0) := by
    have e : h.cut.core.pt h.cut.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    rw [VP k (by omega), VP (k + 1) hk] at e
    unfold TwoEndedCut.X1
    rw [e]; rfl
  have up := h.cut.g1_18_up rfl rfl (shieldBase P i j k) 1 (Or.inr rfl)
    (fun n => shieldRayPt P i j k n) (fun _ => rfl) offc
  have left1 : ∀ n : ℕ, 1 ≤ n → h.cut.StrictLeft (shieldRayPt P i j k n) := by
    intro n hn
    exact ((up n hn).2.1).mpr (by rw [hX1, hb1]; omega)
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  -- the start point is on the cut or strictly left
  have base : h.cut.OnCut (shieldRayPt P i j k 0) ∨ h.cut.StrictLeft (shieldRayPt P i j k 0) := by
    by_cases hon : h.cut.OnCut (shieldRayPt P i j k 0)
    · exact Or.inl hon
    · right
      refine ⟨hon, ?_⟩
      rw [h.cut.g1_5.2.2 _ (shieldRayPt P i j k 1)
        (by unfold UnitStep; right; right; left; exact ⟨rfl, by rw [hr2, hr2]; push_cast; ring⟩)
        hon (offc 1 le_rfl)]
      exact (left1 1 le_rfl).2
  refine ⟨⟨?_, Or.inl⟩, fun hon => ?_, left1 n⟩
  · rintro (hon | hrt)
    · exact hon
    · exfalso
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases base with hon | hl
        · exact hrt.1 hon
        · exact hz _ (hl.2.symm.trans hrt.2)
      · exact hz _ ((left1 n hn).2.symm.trans hrt.2)
  · by_contra hn
    exact offc n (by omega) hon

end Claim34

/-! ## Rows 31 and 32: the cut `d` and the region `D` -/

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 31 — Definition 9** (mrw. 1286–1297).  The cut `d` of a shield: the reversed south
visibility ray `l^j`, the half bond `[l^j(0), P_{j+1}]`, `E[P_{j+1..k}]`, the half bond
`[P_k, l^k(0)]` and the north visibility ray `l^k`; on the carrier `TwoEndedCut` (G1.0) the
glue cut from glue `j` (south tail) to glue `k` (north tail).  The paper defines `d` under
`j < k` (after Claim 3.11); the carrier needs no such hypothesis (for `j = k` the core is the
single midpoint and the tails are opposite). -/
def IsShield.cutD (h : IsShield S P i j k) : TwoEndedCut :=
  glueCut (positionPath P) h.le_jk h.len_pos .negative .positive h.vis_j.lattice
    h.vis_k.lattice (fun _ => by decide)

/-- **Row 31 — the region `D`** (mrw. 1293–1295): the closed right shore of `d`. -/
def IsShield.regionD (h : IsShield S P i j k) : Set Point := {p | h.cutD.ClosedRight p}

theorem IsShield.mem_regionD (h : IsShield S P i j k) (p : Point) :
    p ∈ h.regionD ↔ h.cutD.ClosedRight p := Iff.rfl

/-- **Row 32 — Claim 3.12** (mrw. 1325–1328, the analogue of Claim 3.3 with `j`, `d`, `D`).
Every seed tile and every tile of `P_{0..j}` is strictly left of `d`. -/
theorem IsShield.claim312 (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support, h.cutD.StrictLeft (scale4Position x)) ∧
      ∀ n ≤ j, h.cutD.StrictLeft (scale4Position (pathPos P n)) :=
  glueCut_strictLeft h.le_jk h.len_pos hP h.vis_j h.east_j h.vis_k _

/-- **Row 32 — Claim 3.12, set form**: `dom(σ ∪ asm(P_{0..j})) ⊆ ℝ² \ D`. -/
theorem IsShield.claim312_not_regionD (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support, scale4Position x ∉ h.regionD) ∧
      ∀ n ≤ j, scale4Position (pathPos P n) ∉ h.regionD :=
  ⟨fun x hx => not_closedRight_of_strictLeft h.cutD ((h.claim312 hP).1 x hx),
    fun n hn => not_closedRight_of_strictLeft h.cutD ((h.claim312 hP).2 n hn)⟩

end RegionD

end MRW20
end Tile
