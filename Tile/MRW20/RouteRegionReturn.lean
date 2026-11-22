/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RouteRegionSplice

/-!
# Row 33 (Claim 3.13): returns of the moved-back source block

The curve `d` moved back by `P_jP_i` carries the vertices `bv n = pos(P_n) + P_jP_i` and the
micro points `Bpt s = E[P](s) + 4·P_jP_i`.  A block `bv_{c+1}, …, bv_{c'−1}` of fresh vertices
between two route vertices `r_b = bv_c` and `r_{a'} = bv_{c'}` gives the splice of mrw.
1452–1530 (return to a later route point, `fwd_return_false`) or its reverse (return to an
earlier one, `bwd_return_false`).

* `bv`, `Bpt`, `Bpt_seg`, `Bpt_vertex`, `bv_inj`, `graphEdge_bv`, `graphVertex_bv`;
* `insBond_symm`, `insBond_bv` (a moved-back source bond whose interior micro points are
  strictly right of the route cut `ρ`);
* `deg_tail` — under DEG the dropped vertex is the terminal neighbour `tstar` of `r̂`.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Moved

variable {law : Model.InteractionLaw (GluePort Label)}

/-- `pos(P_n) + P_jP_i`. -/
def bv (P : TypedPath 2 law) (i j n : ℕ) : Position 2 :=
  Position.translate (backShift P i j) (pathPos P n)

/-- `4·P_jP_i` as a micro vector. -/
def bsh (P : TypedPath 2 law) (i j : ℕ) : Point := scale4Position (backShift P i j)

/-- Micro point `s` of `E[P] + P_jP_i`. -/
def Bpt (P : TypedPath 2 law) (i j : ℕ) (s : ℕ) : Point := Ppt P s + bsh P i j

variable {P : TypedPath 2 law} {i j : ℕ}

theorem segPt_translate (v A B : Position 2) (σ : ℕ) :
    segPt (Position.translate v A) (Position.translate v B) σ = segPt A B σ + scale4Position v := by
  simp only [segPt, Position.translate, scale4Position, Pi.add_apply, Prod.mk_add_mk]
  exact pt_eq (by ring) (by ring)

theorem scale4_translate (v A : Position 2) :
    scale4Position (Position.translate v A) = scale4Position A + scale4Position v := by
  simp only [Position.translate, scale4Position, Pi.add_apply, Prod.mk_add_mk]
  exact pt_eq (by ring) (by ring)

theorem Bpt_seg {n σ : ℕ} (hn : n + 1 < P.nodes.length) (hσ : σ ≤ 4) :
    Bpt P i j (4 * n + σ) = segPt (bv P i j n) (bv P i j (n + 1)) σ := by
  unfold Bpt bv bsh; rw [Ppt_seg P hn hσ, segPt_translate]

theorem Bpt_vertex {n : ℕ} (hn : n < P.nodes.length) :
    Bpt P i j (4 * n) = scale4Position (bv P i j n) := by
  unfold Bpt bv bsh; rw [Ppt_vertex P hn, scale4_translate]

theorem Bpt_inj {s t : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1)) (ht : t ≤ 4 * (P.nodes.length - 1))
    (e : Bpt P i j s = Bpt P i j t) : s = t :=
  Ppt_inj P hs ht (add_right_cancel e)

theorem bv_inj {n m : ℕ} (hn : n < P.nodes.length) (hm : m < P.nodes.length)
    (e : bv P i j n = bv P i j m) : n = m := by
  unfold bv Position.translate at e
  exact pathPos_inj P hn hm (add_left_cancel e)

theorem bv_adj {n : ℕ} (hn : n + 1 < P.nodes.length) : Adjacent (bv P i j n) (bv P i j (n + 1)) :=
  (pathPos_adjacent P hn).translate _

theorem unitStep_add {p q : Point} (w : Point) (h : UnitStep p q) : UnitStep (p + w) (q + w) := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨w1, w2⟩ := w
  simp only [UnitStep, Prod.mk_add_mk] at h ⊢; omega

theorem Bpt_step {s : ℕ} (hs : s < 4 * (P.nodes.length - 1)) :
    UnitStep (Bpt P i j s) (Bpt P i j (s + 1)) :=
  unitStep_add _ (show UnitStep (Ppt P s) (Ppt P (s + 1)) from
    mw_step (positionPath P) (t := s) (by rw [positionPath_length]; exact hs))

end Moved

/-! ## Inserted moved-back bonds -/

section Ins

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem graphEdge_bv {n : ℕ} (h1 : j + 1 ≤ n) (h2 : n < k) :
    GraphEdge P i j k (bv P i j n) (bv P i j (n + 1)) :=
  Or.inr (Or.inr ⟨n, h1, h2, rfl⟩)

theorem graphVertex_bv {n : ℕ} (h1 : j + 1 ≤ n) (h2 : n ≤ k) : GraphVertex P i j k (bv P i j n) :=
  Or.inr (Or.inr ⟨n, h1, h2, rfl⟩)

theorem graphEdge_symm {x y : Position 2} (h : GraphEdge P i j k x y) : GraphEdge P i j k y x := by
  unfold GraphEdge at *
  rw [Sym2.eq_swap]; exact h

theorem segPt_symm (A B : Position 2) {σ : ℕ} (hσ : σ ≤ 4) : segPt A B σ = segPt B A (4 - σ) := by
  simp only [segPt]
  exact pt_eq (by push_cast [Nat.cast_sub hσ]; ring) (by push_cast [Nat.cast_sub hσ]; ring)

theorem insBond_symm {h : IsShield S P i j k} {A B : Position 2} (hb : InsBond h A B) :
    InsBond h B A := by
  obtain ⟨hg, hp, he⟩ := hb
  refine ⟨graphEdge_symm hg, fun σ hσ => ?_, fun σ hσ E hE => ?_⟩
  · rw [segPt_symm B A hσ]; exact hp _ (by omega)
  · rw [segPt_symm B A (by omega : σ ≤ 4), segPt_symm B A (by omega : σ + 1 ≤ 4)] at hE
    have := he (3 - σ) (by omega) E
    rw [show 4 - (σ + 1) = 3 - σ by omega] at hE
    rw [show 3 - σ + 1 = 4 - σ by omega] at this
    exact this ((UnitEdge.traverses_comm _ _ _).mp hE)

/-- A moved-back source bond `bv_n bv_{n+1}` (`j+1 ≤ n < k`) whose micro points are each
strictly right of `ρ` or a point of `ρ`, every micro step having an endpoint strictly right of
`ρ` or being a cut edge of `ρ`, is an inserted bond. -/
theorem insBond_of {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {n : ℕ}
    (h1 : j + 1 ≤ n) (h2 : n < k)
    (hpt : ∀ σ ≤ 4, (rcCut hW).StrictRight (Bpt P i j (4 * n + σ)) ∨
      (rcCut hW).OnCut (Bpt P i j (4 * n + σ)))
    (hstep : ∀ σ < 4, (rcCut hW).StrictRight (Bpt P i j (4 * n + σ)) ∨
      (rcCut hW).StrictRight (Bpt P i j (4 * n + σ + 1)) ∨
      ∀ E : UnitEdge, E.Traverses (Bpt P i j (4 * n + σ)) (Bpt P i j (4 * n + σ + 1)) →
        (rcCut hW).isCutEdge E) :
    InsBond h (bv P i j n) (bv P i j (n + 1)) := by
  have hlen := h.lt_len
  refine ⟨graphEdge_bv h1 h2, fun σ hσ => ?_, fun σ hσ E hE => ?_⟩
  · rw [← Bpt_seg (by omega) hσ]
    rcases hpt σ hσ with hp | hp
    · exact Or.inr ((rcCut_nest hW).2.2.2.1 _ hp)
    · exact closedRight_of_rcOnCut hW hp
  · rw [← Bpt_seg (by omega) (by omega), ← Bpt_seg (by omega) (by omega),
      show 4 * n + (σ + 1) = 4 * n + σ + 1 by ring] at hE
    rcases hstep σ hσ with hp | hp | hp
    · exact rightEdge_of_rcStrictRight' hW hE hp
    · exact rightEdge_of_rcStrictRight hW hE hp
    · exact rcCut_inClosedRight hW E (hp E hE)

/-- An inserted moved-back bond with all three interior micro points strictly right of `ρ`. -/
theorem insBond_bv {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {n : ℕ}
    (h1 : j + 1 ≤ n) (h2 : n < k)
    (h0 : (rcCut hW).StrictRight (Bpt P i j (4 * n)) ∨ (rcCut hW).OnCut (Bpt P i j (4 * n)))
    (h4 : (rcCut hW).StrictRight (Bpt P i j (4 * n + 4)) ∨
      (rcCut hW).OnCut (Bpt P i j (4 * n + 4)))
    (hmid : ∀ σ, 1 ≤ σ → σ ≤ 3 → (rcCut hW).StrictRight (Bpt P i j (4 * n + σ))) :
    InsBond h (bv P i j n) (bv P i j (n + 1)) := by
  refine insBond_of hW h1 h2 (fun σ hσ => ?_) (fun σ hσ => ?_)
  · rcases Nat.lt_or_ge σ 1 with hs | hs
    · obtain rfl : σ = 0 := by omega
      exact h0
    · rcases Nat.lt_or_ge σ 4 with hs' | hs'
      · exact Or.inl (hmid σ hs (by omega))
      · obtain rfl : σ = 4 := by omega
        exact h4
  · rcases Nat.lt_or_ge σ 1 with hs | hs
    · obtain rfl : σ = 0 := by omega
      exact Or.inr (Or.inl (hmid 1 le_rfl (by norm_num)))
    · exact Or.inl (hmid σ hs (by omega))

end Ins

/-! ## DEG: the dropped vertex -/

section Deg

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- Under DEG, `r = r̂ ++ [tstar]`: the dropped vertex is the terminal neighbour of `r̂_last`. -/
theorem deg_tail (h : IsShield S P i j k) (hlt : (cutRoute h).length < (route h).length) :
    (route h).length = (cutRoute h).length + 1 ∧
      (route h)[(cutRoute h).length] = tstar P k (rW h) := by
  by_cases hd : FinalEdgeDeg P i j k (route h)
  · obtain ⟨pre, a, b, hr, hn, hab⟩ := normalize_deg_data hd
    have hc : cutRoute h = pre ++ [a] := hn
    have hk := glueMid_k h
    have hab' : (a = pathPos P k ∧ b = pathPos P (k + 1)) ∨
        (a = pathPos P (k + 1) ∧ b = pathPos P k) := Sym2.eq_iff.mp hab
    have hlast : lastV (rW h) = a := by
      rw [lastV_routePath (qStar_admissible h)]
      show lastPos (cutRoute h) = a
      rw [hc, lastPos_concat]
    have hts : tstar P k (rW h) = b := by
      obtain ⟨t0, t1⟩ := tstar_coords (P := P) (k := k) (W := rW h)
      unfold tδ at t0
      rw [hlast] at t0 t1
      apply position2_ext
      · rw [t0]; rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [t1]; rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hl1 : (route h).length = pre.length + 2 := by rw [hr]; simp
    have hl2 : (cutRoute h).length = pre.length + 1 := by rw [hc]; simp
    refine ⟨by omega, ?_⟩
    rw [hts]
    simp only [List.getElem_of_eq hr, hl2]
    rw [List.getElem_append_right (by omega)]
    simp
  · have : cutRoute h = route h := normalize_of_not hd
    rw [this] at hlt
    exact absurd hlt (lt_irrefl _)

end Deg

end Route
end MRW20
end Tile

/-! ## The two returns -/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Returns

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The block `bv_{c+1}, …, bv_{c'−1}`. -/
def blk (P : TypedPath 2 law) (i j c c' : ℕ) : List (Position 2) :=
  (List.range (c' - c - 1)).map fun t => bv P i j (c + 1 + t)

variable {P : TypedPath 2 law} {i j : ℕ}

theorem blk_length (c c' : ℕ) : (blk P i j c c').length = c' - c - 1 := by simp [blk]

theorem mem_blk {c c' : ℕ} {x : Position 2} (hx : x ∈ blk P i j c c') :
    ∃ n, c < n ∧ n < c' ∧ x = bv P i j n := by
  simp only [blk, List.mem_map, List.mem_range] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨c + 1 + t, by omega, by omega, rfl⟩

theorem blk_nodup {c c' : ℕ} (hc' : c' ≤ P.nodes.length) : (blk P i j c c').Nodup := by
  unfold blk
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb e
  simp only [List.mem_range] at ha hb
  have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) e
  omega

theorem chain_getElem {c c' : ℕ} (hcc : c < c') {t : ℕ}
    (ht : t < (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).length) :
    (bv P i j c :: (blk P i j c c' ++ [bv P i j c']))[t] = bv P i j (c + t) := by
  have hl : (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).length = c' - c + 1 := by
    simp [blk_length]; omega
  rcases t with _ | t
  · simp
  · simp only [List.getElem_cons_succ]
    by_cases ht' : t < c' - c - 1
    · rw [List.getElem_append_left (by rw [blk_length]; exact ht')]
      simp only [blk, List.getElem_map, List.getElem_range]
      congr 1; omega
    · rw [List.getElem_append_right (by rw [blk_length]; omega)]
      simp only [List.getElem_singleton]
      congr 1; omega

theorem chain_pairs {c c' : ℕ} (hcc : c < c') {e : Position 2 × Position 2}
    (he : e ∈ (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).zip
      (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).tail) :
    ∃ n, c ≤ n ∧ n < c' ∧ e = (bv P i j n, bv P i j (n + 1)) := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  have hl : (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).length = c' - c + 1 := by
    simp [blk_length]; omega
  refine ⟨c + m, by omega, by omega, ?_⟩
  rw [chain_getElem hcc, chain_getElem hcc]
  rfl

theorem chain_head {c c' : ℕ} (hcc : c < c') :
    (blk P i j c c' ++ [bv P i j c'])[0]'(by simp) = bv P i j (c + 1) := by
  have := chain_getElem (P := P) (i := i) (j := j) hcc (t := 1) (by simp)
  simpa using this

theorem pairs_reverse {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.reverse.zip l.reverse.tail) : (e.2, e.1) ∈ l.zip l.tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_reverse] at hm
  refine Geometry.mem_zip_tail_iff.mpr ⟨l.length - 2 - m, by omega, ?_⟩
  simp only [List.getElem_reverse]
  congr 2 <;> omega

end Returns

section ReturnsShield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem route_adj (h : IsShield S P i j k) {g : ℕ} (hg : g + 1 < (route h).length) :
    Adjacent ((route h)[g]) ((route h)[g + 1]) :=
  GraphEdge.adjacent h.lt_len (List.isChain_iff_getElem.mp (adm_tail_chain (qStar_admissible h)) g
      hg)
    h.lt_ik

/-- **The turn at a route vertex** against the route cut `ρ` of `q*`. -/
theorem turn_at (h : IsShield S P i j k) {b : ℕ} (hb : b < (cutRoute h).length)
    (hb1 : b + 1 < (route h).length) {z : Position 2} (hxz : Adjacent ((route h)[b]) z)
    (hz : (rho h).StrictRight (segPt ((route h)[b]) z 1)) :
    TurnBeats .positive (rPred h b) ((route h)[b]) ((route h)[b + 1]) z := by
  have hb' : b < (rW h).vertices.length := hb
  have hx : (rW h).vertexAt b = (route h)[b] := rW_vertexAt_route h hb
  have h1 := rho_step_in h hb'
  have hux := rPred_adj h hb'
  rw [hx] at h1 hux
  have h2 : (rho h).IsCutStep (scale4Position ((route h)[b]))
      (segPt ((route h)[b]) ((route h)[b + 1]) 1) := by
    by_cases hb2 : b + 1 < (cutRoute h).length
    · have := rho_step_out h (g := b) hb2
      rwa [hx, rW_vertexAt_route h hb2] at this
    · have hlt : (cutRoute h).length < (route h).length := by omega
      obtain ⟨-, ht⟩ := deg_tail h hlt
      have := rho_step_last h
      have hl : lastV (rW h) = (route h)[b] := by
        rw [← hx]; unfold lastV; congr 1; show (cutRoute h).length - 1 = b; omega
      rw [hl] at this
      have e : ∀ m (hm1 : m = (cutRoute h).length) (hm : m < (route h).length),
          (route h)[m] = tstar P k (rW h) := by
        intro m hm1 hm; subst hm1; exact ht
      rwa [e (b + 1) (by omega)]
  exact turnBeats_of_strictRight (rho h) hux (route_adj h hb1) hxz h1 h2 hz

/-- **Return to a later route point** (mrw. 1494–1504): the block `bv_{c+1..c'−1}` leaves the
route at `r_b = bv_c` strictly right of `ρ` and rejoins it at `r_{a'} = bv_{c'}`, `b < a'`. -/
theorem fwd_return_false (h : IsShield S P i j k) {b a' c c' : ℕ} (hba : b < a')
    (hb : b < (cutRoute h).length) (ha' : a' < (route h).length) (hc1 : j + 1 ≤ c)
    (hcc : c < c') (hck : c' ≤ k) (hrb : (route h)[b]'(by omega) = bv P i j c)
    (hra : (route h)[a'] = bv P i j c')
    (hfresh : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h ∧
      (rho h).StrictRight (scale4Position (bv P i j n)))
    (hins : ∀ n, c ≤ n → n < c' → InsBond h (bv P i j n) (bv P i j (n + 1)))
    (hz : (rho h).StrictRight (Bpt P i j (4 * c + 1))) : False := by
  have hlen := h.lt_len
  apply splice_false h hba hb ha' (blk P i j c c') (blk_nodup (by omega))
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk hx
    exact (hfresh n h1 h2).1
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk hx
    exact ⟨graphVertex_bv (by omega) (by omega),
      Or.inr ((rcCut_nest (qStar_contact h)).2.2.2.1 _ (hfresh n h1 h2).2)⟩
  · intro e he
    rw [hrb, hra] at he
    obtain ⟨n, h1, h2, rfl⟩ := chain_pairs hcc he
    exact hins n h1 h2
  · rw [hra, chain_head hcc]
    have hadj : Adjacent ((route h)[b]) (bv P i j (c + 1)) := by
      rw [hrb]; exact bv_adj (by omega)
    refine turn_at h hb (by omega) hadj ?_
    rw [hrb, ← Bpt_seg (by omega) (by norm_num)]
    exact hz

/-- **Return to an earlier route point** (mrw. 1505–1530): the block leaves the route at
`r_b = bv_c` and rejoins it at `r_{a'} = bv_{c'}`, `a' < b`; read backwards it leaves at `r_{a'}`
strictly right of `ρ`. -/
theorem bwd_return_false (h : IsShield S P i j k) {b a' c c' : ℕ} (hab : a' < b)
    (hb : b < (cutRoute h).length) (hc1 : j + 1 ≤ c)
    (hcc : c < c') (hck : c' ≤ k)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hra : (route h)[a']'(by have := (cutRoute_prefix h).length_le; omega) = bv P i j c')
    (hfresh : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h ∧
      (rho h).StrictRight (scale4Position (bv P i j n)))
    (hins : ∀ n, c ≤ n → n < c' → InsBond h (bv P i j n) (bv P i j (n + 1)))
    (hz : (rho h).StrictRight (Bpt P i j (4 * (c' - 1) + 3))) : False := by
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  apply splice_false h hab (by omega) (by omega) (blk P i j c c').reverse
    (List.nodup_reverse.mpr (blk_nodup (by omega)))
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk (List.mem_reverse.mp hx)
    exact (hfresh n h1 h2).1
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk (List.mem_reverse.mp hx)
    exact ⟨graphVertex_bv (by omega) (by omega),
      Or.inr ((rcCut_nest (qStar_contact h)).2.2.2.1 _ (hfresh n h1 h2).2)⟩
  · intro e he
    rw [hrb, hra] at he
    have hrev : bv P i j c' :: ((blk P i j c c').reverse ++ [bv P i j c]) =
        (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).reverse := by simp
    rw [hrev] at he
    obtain ⟨n, h1, h2, he'⟩ := chain_pairs hcc (pairs_reverse he)
    have : e = (bv P i j (n + 1), bv P i j n) := by
      obtain ⟨e1, e2⟩ := e; simp only [Prod.mk.injEq] at he'; rw [he'.1, he'.2]
    rw [this]
    exact insBond_symm (hins n h1 h2)
  · have hz0 : ((blk P i j c c').reverse ++ [(route h)[b]])[0]'(by simp) = bv P i j (c' - 1) := by
      by_cases hc : c + 1 < c'
      · rw [List.getElem_append_left (by simp [blk_length]; omega), List.getElem_reverse]
        simp only [blk, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
        congr 1; omega
      · rw [List.getElem_append_right (by simp [blk_length]; omega)]
        simp only [List.getElem_singleton, hrb]
        congr 1; omega
    rw [hz0]
    have hadj : Adjacent ((route h)[a']) (bv P i j (c' - 1)) := by
      rw [hra]
      have := bv_adj (P := P) (i := i) (j := j) (n := c' - 1) (by omega)
      rw [show c' - 1 + 1 = c' by omega] at this
      exact this.symm
    refine turn_at h (by omega) (by omega) hadj ?_
    rw [hra, segPt_symm _ _ (by norm_num : 1 ≤ 4)]
    have := Bpt_seg (P := P) (i := i) (j := j) (n := c' - 1) (σ := 3) (by omega) (by norm_num)
    rw [show c' - 1 + 1 = c' by omega] at this
    rw [← this]
    exact hz

end ReturnsShield

end Route
end MRW20
end Tile
