/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Route.ContactCut

/-!
# Claim 3.10 (row 29): contacts of the route with `P` occur in forward order

MRW20 PLAN v10 §2 row **29** (Claim 3.10, mrw. 1157–1257) in the repaired form R(2): proof P3
(`rounds/r03-pro-P3.md` §§2–6; F5-2 HOLDS; displays restored by P6-3), the auxiliary-cut nesting
proof, **selector-free**: it holds for every admissible route `q` (the paper's `S`,
mrw. 1131–1137, edge-aware) after actual-last-edge DEG normalisation (row 28a), and hence for the
selected route `r̂ = cutRoute h` and the raw route `r = route h`.

> **Claim 3.10.** Let `0 ≤ a < b ≤ |r| − 1`.  If `pos(P_d) = r_a` and `pos(P_e) = r_b` for some
> `d, e ∈ {i+1, …, k}`, then `d < e`.

* `forward_of_contactWalk` — the claim for any walk with the facts `ContactWalk` (no inversion:
  strong induction on `e` reduces to an inversion with minimal `e`, refuted by
  `inversion_false` of `Route/ContactCut`).
* `routePath_contact` — `r̂ = normalize (q_{1..})` of an admissible `q` has these facts: the
  curve conditions of `Admissible` give the `RightEdge` steps; DEG normalisation gives the
  terminal half segment and the final-bond rule (P3 §2.2, F5-2 §2.2).
* `claim_3_10` (every admissible route, normalised), `claim_3_10_raw` (raw route, P3 §2.3:
  inversions survive the truncation), `claim_3_10_cutRoute`, `claim_3_10_route`.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## List helpers -/

section Lists

theorem prefix_getElem {α : Type*} {l₁ l₂ : List α} (hp : l₁ <+: l₂) {n : ℕ}
    (hn : n < l₁.length) : l₂[n]'(lt_of_lt_of_le hn hp.length_le) = l₁[n] := by
  obtain ⟨t, rfl⟩ := hp
  exact List.getElem_append_left hn

theorem lastPos_eq {r : List (Position 2)} (hr : r ≠ []) : lastPos r = r.getLast hr := by
  unfold lastPos; rw [List.getLast?_eq_some_getLast hr, Option.getD_some]

theorem lastPos_cons {x : Position 2} {r : List (Position 2)} (hr : r ≠ []) :
    lastPos (x :: r) = r.getLast hr := by
  unfold lastPos
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x r), List.getLast_cons hr, Option.getD_some]

theorem lastPos_concat (pre : List (Position 2)) (x : Position 2) : lastPos (pre ++ [x]) = x := by
  unfold lastPos; rw [List.getLast?_concat, Option.getD_some]

theorem take_append_two {α : Type*} {l : List α} {g : ℕ} (h : g + 2 = l.length) :
    l = l.take g ++ [l[g]'(by omega), l[g + 1]'(by omega)] := by
  conv_lhs => rw [← List.take_append_drop g l]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_nil_of_le (by omega)]

end Lists

/-! ## The forward-order claim for a `ContactWalk` -/

section Forward

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2}

/-- No inversion: strong induction on the later index `e`; an inversion whose `e` is minimal
contradicts `inversion_false` (P3 §4: "assume `e` minimal"). -/
theorem no_inversion (hW : ContactWalk h W) : ∀ e : ℕ, ∀ {a b d : ℕ}, a < b →
    b < W.vertices.length → d ≤ k → i + 1 ≤ e → W.vertexAt a = pathPos P d →
    W.vertexAt b = pathPos P e → ¬e < d := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro a b d hab hb hdk he hda heb hed
    by_cases hmin : ∀ g, a < g → g < W.vertices.length → ∀ f, i + 1 ≤ f → f < e →
        W.vertexAt g ≠ pathPos P f
    · exact inversion_false hW ⟨hab, hb, hed, hdk, he, hda, heb, hmin⟩
    · push Not at hmin
      obtain ⟨g, hag, hg, f, hf1, hfe, hgf⟩ := hmin
      exact ih f hfe hag hg hdk hf1 hda hgf (lt_trans hfe hed)

/-- **Claim 3.10 for a `ContactWalk`.** -/
theorem forward_of_contactWalk (hW : ContactWalk h W) {a b d e : ℕ} (hab : a < b)
    (hb : b < W.vertices.length) (hdk : d ≤ k) (he : i + 1 ≤ e)
    (hda : W.vertexAt a = pathPos P d) (heb : W.vertexAt b = pathPos P e) : d < e := by
  rcases lt_trichotomy d e with h1 | h1 | h1
  · exact h1
  · subst h1
    have := W.vertexAt_inj (by omega) hb (hda.trans heb.symm)
    omega
  · exact absurd h1 (no_inversion hW e hab hb hdk he hda heb)

end Forward

/-! ## The normalised route of an admissible `q` is a `ContactWalk` -/

section Adm

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {q : List (Position 2)}

theorem adm_cons (hq : Admissible h q) : ∃ rest, q = pathPos P i :: pathPos P (i + 1) :: rest :=
  eq_cons_cons_of_take hq.firstTwo

theorem adm_tail_ne (hq : Admissible h q) : q.tail ≠ [] := by
  obtain ⟨rest, hr⟩ := adm_cons hq; rw [hr]; simp

theorem adm_tail_nodup (hq : Admissible h q) : q.tail.Nodup :=
  hq.nodup.sublist (List.tail_sublist q)

theorem adm_i_not_mem (hq : Admissible h q) : pathPos P i ∉ q.tail := by
  obtain ⟨rest, hr⟩ := adm_cons hq
  have hn := hq.nodup
  subst hr
  exact (List.nodup_cons.mp hn).1

theorem adm_tail_chain (hq : Admissible h q) : q.tail.IsChain (GraphEdge P i j k) := by
  obtain ⟨rest, hr⟩ := adm_cons hq
  have hc := hq.edges
  subst hr
  exact (List.isChain_cons_cons.mp hc).2

theorem adm_lastPos (hq : Admissible h q) : lastPos q = lastPos q.tail := by
  obtain ⟨rest, hr⟩ := adm_cons hq
  subst hr
  rw [List.tail_cons, lastPos_cons (List.cons_ne_nil _ _), lastPos_eq (List.cons_ne_nil _ _)]

theorem rhat_prefix : normalize P i j k q.tail <+: q.tail := normalize_prefix

theorem rhat_ne (hq : Admissible h q) : normalize P i j k q.tail ≠ [] :=
  normalize_ne_nil (adm_tail_ne hq)

theorem rhat_nodup (hq : Admissible h q) : (normalize P i j k q.tail).Nodup :=
  (adm_tail_nodup hq).sublist rhat_prefix.sublist

theorem rhat_chain (hq : Admissible h q) : (normalize P i j k q.tail).IsChain Adjacent := by
  have hc := (adm_tail_chain hq).imp fun {_ _} hxy => GraphEdge.adjacent h.lt_len hxy h.lt_ik
  have hp := rhat_prefix (P := P) (i := i) (j := j) (k := k) (q := q)
  rw [List.isChain_iff_getElem] at hc ⊢
  intro m hm
  rw [← prefix_getElem hp (n := m) (by omega), ← prefix_getElem hp (n := m + 1) hm]
  exact hc m (by have := hp.length_le; omega)

/-- `r̂` as a lattice path. -/
noncomputable def routePath (hq : Admissible h q) : LatticePath 2 :=
  ⟨normalize P i j k q.tail, rhat_ne hq, rhat_chain hq, rhat_nodup hq⟩

theorem routePath_vertexAt (hq : Admissible h q) {g : ℕ}
    (hg : g < (normalize P i j k q.tail).length) :
    (routePath hq).vertexAt g = (normalize P i j k q.tail)[g] :=
  LatticePath.vertexAt_eq (routePath hq) hg

theorem routePath_tail (hq : Admissible h q) {g : ℕ}
    (hg : g < (normalize P i j k q.tail).length) :
    (routePath hq).vertexAt g = q.tail[g]'(lt_of_lt_of_le hg rhat_prefix.length_le) :=
  (routePath_vertexAt hq hg).trans (prefix_getElem rhat_prefix hg).symm

theorem lastV_routePath (hq : Admissible h q) :
    lastV (routePath hq) = lastPos (normalize P i j k q.tail) := by
  have hne := rhat_ne hq
  have hl : 0 < (normalize P i j k q.tail).length := List.length_pos_iff.mpr hne
  rw [lastPos_eq hne, List.getLast_eq_getElem]
  show (routePath hq).vertexAt ((normalize P i j k q.tail).length - 1) = _
  exact routePath_vertexAt hq (by omega)

/-- The terminal half segment `[W_N, l^k(z)]` consists of terminal points of `q` when
`W_N = q_last`. -/
theorem tstar_terminal {W : LatticePath 2} (hlast : lastV W = lastPos q)
    (hx : (glueMid P k).1 = 4 * lastV W 0 + 2 ∨ (glueMid P k).1 = 4 * lastV W 0 - 2) {u : ℕ}
    (hu : u ≤ 2) : TerminalPt P k q (segPt (lastV W) (tstar P k W) u) := by
  rw [segPt_tstar]
  have hδ : (tδ P k W = 1 ∧ (glueMid P k).1 = 4 * lastV W 0 + 2) ∨
      (tδ P k W = -1 ∧ (glueMid P k).1 = 4 * lastV W 0 - 2) := by
    unfold tδ; rcases hx with hx | hx <;> rw [hx] <;> omega
  unfold TerminalPt
  rw [← hlast]
  dsimp only
  rcases hδ with ⟨hd, hX⟩ | ⟨hd, hX⟩ <;> rw [hd] <;> omega

theorem tstar_step {W : LatticePath 2}
    (hx : (glueMid P k).1 = 4 * lastV W 0 + 2 ∨ (glueMid P k).1 = 4 * lastV W 0 - 2) (u : ℕ) :
    UnitStep (segPt (lastV W) (tstar P k W) u) (segPt (lastV W) (tstar P k W) (u + 1)) := by
  rw [segPt_tstar, segPt_tstar]
  have hδ : tδ P k W = 1 ∨ tδ P k W = -1 := by
    unfold tδ; rcases hx with hx | hx <;> rw [hx] <;> omega
  unfold UnitStep
  dsimp only
  rcases hδ with hd | hd <;> rw [hd] <;> push_cast <;> omega

/-- The final bond of a non-normalised route is not `{P_k, P_{k+1}}`: such a final bond would be
a translated edge of `G` (it is neither the entry edge nor a middle edge), i.e. DEG. -/
theorem last_ne_of_not_deg (hq : Admissible h q) (hd : ¬FinalEdgeDeg P i j k q.tail) {g : ℕ}
    (hg : g + 2 = q.tail.length) :
    s(q.tail[g]'(by omega), q.tail[g + 1]'(by omega)) ≠ s(pathPos P k, pathPos P (k + 1)) := by
  intro hs
  have hik := h.lt_ik
  have hlen := h.lt_len
  have hE := List.isChain_iff_getElem.mp (adm_tail_chain hq) g (by omega)
  rcases hE with hE | ⟨n, -, hn, hE⟩ | ⟨n, hn1, hn2, hE⟩
  · rw [hE] at hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := pathPos_inj P (by omega) (by omega) h1; omega
    · have := pathPos_inj P (by omega) (by omega) h1; omega
  · rw [hE] at hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := pathPos_inj P (by omega) (by omega) h1; omega
    · have := pathPos_inj P (by omega) (by omega) h1; omega
  · exact hd ⟨q.tail.take g, _, _, take_append_two hg, hs, n, hn1, hn2, hE⟩

/-- **Row 29 / row 28a.**  The normalised route `r̂` of an admissible route is a
`ContactWalk`. -/
theorem routePath_contact (hq : Admissible h q) : ContactWalk h (routePath hq) := by
  have hne := rhat_ne hq
  have h0 : 0 < (normalize P i j k q.tail).length := List.length_pos_iff.mpr hne
  have hcurve : ∀ g (hg : g + 1 < q.tail.length), ∀ σ < 4, ∀ E : UnitEdge,
      E.Traverses (segPt q.tail[g] q.tail[g + 1] σ) (segPt q.tail[g] q.tail[g + 1] (σ + 1)) →
        h.cut.RightEdge E := fun g hg σ hσ E hE =>
    hq.curve_edges _ _ (Or.inr (Or.inl ⟨(q.tail[g], q.tail[g + 1]),
      Geometry.mem_zip_tail_iff.mpr ⟨g, hg, rfl⟩, σ, hσ, rfl, rfl⟩)) E hE
  -- the terminal facts, by DEG
  have hterm : ((glueMid P k).1 = 4 * lastV (routePath hq) 0 + 2 ∨
        (glueMid P k).1 = 4 * lastV (routePath hq) 0 - 2) ∧
      (glueMid P k).2 ≤ 4 * lastV (routePath hq) 1 ∧
      (∀ u < 2, ∀ E : UnitEdge, E.Traverses (segPt (lastV (routePath hq)) (tstar P k (routePath hq))
          u)
        (segPt (lastV (routePath hq)) (tstar P k (routePath hq)) (u + 1)) → h.cut.RightEdge E) ∧
      (∀ g, g + 2 = (routePath hq).vertices.length → s((routePath hq).vertexAt g,
        (routePath hq).vertexAt (g + 1)) ≠ s(pathPos P k, pathPos P (k + 1))) := by
    by_cases hd : FinalEdgeDeg P i j k q.tail
    · obtain ⟨pre, a, b, hr, hn, hab⟩ := normalize_deg_data hd
      have hlast : lastV (routePath hq) = a := by rw [lastV_routePath hq, hn, lastPos_concat]
      have hk := glueMid_k h
      have hab' : (a = pathPos P k ∧ b = pathPos P (k + 1)) ∨
          (a = pathPos P (k + 1) ∧ b = pathPos P k) := Sym2.eq_iff.mp hab
      have hx : (glueMid P k).1 = 4 * lastV (routePath hq) 0 + 2 ∨
          (glueMid P k).1 = 4 * lastV (routePath hq) 0 - 2 := by
        rw [hlast]; rcases hab' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      have hts : tstar P k (routePath hq) = b := by
        obtain ⟨t0, t1⟩ := tstar_coords (P := P) (k := k) (W := routePath hq)
        unfold tδ at t0
        rw [hlast] at t0 t1
        apply position2_ext
        · rw [t0]; rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · rw [t1]; rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hmem : (a, b) ∈ q.tail.zip q.tail.tail := by
        rw [hr]
        exact Geometry.mem_zip_tail_iff.mpr ⟨pre.length, by simp, by simp⟩
      refine ⟨hx, ?_, ?_, ?_⟩
      · rw [hlast]; rcases hab' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      · intro u hu E hE
        rw [hlast, hts] at hE
        exact hq.curve_edges _ _ (Or.inr (Or.inl ⟨(a, b), hmem, u, by omega, rfl, rfl⟩)) E hE
      · intro g hg hs
        have hlen : (normalize P i j k q.tail).length = pre.length + 1 := by rw [hn]; simp
        have hg' : g + 1 = pre.length := by
          change g + 2 = (normalize P i j k q.tail).length at hg; omega
        have e1 : (routePath hq).vertexAt g = pre[g] := by
          rw [routePath_vertexAt hq (by omega), List.getElem_of_eq hn,
            List.getElem_append_left (by omega)]
        have e2 : (routePath hq).vertexAt (g + 1) = a := by
          rw [routePath_vertexAt hq (by omega), List.getElem_of_eq hn,
            List.getElem_append_right (by omega)]
          simp [hg']
        rw [e1, e2, ← hab] at hs
        have hx' : pre[g] ∈ [a, b] := by
          rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp
        have hnd := adm_tail_nodup hq
        rw [hr] at hnd
        exact List.disjoint_of_nodup_append hnd (List.getElem_mem _) hx'
    · have hn := normalize_of_not hd
      have hlast : lastV (routePath hq) = lastPos q := by
        rw [lastV_routePath hq, hn, adm_lastPos hq]
      have hx : (glueMid P k).1 = 4 * lastV (routePath hq) 0 + 2 ∨
          (glueMid P k).1 = 4 * lastV (routePath hq) 0 - 2 := by
        rw [hlast]; exact hq.terminal.1
      refine ⟨hx, by rw [hlast]; exact hq.terminal.2, ?_, ?_⟩
      · intro u hu E hE
        exact hq.curve_edges _ _ (Or.inr (Or.inr ⟨tstar_step hx u,
          tstar_terminal hlast hx (by omega), tstar_terminal hlast hx (by omega)⟩)) E hE
      · intro g hg
        have hg2 : g + 2 = (normalize P i j k q.tail).length := hg
        have hg' : g + 2 = q.tail.length := hg2.trans (congrArg List.length hn)
        rw [routePath_tail hq (by omega), routePath_tail hq (by omega)]
        exact last_ne_of_not_deg hq hd hg'
  refine ⟨?_, ?_, ?_, hterm.1, hterm.2.1, hterm.2.2.1, hterm.2.2.2⟩
  · -- `r̂_0 = P_{i+1}`
    rw [routePath_tail hq h0]
    obtain ⟨rest, hr⟩ := adm_cons hq
    subst hr
    rfl
  · -- `P_i` is not visited
    intro g hg hc
    rw [routePath_tail hq hg] at hc
    exact adm_i_not_mem hq (hc ▸ List.getElem_mem _)
  · -- the bonds of `r̂` are bonds of `q_{1..}`
    intro g hg σ hσ E hE
    have hg' : g + 1 < (normalize P i j k q.tail).length := hg
    have hle := (rhat_prefix (P := P) (i := i) (j := j) (k := k) (q := q)).length_le
    rw [routePath_tail hq (by omega), routePath_tail hq hg'] at hE
    exact hcurve g (by omega) σ hσ E hE

end Adm

/-! ## Claim 3.10 -/

section Claim

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 29 — Claim 3.10** (mrw. 1157–1257), repaired form (PLAN v10 row 29, proof P3):
for **every** admissible route `q` (the paper's `S`, `Admissible`) and its DEG-normalised route
`r̂ = normalize (q_{1..})` (row 28a), if `r̂_a = pos(P_d)` and `r̂_b = pos(P_e)` with `a < b` and
`d, e ∈ {i+1, …, k}`, then `d < e`.  No selector or maximality is used. -/
theorem claim_3_10 (h : IsShield S P i j k) {q : List (Position 2)} (hq : Admissible h q)
    {a b d e : ℕ} (hab : a < b) (hb : b < (normalize P i j k q.tail).length)
    (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : (normalize P i j k q.tail)[a] = pathPos P d)
    (hb' : (normalize P i j k q.tail)[b] = pathPos P e) : d < e :=
  forward_of_contactWalk (routePath_contact hq) hab hb hd.2 he.1
    ((routePath_vertexAt hq (by omega)).trans ha') ((routePath_vertexAt hq hb).trans hb')

/-- **Row 29 — Claim 3.10 for the raw route** `q_{1..}` (P3 §2.3: every inversion of the raw
route is an inversion of `r̂`; the vertex removed by DEG is `P_{k+1}` or `P_k`, which cannot take
part in an inversion). -/
theorem claim_3_10_raw (h : IsShield S P i j k) {q : List (Position 2)} (hq : Admissible h q)
    {a b d e : ℕ} (hab : a < b) (hb : b < q.tail.length)
    (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : q.tail[a] = pathPos P d) (hb' : q.tail[b] = pathPos P e) : d < e := by
  have hlen := h.lt_len
  by_cases hbl : b < (normalize P i j k q.tail).length
  · exact claim_3_10 h hq hab hbl hd he
      ((prefix_getElem rhat_prefix (by omega)).symm.trans ha')
      ((prefix_getElem rhat_prefix hbl).symm.trans hb')
  · by_cases hdeg : FinalEdgeDeg P i j k q.tail
    · obtain ⟨pre, a', b', hr, hn, hab'⟩ := normalize_deg_data hdeg
      have hl1 : q.tail.length = pre.length + 2 := by rw [hr]; simp
      have hl2 : (normalize P i j k q.tail).length = pre.length + 1 := by rw [hn]; simp
      have hbb : b = pre.length + 1 := by omega
      have hlastb : q.tail[b] = b' := by
        rw [List.getElem_of_eq hr, List.getElem_append_right (by omega)]
        simp [hbb]
      rw [hlastb] at hb'
      rcases Sym2.eq_iff.mp hab' with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2] at hb'
        have := pathPos_inj P (by omega) (by omega) hb'
        omega
      · rw [h2] at hb'
        have hek : k = e := pathPos_inj P (by omega) (by omega) hb'
        rcases lt_or_eq_of_le hd.2 with hlt | hdk
        · omega
        · exfalso
          subst hdk
          have hsame : q.tail[a] = q.tail[b] := by rw [ha', hlastb, h2]
          have := (adm_tail_nodup hq).getElem_inj_iff.mp hsame
          omega
    · rw [normalize_of_not hdeg] at hbl
      exact absurd hb hbl

/-- **Row 29 — Claim 3.10 for `r̂ = cutRoute h`**, the normalised `≻_H`-selected route. -/
theorem claim_3_10_cutRoute (h : IsShield S P i j k) {a b d e : ℕ} (hab : a < b)
    (hb : b < (cutRoute h).length) (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : (cutRoute h)[a] = pathPos P d) (hb' : (cutRoute h)[b] = pathPos P e) : d < e :=
  claim_3_10 h (qStar_admissible h) hab hb hd he ha' hb'

/-- **Row 29 — Claim 3.10 for the route `r = route h`** of mrw. 1153–1154. -/
theorem claim_3_10_route (h : IsShield S P i j k) {a b d e : ℕ} (hab : a < b)
    (hb : b < (route h).length) (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : (route h)[a] = pathPos P d) (hb' : (route h)[b] = pathPos P e) : d < e :=
  claim_3_10_raw h (qStar_admissible h) hab hb hd he ha' hb'

end Claim

end Route
end MRW20
end Tile
