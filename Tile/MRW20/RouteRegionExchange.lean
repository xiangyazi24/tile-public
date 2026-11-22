/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RouteRegionCut

/-!
# Row 33 (Claim 3.13): exchange tools against the selected route

The exchange step of Claim 3.13 (mrw. 1394–1530) builds a word `q` from the selected route
`q* = qStar h` and a block of the curve `d` (moved back by `P_jP_i`) lying strictly right of the
route cut `ρ`, and shows `q` admissible and `≻_H`-better than `q*`, contradicting the choice of
`q*`.  This file provides the reusable parts.

* `segPt_one_heading`, `segPt_three_heading`, `turnBeats_of_strictRight` — G1.17 at a tile
  vertex read at scale four: a neighbour whose first micro point is strictly right of a cut that
  runs `u → x → y` through `4·x` beats `y` in the `.positive` turn order.
* `rho`, `rho_step_in`, `rho_step_out` — the route cut of `q*` and its cut steps at the
  route vertices.
* `InsBond`, `TermOK`, `admissible_of_pairs` — admissibility of a word whose bonds are bonds of
  `q*` or inserted bonds checked edge-aware, with the terminal of `q*` or a checked terminal.
* `not_better_than_qStar` — no admissible word other than `q*` is `succH`-above `q*`.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

/-! ## G1.17 at scale four -/

section Turn

theorem segPt_one_heading {A B : Position 2} (hAB : Adjacent A B) :
    segPt A B 1 = scale4Position A + stepVector (incomingHeading hAB) := by
  have hB := incomingHeading_spec hAB
  have h0 : B 0 = (incomingHeading hAB).step 0 + A 0 := (congrFun hB 0).trans rfl
  have h1 : B 1 = (incomingHeading hAB).step 1 + A 1 := (congrFun hB 1).trans rfl
  simp only [segPt, scale4Position, stepVector, Point.ofPosition, Prod.mk_add_mk, h0, h1,
    Nat.cast_one, one_mul]
  exact pt_eq (by ring) (by ring)

theorem segPt_three_heading {A B : Position 2} (hAB : Adjacent A B) :
    scale4Position B = segPt A B 3 + stepVector (incomingHeading hAB) := by
  have hB := incomingHeading_spec hAB
  have h0 : B 0 = (incomingHeading hAB).step 0 + A 0 := (congrFun hB 0).trans rfl
  have h1 : B 1 = (incomingHeading hAB).step 1 + A 1 := (congrFun hB 1).trans rfl
  simp only [segPt, scale4Position, stepVector, Point.ofPosition, Prod.mk_add_mk, h0, h1]
  exact pt_eq (by push_cast; ring) (by push_cast; ring)

/-- **G1.17 at a tile vertex, scale four.**  If a cut runs `segPt u x 3 → 4·x → segPt x y 1`
and the first micro point of the bond `x z` is strictly right of it, then `z` beats `y` after
the edge `u x` in the `.positive` turn order. -/
theorem turnBeats_of_strictRight (κ : TwoEndedCut) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z)
    (h1 : κ.IsCutStep (segPt u x 3) (scale4Position x))
    (h2 : κ.IsCutStep (scale4Position x) (segPt x y 1))
    (hz : κ.StrictRight (segPt x z 1)) : TurnBeats .positive u x y z := by
  have g := κ.g1_17 (h := incomingHeading hux) (o := incomingHeading hxy)
    (e := incomingHeading hxz) h1 h2 (segPt_three_heading hux) (segPt_one_heading hxy)
    (segPt_one_heading hxz) hz.1
  exact ⟨hux, hxy, hxz, g.1.mp hz⟩

/-- The mirror: a first micro point strictly left gives the opposite comparison. -/
theorem turnBeats_of_strictLeft (κ : TwoEndedCut) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z)
    (h1 : κ.IsCutStep (segPt u x 3) (scale4Position x))
    (h2 : κ.IsCutStep (scale4Position x) (segPt x y 1))
    (hz : κ.StrictLeft (segPt x z 1)) : TurnBeats .positive u x z y := by
  have g := κ.g1_17 (h := incomingHeading hux) (o := incomingHeading hxy)
    (e := incomingHeading hxz) h1 h2 (segPt_three_heading hux) (segPt_one_heading hxy)
    (segPt_one_heading hxz) hz.1
  exact ⟨hux, hxz, hxy, g.2.mp hz⟩

end Turn

/-! ## The route cut of `q*` and its steps at route vertices -/

section Rho

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- The facts `ContactWalk` of `r̂ = cutRoute h`. -/
theorem qStar_contact (h : IsShield S P i j k) :
    ContactWalk h (routePath (qStar_admissible h)) :=
  routePath_contact (qStar_admissible h)

/-- **The route cut `ρ` of the selected route** (mrw. 1349–1355). -/
noncomputable def rho (h : IsShield S P i j k) : TwoEndedCut := rcCut (qStar_contact h)

/-- `r̂` as a lattice path. -/
noncomputable abbrev rW (h : IsShield S P i j k) : LatticePath 2 := routePath (qStar_admissible h)

theorem rW_vertices (h : IsShield S P i j k) : (rW h).vertices = cutRoute h := rfl

theorem rW_vertexAt (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (rW h).vertexAt g = (cutRoute h)[g] :=
  routePath_vertexAt (qStar_admissible h) hg

/-- The `q*`-predecessor of the route vertex `g`: `P_i` for `g = 0`, `r̂_{g−1}` otherwise. -/
noncomputable def rPred (h : IsShield S P i j k) (g : ℕ) : Position 2 :=
  if g = 0 then pathPos P i else (rW h).vertexAt (g - 1)

theorem rPred_adj (h : IsShield S P i j k) {g : ℕ} (hg : g < (rW h).vertices.length) :
    Adjacent (rPred h g) ((rW h).vertexAt g) := by
  unfold rPred
  split_ifs with h0
  · subst h0
    rw [(qStar_contact h).head]
    exact pathPos_adjacent P (by have := h.lt_len; have := h.lt_ik; omega)
  · have := (rW h).adjacent_vertexAt (s := g - 1) (by omega)
    rwa [show g - 1 + 1 = g by omega] at this

/-- `ρ` enters `4·r̂_g` from the predecessor's bond. -/
theorem rho_step_in (h : IsShield S P i j k) {g : ℕ} (hg : g < (rW h).vertices.length) :
    (rho h).IsCutStep (segPt (rPred h g) ((rW h).vertexAt g) 3)
      (scale4Position ((rW h).vertexAt g)) := by
  have hW := qStar_contact h
  simp only [rW] at *
  refine ⟨((1 + 4 * g : ℕ) : ℤ), ?_, ?_⟩
  · unfold rPred
    split_ifs with h0
    · subst h0
      show (rcCut hW).cutPt _ = _
      rw [rcCut_cutPt_nat hW (by unfold rcM; omega), rcF_A hW (by omega),
        rc_Ppt_entry hW (u := 1) (by omega), hW.head]
    · have e := rcCut_bond hW (g := g - 1) (σ := 3) (by omega) (by norm_num)
      rw [show g - 1 + 1 = g by omega, show 2 + 4 * (g - 1) + 3 = 1 + 4 * g by omega] at e
      exact e
  · have e := rcCut_vertex hW hg
    rw [show ((2 + 4 * g : ℕ) : ℤ) = ((1 + 4 * g : ℕ) : ℤ) + 1 by push_cast; ring] at e
    exact e

/-- `ρ` leaves `4·r̂_g` along the bond to `r̂_{g+1}`. -/
theorem rho_step_out (h : IsShield S P i j k) {g : ℕ} (hg : g + 1 < (rW h).vertices.length) :
    (rho h).IsCutStep (scale4Position ((rW h).vertexAt g))
      (segPt ((rW h).vertexAt g) ((rW h).vertexAt (g + 1)) 1) := by
  have hW := qStar_contact h
  simp only [rW] at *
  refine ⟨((2 + 4 * g : ℕ) : ℤ), rcCut_vertex hW (by omega), ?_⟩
  have e := rcCut_bond hW hg (σ := 1) (by norm_num)
  rw [show ((2 + 4 * g + 1 : ℕ) : ℤ) = ((2 + 4 * g : ℕ) : ℤ) + 1 by push_cast; ring] at e
  exact e

/-- `ρ` leaves `4·r̂_last` along the terminal half segment. -/
theorem rho_step_last (h : IsShield S P i j k) :
    (rho h).IsCutStep (scale4Position (lastV (rW h))) (segPt (lastV (rW h)) (tstar P k (rW h))
        1) := by
  have hW := qStar_contact h
  simp only [rW] at *
  refine ⟨((rcM (routePath (qStar_admissible h)) : ℕ) : ℤ), ?_, ?_⟩
  · show (rcCut hW).cutPt _ = _
    rw [rcCut_cutPt_nat hW (by omega), rcF_T hW le_rfl, Nat.sub_self, segPt_zero]
  · show (rcCut hW).cutPt _ = _
    rw [show ((rcM (routePath (qStar_admissible h)) : ℕ) : ℤ) + 1 =
        ((rcM (routePath (qStar_admissible h)) + 1 : ℕ) : ℤ) by push_cast; ring,
      rcCut_cutPt_nat hW (by omega), rcF_T hW (by omega),
          show rcM (routePath (qStar_admissible h)) + 1 - rcM (routePath (qStar_admissible h)) =
          1 by omega]

end Rho

/-! ## Admissibility of an exchanged word -/

section Adm

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- An inserted bond `A B`: an edge of `G'` whose micro points are in the workspace `C` and whose
unit micro steps are `RightEdge`s of `c`. -/
def InsBond (h : IsShield S P i j k) (A B : Position 2) : Prop :=
  GraphEdge P i j k A B ∧ (∀ σ ≤ 4, h.cut.ClosedRight (segPt A B σ)) ∧
    ∀ σ < 4, ∀ E : UnitEdge, E.Traverses (segPt A B σ) (segPt A B (σ + 1)) → h.cut.RightEdge E

/-- A checked terminal: the terminal contact, and the terminal half segment in `C`, edge-aware. -/
def TermOK (h : IsShield S P i j k) (q : List (Position 2)) : Prop :=
  Terminal P k q ∧ (∀ x, TerminalPt P k q x → h.cut.ClosedRight x) ∧
    ∀ x y, UnitStep x y → TerminalPt P k q x → TerminalPt P k q y →
      ∀ E : UnitEdge, E.Traverses x y → h.cut.RightEdge E

theorem graphEdge_of_pair {q : List (Position 2)} (hq : q.IsChain (GraphEdge P i j k))
    {e : Position 2 × Position 2} (he : e ∈ q.zip q.tail) : GraphEdge P i j k e.1 e.2 := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  exact List.isChain_iff_getElem.mp hq m hm

theorem isChain_of_pairs {R : Position 2 → Position 2 → Prop} {q : List (Position 2)}
    (h : ∀ e ∈ q.zip q.tail, R e.1 e.2) : q.IsChain R := by
  rw [List.isChain_iff_getElem]
  intro m hm
  exact h _ (Geometry.mem_zip_tail_iff.mpr ⟨m, hm, rfl⟩)

theorem terminal_congr {q q' : List (Position 2)} (hl : lastPos q' = lastPos q) :
    (Terminal P k q' ↔ Terminal P k q) ∧ (∀ x, TerminalPt P k q' x ↔ TerminalPt P k q x) := by
  unfold Terminal TerminalPt; rw [hl]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

/-- **Admissibility of an exchanged word.**  A word starting `P_i, P_{i+1}`, without repetition,
whose later vertices are vertices of `q` or checked vertices of `G'`, whose bonds after the
entry are bonds of `q` or inserted bonds, and whose last position is that of `q` or a checked
terminal, is admissible. -/
theorem admissible_of_pairs (h : IsShield S P i j k) {q q' : List (Position 2)}
    (hq : Admissible h q) (hfirst : q'.take 2 = [pathPos P i, pathPos P (i + 1)])
    (hnd : q'.Nodup)
    (hvert : ∀ x ∈ q'.tail, x ∈ q.tail ∨ (GraphVertex P i j k x ∧
      h.cut.ClosedRight (scale4Position x)))
    (hpair : ∀ e ∈ q'.tail.zip q'.tail.tail, e ∈ q.tail.zip q.tail.tail ∨ InsBond h e.1 e.2)
    (hterm : lastPos q' = lastPos q ∨ TermOK h q') : Admissible h q' := by
  obtain ⟨rest, hr⟩ := eq_cons_cons_of_take hfirst
  have htail : ∀ e ∈ q.tail.zip q.tail.tail, e ∈ q.zip q.tail := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    refine Geometry.mem_zip_tail_iff.mpr ⟨m + 1, by simp at hm; omega, ?_⟩
    simp [List.getElem_tail]
  have hqt : ∀ x ∈ q.tail, x ∈ q := fun x hx => List.mem_of_mem_tail hx
  -- the curve of `q`
  have hqcurve := hq.curve
  have hqedge := hq.curve_edges
  refine ⟨hfirst, hnd, ?_, ?_, ?_, ?_, ?_⟩
  · -- edges
    apply isChain_of_pairs
    intro e he
    obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    rcases m with _ | m
    · subst hr; exact Or.inl rfl
    · have he' : (q'[m + 1], q'[m + 1 + 1]) ∈ q'.tail.zip q'.tail.tail :=
        Geometry.mem_zip_tail_iff.mpr ⟨m, by simp; omega, by simp [List.getElem_tail]⟩
      rcases hpair _ he' with hp | hp
      · exact graphEdge_of_pair hq.edges (htail _ hp)
      · exact hp.1
  · -- vertices
    intro x hx
    subst hr
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases hvert x hx with hx | hx
      · exact hq.vertices x (hqt x hx)
      · exact hx.1
  · -- terminal
    rcases hterm with hl | ht
    · exact (terminal_congr hl).1.mpr hq.terminal
    · exact ht.1
  · -- curve
    intro x hx
    rcases hx with hx | ⟨y, hy, rfl⟩ | ⟨e, he, t, ht, rfl⟩ | hx
    · exact hqcurve x (Or.inl hx)
    · rcases hvert y hy with hy | hy
      · exact hqcurve _ (Or.inr (Or.inl ⟨y, hy, rfl⟩))
      · exact hy.2
    · rcases hpair e he with hp | hp
      · exact hqcurve _ (Or.inr (Or.inr (Or.inl ⟨e, hp, t, ht, rfl⟩)))
      · exact hp.2.1 t ht
    · rcases hterm with hl | ht
      · exact hqcurve x (Or.inr (Or.inr (Or.inr (((terminal_congr hl).2 x).mp hx))))
      · exact ht.2.1 x hx
  · -- curve edges
    intro x y hxy E hE
    rcases hxy with hxy | ⟨e, he, t, ht, rfl, rfl⟩ | ⟨hst, hx, hy⟩
    · exact hqedge x y (Or.inl hxy) E hE
    · rcases hpair e he with hp | hp
      · exact hqedge _ _ (Or.inr (Or.inl ⟨e, hp, t, ht, rfl, rfl⟩)) E hE
      · exact hp.2.2 t ht E hE
    · rcases hterm with hl | ht
      · exact hqedge x y (Or.inr (Or.inr ⟨hst, ((terminal_congr hl).2 x).mp hx,
          ((terminal_congr hl).2 y).mp hy⟩)) E hE
      · exact ht.2.2 x y hst hx hy E hE

/-- **The selected route is not beaten.**  No admissible word other than `q*` is
`succH`-above `q*`. -/
theorem not_better_than_qStar (h : IsShield S P i j k) {q : List (Position 2)}
    (hq : Admissible h q) (hne : q ≠ qStar h) (hb : succH (qStar h) q) : False :=
  succH_irrefl _ (succH_trans hb ((qStar_spec h).2 q hq hne))

/-- A position priority win is a `succH` win at equal height. -/
theorem succH_of_turn {a b : List (Position 2)} (hh : height a = height b)
    {n : ℕ} (hn : 2 ≤ n) (htake : a.take n = b.take n) {u x p z : Position 2}
    (hu : a[n - 2]? = some u) (hx : a[n - 1]? = some x) (hp : a[n]? = some p)
    (hz : b[n]? = some z) (ht : TurnBeats .positive u x p z) : succH a b :=
  Or.inr ⟨hh, Or.inl ((positionPriority_iff .positive a b).mpr
    ⟨n, hn, htake, u, x, p, z, hu, hx, hp, hz, ht⟩)⟩

/-- A strict extension is a `succH` win at equal height. -/
theorem succH_of_prefix {a b : List (Position 2)} (hh : height a = height b) (hp : a <+: b)
    (hne : a ≠ b) : succH a b :=
  Or.inr ⟨hh, Or.inr ⟨hp, hne⟩⟩

end Adm

end Route
end MRW20
end Tile
