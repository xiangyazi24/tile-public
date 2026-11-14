/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.F11Pump
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F11: list-word visibility under pumping

This file adapts the compiled positional VIS theorems for
`LatticePath 2` to the frozen list vocabulary and `MW17.Pump.pumpW`.
-/

namespace MW17.VIS

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar MW17 MW17.Pump

variable {Label : Type*} [DecidableEq Label]

set_option hygiene false in
/-- `omega`, with the numeric fields of the structure hypothesis `h` in scope when there is one. -/
macro "pomega" : tactic =>
  `(tactic| first
    | omega
    | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))

/-- `ε`-order of abscissae. -/
def Side.lt : Side → ℤ → ℤ → Prop
  | .plus, a, b => a < b
  | .minus, a, b => b < a

/-- Common hypotheses: a path, two selected glues in `V^s_P`, the second beyond the first,
and a simple prefix of the pumping of `n` tiles containing `q[0..j+1]`. -/
structure PumpPrefix (S : System 2 Label) (P : List (PTile Label))
    (s : Side) (i j n : ℕ) : Prop where
  path : IsPath S P
  hij : i < j
  hj : j + 1 < P.length
  vi : VSide P s i
  vj : VSide P s j
  ord : Side.lt s (ps P i 0) (ps P j 0)
  hn : j + 2 ≤ n
  simple : ∀ u v, u < n → v < n →
    (pumpW P i j u).1 = (pumpW P i j v).1 → u = v

/-- The positional sign corresponding to a list-side. -/
private def axisSign : Side → AxisSign
  | .plus => .positive
  | .minus => .negative

/-- Forget tile labels, retaining the path cells. -/
private def listLatticePath (S : System 2 Label) (P : List (PTile Label))
    (hpath : IsPath S P) (hpos : 0 < P.length) : LatticePath 2 where
  vertices := List.ofFn (fun k : Fin P.length => ps P k)
  ne_nil := by
    apply List.ne_nil_of_length_pos
    simpa using hpos
  chain := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_ofFn] at hk
    have hs := hpath.1 k hk
    change PositiveRouteStep S.glue.interactionLaw (tl P k) (tl P (k + 1)) at hs
    rcases hs with ⟨e, he, _⟩
    have hback : Adjacent (ps P (k + 1)) (ps P k) := by
      refine ⟨e, ?_⟩
      simpa [ps] using he.symm
    simpa only [List.getElem_ofFn] using hback.symm
  nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    apply Fin.ext
    exact hpath.2 a.val b.val a.isLt b.isLt hab

/-- The geometric path underlying a pump-prefix package. -/
private def geom {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) : LatticePath 2 :=
  listLatticePath S P h.path (by pomega)

@[simp] private theorem geom_length {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    (geom h).vertices.length = P.length := by
  simp [geom, listLatticePath]

private theorem geom_vertexAt {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n u : ℕ} (h : PumpPrefix S P s i j n) (hu : u < P.length) :
    (geom h).vertexAt u = ps P u := by
  rw [(geom h).vertexAt_eq (by simpa using hu)]
  simp [geom, listLatticePath, List.getElem_ofFn]

/-- The list pumping agrees with the original path through `j`. -/
private theorem q_prefix {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    ∀ v ≤ j, (pumpW P i j v).1 = (geom h).vertexAt v := by
  intro v hv
  rw [pumpW_of_le P h.hij hv]
  simpa [ps] using (geom_vertexAt h (u := v) (by pomega)).symm

/-- The list pumping satisfies the positional recurrence, including the boundary `v = i`. -/
private theorem q_period {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    ∀ v, i ≤ v →
      (pumpW P i j (v + (j - i))).1 =
        Position.translate ((geom h).vertexAt j - (geom h).vertexAt i)
          (pumpW P i j v).1 := by
  intro v hv
  by_cases hvi : v = i
  · subst v
    rw [pumpW_period_i P h.hij]
    rw [geom_vertexAt h (u := j) (by pomega), geom_vertexAt h (u := i) (by pomega)]
    funext k
    simp [delta, Position.translate, add_comm]
  · have hiv : i < v := by pomega
    rw [pumpW_period P h.hij hiv]
    rw [geom_vertexAt h (u := j) (by pomega), geom_vertexAt h (u := i) (by pomega)]
    funext k
    simp [trT, delta, Position.translate, add_comm]

/-- Simplicity on `0,...,n-1`, in the inclusive convention of the positional theorem. -/
private theorem q_simple {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    ∀ u ≤ n - 1, ∀ v ≤ n - 1,
      (pumpW P i j u).1 = (pumpW P i j v).1 → u = v := by
  intro u hu v hv huv
  exact h.simple u v (by pomega) (by pomega) huv

/-- Consecutive cells of the list pumping are adjacent. -/
private theorem q_adj {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n u : ℕ} (h : PumpPrefix S P s i j n) :
    Adjacent (pumpW P i j u).1 (pumpW P i j (u + 1)).1 := by
  exact Tile.MW17.pump_adj (geom h) h.hij (q_prefix h) (q_period h)
    (by simpa using Nat.lt_of_succ_lt h.hj) u

private theorem side_sub_pos {s : Side} {a b : ℤ} (hs : Side.lt s a b) :
    0 < (axisSign s).coefficient * (b - a) := by
  cases s
  · have hs' : a < b := hs
    simp only [axisSign, AxisSign.coefficient]
    omega
  · have hs' : b < a := hs
    simp only [axisSign, AxisSign.coefficient]
    omega

private theorem side_mul_lt {s : Side} {a b : ℤ} (hs : Side.lt s a b) :
    (axisSign s).coefficient * a < (axisSign s).coefficient * b := by
  cases s
  · have hs' : a < b := hs
    simp only [axisSign, AxisSign.coefficient]
    omega
  · have hs' : b < a := hs
    simp only [axisSign, AxisSign.coefficient]
    omega

/-- `OutputDir` is the signed horizontal-bond predicate used by the positional VIS theorem. -/
private theorem signedAt {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n t : ℕ} (h : PumpPrefix S P s i j n)
    (hdir : OutputDir P t s.dir) : Tile.MW17.SignedAt (geom h) (axisSign s) t := by
  have hlen : t + 1 < P.length := hdir.1
  unfold Tile.MW17.SignedAt
  rw [geom_vertexAt h (u := t) (by pomega), geom_vertexAt h (u := t + 1) (by pomega)]
  cases s with
  | plus =>
      constructor
      · have hx := congrFun hdir.2 0
        simp [axisSign, MW17.Side.dir, MW17.east, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hx ⊢
        pomega
      · have hy := congrFun hdir.2 1
        simp [axisSign, MW17.Side.dir, MW17.east, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hy ⊢
        pomega
  | minus =>
      constructor
      · have hx := congrFun hdir.2 0
        simp [axisSign, MW17.Side.dir, MW17.west, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hx ⊢
        pomega
      · have hy := congrFun hdir.2 1
        simp [axisSign, MW17.Side.dir, MW17.west, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hy ⊢
        pomega

/-- Coordinate sums of a horizontal unit segment. -/
private theorem horizontalAt_midpoint_sums {a b : Position 2} {c r : ℤ}
    (hh : HorizontalAt (a, b) c r) :
    a 0 + b 0 = 2 * c + 1 ∧ a 1 + b 1 = 2 * r := by
  rcases hh with ⟨ha, hb, hx | hx⟩ <;> dsimp only at ha hb hx <;> omega

/-- An adjacent segment with the same midpoint abscissa as a horizontal bond is horizontal
in the same tile column. -/
private theorem horizontalAt_of_adjacent_same_midX
    {p q a b : Position 2} {c : ℤ}
    (hpq : HorizontalAt (p, q) c (p 1)) (hab : Adjacent a b)
    (hx : a 0 + b 0 = p 0 + q 0) :
    ∃ r, HorizontalAt (a, b) c r := by
  have hs := unitStep_ofPosition_iff.mpr hab
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at hs
  have ht := horizontalAt_midpoint_sums hpq
  rcases hs with h | h | h | h
  · refine ⟨a 1, rfl, h.2, Or.inl ?_⟩
    constructor <;> dsimp only <;> omega
  · refine ⟨a 1, rfl, h.2, Or.inr ?_⟩
    constructor <;> dsimp only <;> omega
  · exfalso
    pomega
  · exfalso
    pomega

/-- Frozen closed-ray visibility implies geometric open-south-ray visibility. -/
private theorem visibleAt_of_visible {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n t : ℕ} (h : PumpPrefix S P s i j n)
    (hsign : Tile.MW17.SignedAt (geom h) (axisSign s) t)
    (hv : Visible P t) : Tile.MW17.VisibleAt (geom h) t := by
  have htarget := Tile.MW17.SignedAt.horizontalAt hsign
  change VisibleFrom (pathObstacles (geom h)) south
    ((geom h).vertexAt t) ((geom h).vertexAt (t + 1))
  intro seg hseg x hx hhit
  obtain ⟨u, hu, rfl⟩ := (geom h).mem_bonds_iff.mp hseg
  have hadj := (geom h).adjacent_vertexAt hu
  have hhit' : SegmentHits ((geom h).vertexAt u, (geom h).vertexAt (u + 1)) x := by
    rw [(geom h).vertexAt_eq (by omega), (geom h).vertexAt_eq hu]
    exact hhit
  obtain ⟨r, hr, hhor⟩ :=
    (southRay_hits_iff htarget hadj).mp ⟨x, hx, hhit'⟩
  have huP : u + 1 < P.length := by simpa using hu
  have hlen : t + 1 < P.length := hv.1
  have hut : u ≠ t := by
    intro hut
    subst u
    have hrow : (geom h).vertexAt t 1 = r := hhor.1
    pomega
  apply hv.2.2 u huP hut
  have hm_u := horizontalAt_midpoint_sums hhor
  have hm_t := horizontalAt_midpoint_sums htarget
  have eu := geom_vertexAt h (u := u) (by pomega)
  have eu1 := geom_vertexAt h (u := u + 1) (by pomega)
  have et := geom_vertexAt h (u := t) (by pomega)
  have et1 := geom_vertexAt h (u := t + 1) hv.1
  constructor
  · unfold mid2
    rw [← eu, ← eu1, ← et, ← et1]
    simp only [Pi.add_apply]
    pomega
  · unfold mid2
    rw [← eu, ← eu1, ← et, ← et1]
    simp only [Pi.add_apply]
    pomega

/-- Convert an open-ray visibility conclusion for the pump obstacles back to frozen `Visible`.
The equal-row case uses prefix simplicity to exclude a repeated or reversed copy of the edge. -/
private theorem visible_of_open {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n t : ℕ} (h : PumpPrefix S P s i j n)
    (htn : t + 1 < n)
    (hsign : Tile.MW17.SignedAt (geom h) (axisSign s) t)
    (hqt : (pumpW P i j t).1 = (geom h).vertexAt t)
    (hqt1 : (pumpW P i j (t + 1)).1 = (geom h).vertexAt (t + 1))
    (hopen : VisibleFrom
      (pumpObstacles (fun u => (pumpW P i j u).1) (n - 1)) south
      ((geom h).vertexAt t) ((geom h).vertexAt (t + 1))) :
    Visible (pumpL P i j n) t := by
  have htarget := Tile.MW17.SignedAt.horizontalAt hsign
  refine ⟨?_, ?_, ?_⟩
  · simpa [HasGlue, pumpL_length] using htn
  · rw [ps_pumpL P (i := i) (j := j) (n := n) (t := t) (by pomega),
      ps_pumpL P (i := i) (j := j) (n := n) (t := t + 1) htn,
      hqt, hqt1]
    exact hsign.2
  · intro u hu hut
    rintro ⟨hmx, hmy⟩
    have huN : u + 1 < n := by
      simpa [HasGlue, pumpL_length] using hu
    unfold mid2 at hmx hmy
    rw [ps_pumpL P (i := i) (j := j) (n := n) (t := u) (by pomega),
      ps_pumpL P (i := i) (j := j) (n := n) (t := u + 1) huN,
      ps_pumpL P (i := i) (j := j) (n := n) (t := t) (by pomega),
      ps_pumpL P (i := i) (j := j) (n := n) (t := t + 1) htn,
      hqt, hqt1] at hmx hmy
    simp only [Pi.add_apply] at hmx hmy
    have hadj := q_adj (h := h) (u := u)
    obtain ⟨r, hhor⟩ :=
      horizontalAt_of_adjacent_same_midX htarget hadj hmx
    have hm_u := horizontalAt_midpoint_sums hhor
    have hm_t := horizontalAt_midpoint_sums htarget
    have hrle : r ≤ (geom h).vertexAt t 1 := by pomega
    rcases lt_or_eq_of_le hrle with hr | hr
    · obtain ⟨x, hx, hseg⟩ :=
        (southRay_hits_iff htarget hadj).mpr ⟨r, hr, hhor⟩
      exact hopen ((pumpW P i j u).1, (pumpW P i j (u + 1)).1)
        ⟨u, by pomega, rfl⟩ x hx hseg
    · subst r
      rcases horizontalAt_same_edge hhor htarget with heq | heq
      · simp only [Prod.mk.injEq] at heq
        have hut' : u = t := h.simple u t (by pomega) (by pomega)
          (heq.1.trans hqt.symm)
        exact hut hut'
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        have h1 : u = t + 1 := h.simple u (t + 1) (by pomega) htn
          (heq.1.trans hqt1.symm)
        have h2 : u + 1 = t := h.simple (u + 1) t huN (by pomega)
          (heq.2.trans hqt.symm)
        pomega

/-- Positional part (a), before converting back to frozen `Visible`. -/
private theorem visible_inner_open {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n)
    {t : ℕ} (ht : t < j) (hvt : VSide P s t)
    (hcol : Side.lt s (ps P t 0) (ps P j 0)) :
    VisibleFrom (pumpObstacles (fun u => (pumpW P i j u).1) (n - 1)) south
      ((geom h).vertexAt t) ((geom h).vertexAt (t + 1)) := by
  have hsi := signedAt h h.vi.2
  have hsj := signedAt h h.vj.2
  have hst := signedAt h hvt.2
  have hvi := visibleAt_of_visible h hsi h.vi.1
  have hvj := visibleAt_of_visible h hsj h.vj.1
  have hvt' := visibleAt_of_visible h hst hvt.1
  have hdx : 0 < (axisSign s).coefficient *
      ((geom h).vertexAt j 0 - (geom h).vertexAt i 0) := by
    rw [geom_vertexAt h (u := j) (by pomega), geom_vertexAt h (u := i) (by pomega)]
    exact side_sub_pos h.ord
  have hxt : (axisSign s).coefficient * (geom h).vertexAt t 0 <
      (axisSign s).coefficient * (geom h).vertexAt j 0 := by
    rw [geom_vertexAt h (u := t) (by pomega), geom_vertexAt h (u := j) (by pomega)]
    exact side_mul_lt hcol
  exact Tile.MW17.pump_keeps_visible_signed (geom h) (axisSign s) h.hij
    (by simpa using h.hj) hsi hsj hvi hvj hdx
    (fun u => (pumpW P i j u).1) (q_prefix h) (q_period h)
    (K := n - 1) (by pomega) (q_simple h) ht hst hvt' hxt

/-- (VIS), part (a): an earlier glue pointing the same way, visible in `P` and strictly
inward of glue `j`. -/
theorem visible_inner {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) {t : ℕ} (ht : t < j)
    (hvt : VSide P s t) (hcol : Side.lt s (ps P t 0) (ps P j 0)) :
    Visible (pumpL P i j n) t := by
  have hopen := visible_inner_open h ht hvt hcol
  exact visible_of_open h (by pomega) (signedAt h hvt.2)
    (q_prefix h t (by pomega)) (q_prefix h (t + 1) (by pomega)) hopen

/-- (VIS) for glue `i`. -/
theorem visible_i {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) : Visible (pumpL P i j n) i := by
  exact visible_inner h h.hij h.vi h.ord

/-- (VIS), part (b): glue `j`. -/
theorem visible_j {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) : Visible (pumpL P i j n) j := by
  have hsi := signedAt h h.vi.2
  have hsj := signedAt h h.vj.2
  have hvj := visibleAt_of_visible h hsj h.vj.1
  have hopeni := visible_inner_open h h.hij h.vi h.ord
  have hjoin := Tile.MW17.pump_join_visible_pos (geom h) (axisSign s) h.hij
    (by simpa using h.hj) hsi hsj hvj
    (fun u => (pumpW P i j u).1) (q_prefix h) (q_period h)
    (K := n - 1) (by pomega) hopeni
  rcases hjoin with ⟨hqj, hqj1, _, hopenj⟩
  exact visible_of_open h (by pomega) hsj hqj hqj1 hopenj

/-- A lowest crossing plus its stated output direction is whole-path visible. -/
private theorem visible_of_lowest_int {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n v : ℕ} {x2 : ℤ} (h : PumpPrefix S P s i j n)
    (hodd : Odd x2) (hv : VisibleGlueOn P x2 v)
    (hdir : OutputDir P v s.dir) : Visible P v := by
  have _hx2odd : Odd (mid2 P v 0) := by
    rw [hv.2.1]
    exact hodd
  have hsign := signedAt h hdir
  have htarget := Tile.MW17.SignedAt.horizontalAt hsign
  have hlenv : v + 1 < P.length := hv.1
  refine ⟨hv.1, ?_, ?_⟩
  · have hy := hsign.2
    rw [geom_vertexAt h (u := v) (by pomega),
      geom_vertexAt h (u := v + 1) hv.1] at hy
    exact hy
  · intro u hu huv
    rintro ⟨hmx, hmyle⟩
    have hnotlt := hv.2.2 u hu huv (hmx.trans hv.2.1)
    have hlenu : u + 1 < P.length := hu
    have hmyeq : mid2 P u 1 = mid2 P v 1 := by pomega
    have eu := geom_vertexAt h (u := u) (by pomega)
    have eu1 := geom_vertexAt h (u := u + 1) hu
    have ev := geom_vertexAt h (u := v) (by pomega)
    have ev1 := geom_vertexAt h (u := v + 1) hv.1
    have hmxG := hmx
    have hmyG := hmyeq
    unfold mid2 at hmxG hmyG
    rw [← eu, ← eu1, ← ev, ← ev1] at hmxG hmyG
    simp only [Pi.add_apply] at hmxG hmyG
    have huG : u + 1 < (geom h).vertices.length := by simpa [HasGlue] using hu
    have hadj := (geom h).adjacent_vertexAt huG
    obtain ⟨r, hhor⟩ :=
      horizontalAt_of_adjacent_same_midX htarget hadj hmxG
    have hm_u := horizontalAt_midpoint_sums hhor
    have hm_v := horizontalAt_midpoint_sums htarget
    have hre : r = (geom h).vertexAt v 1 := by pomega
    subst r
    rcases horizontalAt_same_edge hhor htarget with heq | heq
    · simp only [Prod.mk.injEq] at heq
      have hu0 : u < (geom h).vertices.length := by pomega
      have hv0 : v < (geom h).vertices.length := by simpa using Nat.lt_of_succ_lt hv.1
      exact huv ((geom h).vertexAt_inj hu0 hv0 heq.1)
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      have hu0 : u < (geom h).vertices.length := by pomega
      have hu1 : u + 1 < (geom h).vertices.length := by simpa [HasGlue] using hu
      have hv0 : v < (geom h).vertices.length := by simpa using Nat.lt_of_succ_lt hv.1
      have hv1 : v + 1 < (geom h).vertices.length := by simpa [HasGlue] using hv.1
      have h1 := (geom h).vertexAt_inj hu0 hv1 heq.1
      have h2 := (geom h).vertexAt_inj hu1 hv0 heq.2
      pomega

/-- The lowest glue on an odd line inward of glue `j` stays lowest. -/
theorem lowest_preserved {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) {x2 : ℤ} {v : ℕ}
    (hodd : Odd x2) (hv : VisibleGlueOn P x2 v)
    (hdir : OutputDir P v s.dir) (hvj : v < j)
    (hcol : Side.lt s (ps P v 0) (ps P j 0)) :
    VisibleGlueOn (pumpL P i j n) x2 v := by
  have hvside : VSide P s v :=
    ⟨visible_of_lowest_int h hodd hv hdir, hdir⟩
  have hvis := visible_inner h hvj hvside hcol
  have hmidv : mid2 (pumpL P i j n) v 0 = x2 := by
    have hvx := hv.2.1
    unfold mid2 at hvx ⊢
    rw [ps_pumpL P (i := i) (j := j) (n := n) (t := v) (by pomega),
      ps_pumpL P (i := i) (j := j) (n := n) (t := v + 1) (by pomega),
      pumpW_of_le P h.hij (by pomega), pumpW_of_le P h.hij (by pomega)]
    simp only [Pi.add_apply]
    simpa [ps] using hvx
  refine ⟨hvis.1, hmidv, ?_⟩
  intro u hu huv hux
  intro hlow
  apply hvis.2.2 u hu huv
  exact ⟨hux.trans hmidv.symm, le_of_lt hlow⟩

end MW17.VIS
