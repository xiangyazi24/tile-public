/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.SideTransport

/-!
# MRW20 Lemma 4.5: two equal-class spans give a shield (row 44)

MRW20 PLAN v10 §2 row **44** (Lemma 4.5, mrw. 2580–2600; S12 REPRODUCED-BY-2: `s' ≤ n'`,
the shield may have `j = k`), module map §5.2 (`MRW20/Spans`).

* `spans_shield_up`: for two **up** spans `(s, n)`, `(s', n')` pointing east, of one type,
  with `x_{P_s} < x_{P_{s'}}` and `height(s, n) ≤ height(s', n')`, the triple `(s, s', n')` is
  a shield (repaired Definition 7, `IsShield`).  The order `s < s'` is Lemma 2.3
  (`lemma23_east`, needs the last glue north-visible); `s' ≤ n'` is the up orientation (S12:
  `s' = n'` allowed, so `j = k`); condition 3 holds because the translated ray
  `l^{n'} + P_{s'}P_s` is a sub-ray of the north visibility ray of `glue n` (mrw. 2593–2597:
  it starts on the column of `glue n` at least as high as `glue n`).
* `lemma_4_5_up`: the up case of Lemma 4.5 through the Lemma 3.1 interface.
* `lemma_4_5` (row 44): both orientations; the down case is the up case of the vertical
  mirror `vflip : (x, y) ↦ (x, −y)` of the whole system (mrw. 2586: "without loss of
  generality"), which swaps north and south visibility, keeps east, maps the down span
  `(s, n)` to the up span `(n, s)` with the same type and height, and keeps the unique
  easternmost last tile.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- **Row 44, the shield of Lemma 4.5** (mrw. 2586–2597), up orientation. -/
theorem spans_shield_up (hlast : GlueVisible S P (P.nodes.length - 2) north)
    {s n s' n' : ℕ} (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hup' : s' ≤ n') (htype : glueType P s = glueType P s')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    IsShield S P s s' n' := by
  have hss' := (lemma23_east S P hlast hS.1 hS'.1 he.1 hx).1
  have es := (gluePoints_east_iff P s).1 he.1
  have es' := (gluePoints_east_iff P s').1 he'.1
  have en := hS.horizontal_n
  have en' := hS'.horizontal_n
  have hcol := hS.2.2
  have hcol' := hS'.2.2
  simp only [glueMid, scale4Midpoint] at hcol hcol'
  unfold spanHeight at hh
  refine
    { lt_ij := hss'
      le_jk := hup'
      lt_len := hS'.2.1.1
      east_i := he.1
      east_j := he'.1
      same_glue := by rw [← glueType_of_east he.1, ← glueType_of_east he'.1, htype]
      vis_i := hS.1
      vis_j := hS'.1
      vis_k := hS'.2.1
      clear := ?_ }
  intro a _ hak x hx' hhit
  obtain ⟨k, hk, hx1, hx2⟩ := hx'
  rw [stepVector_north] at hx1 hx2
  simp only [shieldBase, glueMid, scale4Midpoint, Prod.fst_add, Prod.snd_add, mul_zero,
    add_zero, mul_one] at hx1 hx2
  refine hS.2.1.2 _ (pathObstacles_subset S P (bond_mem P (a := a) (by
    have := hS'.2.1.1; omega))) x ?_ hhit
  refine ⟨k + 4 * ((pathPos P n' 1 - pathPos P s' 1) - (pathPos P n 1 - pathPos P s 1)),
    by omega, ?_, ?_⟩ <;> rw [stepVector_north] <;> simp only [scale4Midpoint] <;> omega

/-- **Row 44 — Lemma 4.5, up orientation** (mrw. 2580–2600).  Two up spans pointing east, of
one type, with `x_{P_s} < x_{P_{s'}}` and nondecreasing height make `P` pumpable or fragile. -/
theorem lemma_4_5_up (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {s n s' n' : ℕ}
    (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hup : s ≤ n) (hcls : spanClass P s n = spanClass P s' n')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    PumpableOrFragile S P := by
  have h2 : 2 ≤ P.nodes.length := by have := hS.1.1; omega
  have hcls' := hcls
  simp only [spanClass, Prod.mk.injEq] at hcls'
  have hup' : s' ≤ n' := by
    have h1 := hcls'.1
    rw [show spanUp s n = true from (spanUp_eq_true_iff s n).2 hup] at h1
    exact (spanUp_eq_true_iff s' n').1 h1.symm
  have htype : glueType P s = glueType P s' := by
    have := hcls'.2
    rwa [spanType_of_up hup, spanType_of_up hup'] at this
  exact pumpableOrFragile_of_shield shieldLemma htemp hP
    (spans_shield_up (hlast.last_visible_north h2) hS hS' he he' hup' htype hx hh)

/-! ## The vertical mirror and the down case -/

/-- The vertical mirror `(x, y) ↦ (x, −y)` of the plane (`d4 (2, true)`). -/
def vflip : LatticeSymmetry 2 := LatticeSymmetry.d4 (2, true)

@[simp] theorem vflip_pos_zero (p : Position 2) : vflip.pos p 0 = p 0 := by
  simp [vflip, LatticeSymmetry.d4, AxisSign.coefficient]

@[simp] theorem vflip_pos_one (p : Position 2) : vflip.pos p 1 = -p 1 := by
  simp [vflip, LatticeSymmetry.d4, AxisSign.coefficient]

theorem vflip_dir_north : vflip.dir north = south := rfl
theorem vflip_dir_south : vflip.dir south = north := rfl
theorem vflip_dir_east : vflip.dir east = east := rfl

section Flip

open LatticeTransport

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

theorem flip_glueVisible_south {a : ℕ} (h : GlueVisible S P a south) :
    GlueVisible (vflip.system S) (vflip.path P) a north := by
  have := glueVisible_map vflip h
  rwa [vflip_dir_south] at this

theorem flip_glueVisible_north {a : ℕ} (h : GlueVisible S P a north) :
    GlueVisible (vflip.system S) (vflip.path P) a south := by
  have := glueVisible_map vflip h
  rwa [vflip_dir_north] at this

theorem flip_gluePoints_east {a : ℕ} (h : GluePoints P a east) :
    GluePoints (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a east := by
  have := gluePoints_map vflip h
  rwa [vflip_dir_east] at this

theorem flip_pathPos (a : ℕ) (i : Fin 2) :
    pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a i = if i =
        0 then pathPos P a 0 else -pathPos P a 1 := by
  rw [pathPos_sys]
  fin_cases i
  · show vflip.pos (pathPos P a) 0 = pathPos P a 0
    exact vflip_pos_zero _
  · show vflip.pos (pathPos P a) 1 = -pathPos P a 1
    exact vflip_pos_one _

/-- The vertical mirror maps a down span `(s, n)` to the up span `(n, s)`. -/
theorem flip_isSpan {s n : ℕ} (h : IsSpan S P s n) :
    IsSpan (vflip.system S) (vflip.path P) n s := by
  refine ⟨flip_glueVisible_north h.2.1, flip_glueVisible_south h.1, ?_⟩
  have := h.2.2
  simp only [glueMid, scale4Midpoint] at this ⊢
  rw [flip_pathPos, flip_pathPos, flip_pathPos, flip_pathPos]
  simp only [Fin.isValue, ↓reduceIte]
  omega

theorem flip_lastUniqueEast (h : LastUniqueEast S P) :
    LastUniqueEast (vflip.system S) (vflip.path P) := by
  have hlast : (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).last.1 0 =
      P.last.1 0 := by
    rw [show (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).last =
        vflip.node P.last from LatticeSymmetry.path_last vflip P]
    exact vflip_pos_zero _
  refine ⟨fun q hq => ?_, fun a ha => ?_⟩
  · rw [show (vflip.system S).seed.support = vflip.pos '' S.seed.support from
      vflip.support_assembly S.seed] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    rw [hlast, vflip_pos_zero]
    exact h.1 q0 hq0
  · rw [length_sys] at ha
    rw [hlast, pathPos_sys, vflip_pos_zero]
    exact h.2 a ha

/-- **Row 44 — Lemma 4.5** (mrw. 2580–2600; S12).  Two spans `S = (s, n)`, `S' = (s', n')`
of `P`, both pointing east, of the same orientation and type (`spanClass`), with
`x_{P_s} < x_{P_{s'}}` and `height(S) ≤ height(S')`, make `P` pumpable or fragile. -/
theorem lemma_4_5 (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {s n s' n' : ℕ}
    (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hcls : spanClass P s n = spanClass P s' n')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    PumpableOrFragile S P := by
  by_cases hup : s ≤ n
  · exact lemma_4_5_up shieldLemma htemp hP hlast hS hS' he he' hup hcls hx hh
  have hdown : n < s := not_le.1 hup
  have hcls' := hcls
  simp only [spanClass, Prod.mk.injEq] at hcls'
  have hdown' : n' < s' := by
    have h1 := hcls'.1
    rw [show spanUp s n = false by simp [spanUp, hup]] at h1
    exact not_le.1 fun hle => by simp [spanUp, hle] at h1
  have htype : glueType P n = glueType P n' := by
    have := hcls'.2
    rwa [spanType_of_down hdown, spanType_of_down hdown'] at this
  -- column facts: on an east span both glues sit at the same `x`
  have hcolx : ∀ {a b : ℕ}, IsSpan S P a b → SpanPointsEast P a b →
      pathPos P b 0 = pathPos P a 0 := by
    intro a b hab heab
    have h1 := (gluePoints_east_iff P a).1 heab.1
    have h2 := (gluePoints_east_iff P b).1 heab.2
    have := hab.2.2
    simp only [glueMid, scale4Midpoint] at this
    omega
  apply pumpableOrFragile_of_map vflip
  refine lemma_4_5_up shieldLemma htemp (producible_map vflip hP) (flip_lastUniqueEast hlast)
    (flip_isSpan hS) (flip_isSpan hS') ⟨flip_gluePoints_east he.2, flip_gluePoints_east he.1⟩
    ⟨flip_gluePoints_east he'.2, flip_gluePoints_east he'.1⟩ hdown.le ?_ ?_ ?_
  · simp only [spanClass, spanUp, spanType, Prod.mk.injEq]
    refine ⟨by simp [hdown.le, hdown'.le], ?_⟩
    rw [Nat.min_eq_left hdown.le, Nat.min_eq_left hdown'.le,
      glueType_sys vflip he.2, glueType_sys vflip he'.2]
    exact htype
  · rw [flip_pathPos, flip_pathPos]
    simp only [Fin.isValue, ↓reduceIte]
    rw [hcolx hS he, hcolx hS' he']
    exact hx
  · unfold spanHeight at hh ⊢
    rw [flip_pathPos, flip_pathPos, flip_pathPos, flip_pathPos]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    omega

end Flip

end MRW20
end Tile
