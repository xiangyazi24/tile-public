/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.SpanShield

/-!
# MRW20 Lemma 4.2: many south-visible west glues give a shield (row 39)

MRW20 PLAN v10 §2 row **39** (Lemma 4.2, mrw. 2488–2510), ledger **S06** (REPRODUCED-BY-2:
the pigeonhole needs `|T| + 1` glues, not "more than `|T| + 1`").

* `south_column_ne`: two south-visible glues on one glue column are the same glue
  (foundation `south_visible_column_ne` at the `GlueVisible` level).
* `west_order`: for south-visible west glues `i < j`, `x_{P_j} < x_{P_i}` (Lemma 2.3, west
  version, and `south_column_ne`).
* `hflip`: the horizontal mirror `(x, y) ↦ (−x, y)`; it maps west glues to east glues and
  keeps north/south visibility.
* `west_shield`: for south-visible west glues `i < j` on tiles of one type, `(i, j, k)` with
  `k = |P| − 2` is a shield of the mirrored path in the mirrored system (mrw. 2499–2510):
  the translated ray lies strictly east of every tile of `P` (mirrored: strictly west).
* `lemma_4_2` (row 39): if at least `|T| + 1` glues of `P` are south-visible and point west,
  `P` is pumpable or fragile.  Glue types are compared through tile types: two glues on
  tiles of one type have the same west glue.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- Two south-visible glues on one glue column are the same glue. -/
theorem south_column_ne {i j : ℕ} (hi : GlueVisible S P i south) (hj : GlueVisible S P j south)
    (hcol : (glueMid P i).1 = (glueMid P j).1) : i = j := by
  have col := south_visible_column_ne (positionPath P) (a := i) (b := j)
    (by rw [positionPath_length]; exact hi.1) (by rw [positionPath_length]; exact hj.1)
    hi.lattice hj.lattice
  rw [positionPath_vertexAt P (by have := hi.1; omega), positionPath_vertexAt P hi.1,
    positionPath_vertexAt P (by have := hj.1; omega), positionPath_vertexAt P hj.1] at col
  exact col hcol

/-- **Row 39 (mrw. 2493–2497).**  For south-visible west glues `i < j`,
`x_{P_j} < x_{P_i}`. -/
theorem west_order (hlast : GlueVisible S P (P.nodes.length - 2) north) {i j : ℕ} (hij : i < j)
    (hi : GlueVisible S P i south) (hj : GlueVisible S P j south)
    (wi : GluePoints P i west) (wj : GluePoints P j west) :
    pathPos P j 0 < pathPos P i 0 := by
  rcases lt_trichotomy (pathPos P j 0) (pathPos P i 0) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have h1 := (gluePoints_west_iff P i).1 wi
    have h2 := (gluePoints_west_iff P j).1 wj
    have := south_column_ne hi hj (by simp only [glueMid, scale4Midpoint]; omega)
    omega
  · exfalso
    have := (lemma23_west S P hlast hj hi wj hgt).1
    omega

/-! ## The horizontal mirror -/

/-- The horizontal mirror `(x, y) ↦ (−x, y)` of the plane (`d4 (0, true)`). -/
def hflip : LatticeSymmetry 2 := LatticeSymmetry.d4 (0, true)

@[simp] theorem hflip_pos_zero (p : Position 2) : hflip.pos p 0 = -p 0 := by
  simp [hflip, LatticeSymmetry.d4, AxisSign.coefficient]

@[simp] theorem hflip_pos_one (p : Position 2) : hflip.pos p 1 = p 1 := by
  simp [hflip, LatticeSymmetry.d4, AxisSign.coefficient]

theorem hflip_dir_west : hflip.dir west = east := rfl
theorem hflip_dir_south : hflip.dir south = south := rfl
theorem hflip_dir_north : hflip.dir north = north := rfl

theorem hflip_pathPos (a : ℕ) (i : Fin 2) :
    pathPos (hflip.path P : TypedPath 2 (hflip.system S).glue.interactionLaw) a i =
      if i = 0 then -pathPos P a 0 else pathPos P a 1 := by
  rw [pathPos_sys]
  fin_cases i
  · show hflip.pos (pathPos P a) 0 = -pathPos P a 0
    exact hflip_pos_zero _
  · show hflip.pos (pathPos P a) 1 = pathPos P a 1
    exact hflip_pos_one _

/-- **Row 39, the shield of the mirrored path** (mrw. 2499–2510). -/
theorem west_shield (hlast : LastUniqueEast S P) {i j : ℕ} (hij : i < j)
    (hi : GlueVisible S P i south) (hj : GlueVisible S P j south)
    (wi : GluePoints P i west) (wj : GluePoints P j west)
    (htile : (pathNode P i).2 = (pathNode P j).2) :
    IsShield (hflip.system S) (hflip.path P) i j (P.nodes.length - 2) := by
  have h2 : 2 ≤ P.nodes.length := by have := hj.1; omega
  have hk := hlast.last_visible_north h2
  have hxj := west_order hk hij hi hj wi wj
  have hke := (gluePoints_east_iff P (P.nodes.length - 2)).1 (hlast.last_east h2)
  have hle : ∀ a, a < P.nodes.length → pathPos P a 0 ≤ pathPos P (P.nodes.length - 1) 0 := by
    intro a ha
    by_cases ha' : a + 1 < P.nodes.length
    · have := hlast.2 a ha'
      rw [last_fst_eq] at this
      omega
    · rw [show a = P.nodes.length - 1 by omega]
  have hsucc : P.nodes.length - 2 + 1 = P.nodes.length - 1 := by omega
  refine
    { lt_ij := hij
      le_jk := by have := hj.1; omega
      lt_len := by rw [length_sys]; omega
      east_i := by have := gluePoints_map hflip wi; rwa [hflip_dir_west] at this
      east_j := by have := gluePoints_map hflip wj; rwa [hflip_dir_west] at this
      same_glue := ?_
      vis_i := by have := glueVisible_map hflip hi; rwa [hflip_dir_south] at this
      vis_j := by have := glueVisible_map hflip hj; rwa [hflip_dir_south] at this
      vis_k := by
        have := glueVisible_map hflip hk
        rw [hflip_dir_north] at this
        convert this using 2
      clear := ?_ }
  · have e1 : (pathNode (hflip.path P : TypedPath 2 (hflip.system S).glue.interactionLaw) i).2
        east = (pathNode P i).2 west := by
      rw [pathNode_sys, ← hflip_dir_west]
      exact LatticeSymmetry.tile_apply_dir hflip _ west
    have e2 : (pathNode (hflip.path P : TypedPath 2 (hflip.system S).glue.interactionLaw) j).2
        east = (pathNode P j).2 west := by
      rw [pathNode_sys, ← hflip_dir_west]
      exact LatticeSymmetry.tile_apply_dir hflip _ west
    rw [e1, e2, htile]
  · intro a _ hak x hx hhit
    obtain ⟨k, hk0, hx1, -⟩ := hx
    rw [stepVector_north] at hx1
    simp only [shieldBase, glueMid, scale4Midpoint, Prod.fst_add, mul_zero, add_zero] at hx1
    rw [hflip_pathPos, hflip_pathPos, hflip_pathPos, hflip_pathPos] at hx1
    simp only [Fin.isValue, ↓reduceIte] at hx1
    rw [hsucc] at hx1
    have hsegx := hhit.1
    simp only [scale4Position] at hsegx
    rw [hflip_pathPos, hflip_pathPos] at hsegx
    simp only [Fin.isValue, ↓reduceIte] at hsegx
    have ha1 := hle a (by omega)
    have ha2 := hle (a + 1) (by omega)
    have hk1 : pathPos P (P.nodes.length - 1) 0 = pathPos P (P.nodes.length - 2) 0 + 1 := by
      rw [← hsucc]; exact hke.2.1
    omega

/-- **Row 39 — Lemma 4.2** (mrw. 2488–2510, S06: `|T| + 1`).  If the last tile of `P` is the
unique easternmost tile of `σ ∪ asm(P)` and at least `|T| + 1` glues of `P` are visible from
the south and point west, then `P` is pumpable or fragile. -/
theorem lemma_4_2 (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) (W : Finset ℕ)
    (hW : S.tileSet.card + 1 ≤ W.card)
    (hWv : ∀ a ∈ W, GlueVisible S P a south ∧ GluePoints P a west) :
    PumpableOrFragile S P := by
  classical
  obtain ⟨parent, hanch⟩ := hP
  have hmem : ∀ a ∈ W, (pathNode P a).2 ∈ S.tileSet := by
    intro a ha
    have hlen := (hWv a ha).1.1
    apply hanch.inventory
    rw [pathNode_eq_getElem P (by omega)]
    exact List.getElem_mem _
  -- pigeonhole over tile types
  have hcoll : ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ (pathNode P i).2 = (pathNode P j).2 := by
    by_contra hno
    push_neg at hno
    have := Finset.card_le_card_of_injOn (fun a => (pathNode P a).2) (fun a ha => hmem a ha)
      (fun a ha b hb hab => by
        by_contra hne
        exact hno a ha b hb hne hab)
    omega
  obtain ⟨i, hiW, j, hjW, hne, htile⟩ := hcoll
  have key : ∀ i j, i ∈ W → j ∈ W → i < j → (pathNode P i).2 = (pathNode P j).2 →
      PumpableOrFragile S P := by
    intro i j hiW hjW hij ht
    apply pumpableOrFragile_of_map hflip
    exact pumpableOrFragile_of_shield (S := hflip.system S) shieldLemma htemp
      (producible_map hflip ⟨parent, hanch⟩)
      (west_shield hlast hij (hWv i hiW).1 (hWv j hjW).1 (hWv i hiW).2 (hWv j hjW).2 ht)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j hiW hjW h htile
  · exact key j i hjW hiW h htile.symm

end MRW20
end Tile
