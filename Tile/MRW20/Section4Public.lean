/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Headline
import Tile.MRW20.Cor44

/-!
# Public forms of MRW20 Section 4

Drafted for Lean 4.33 against xiangyazi24/tile c1cd668fb (Mathlib db584cd6d4); compiled and
accepted in the the accepted build integration build, standard axioms.

Theorem 4.6 allows ties for the last tile's maximal x-coordinate.
Corollary 4.4 uses the existing repaired visibility and exceptional rows.

For the southern conclusion, y0 is a cutoff in tile coordinates.
The included glue-row indices satisfy lastY ≤ z < y0.
Row z means geometric height z + 1/2, so reflection sends z to -z - 1.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

variable {Label : Type*} [DecidableEq Label]

/-- MRW20 Theorem 4.6 with ties allowed in the final maximal column.
Apply the strict version to the prefix ending at the first visit to that
column, then lift either conclusion to the original path. -/
theorem theorem_4_6_public (S : System 2 Label)
    (P : TypedPath 2 S.glue.interactionLaw) :
    S.TemperatureOne → ProduciblePath S P →
    (∀ z ∈ P.nodes, z.1 0 ≤ P.last.1 0) →
    (∀ q ∈ S.seed.support,
      (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤
        P.last.1 0 - q 0) →
    Pumpable S P ∨ FragilePath S P := by
  classical
  intro htemp hP heast hmargin
  obtain ⟨m, hm, hhit, hbefore⟩ :=
    TypedWord.exists_firstIndex P.nodes
      (fun p => p 0 = P.last.1 0) ⟨P.last, P.last_mem, rfl⟩
  let Q := P.take (m + 1) (Nat.succ_pos m)
  have hlast : Q.last = P.nodes[m] := by
    simpa [Q] using
      P.take_last (m + 1) (Nat.succ_pos m) (Nat.succ_le_of_lt hm)
  have hlastX : Q.last.1 0 = P.last.1 0 := by
    rw [hlast]
    exact hhit
  have hstrict :
      ∀ z ∈ Q.nodes, z ≠ Q.last → z.1 0 < Q.last.1 0 := by
    intro z hz hne
    change z ∈ P.nodes.take (m + 1) at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.length_take] at hk
    rw [hlast, List.getElem_take] at hne
    have hklen : k < P.nodes.length := by omega
    have hkm : k < m := by
      by_contra hge
      have hkm' : k = m := by omega
      subst k
      exact hne rfl
    rw [List.getElem_take, hlastX]
    have hle := heast (P.nodes[k]'hklen) (List.getElem_mem hklen)
    have hnot :
        (P.nodes[k]'hklen).1 0 ≠ P.last.1 0 := hbefore k hkm
    omega
  have hmarginQ :
      ∀ q ∈ S.seed.support,
        (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤
          Q.last.1 0 - q 0 := by
    intro q hq
    rw [hlastX]
    exact hmargin q hq
  rcases theorem_4_6 S Q htemp
      (hP.take (m + 1) (Nat.succ_pos m)) hstrict hmarginQ with hpump | hfragile
  · exact Or.inl
      (pumpable_of_prefix S P (m + 1) (Nat.succ_pos m) hpump)
  · exact Or.inr
      (fragilePath_of_prefix S P (m + 1) (Nat.succ_pos m) hfragile)

/-- The last tile is the unique southernmost tile of the seed and path. -/
def LastUniqueSouth (S : System 2 Label)
    (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  (∀ q ∈ S.seed.support, P.last.1 1 < q 1) ∧
    ∀ a, a + 1 < P.nodes.length → P.last.1 1 < pathPos P a 1

section SouthernTransport

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- Reflection sends the glue row at height r + 1/2 to the glue row
at height (-r - 1) + 1/2. This applies also to the exceptional rows. -/
theorem exceptionalRows_vflip_iff (r : ℤ) :
    r ∈ exceptionalRows (vflip.system S)
      (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) ↔
      -r - 1 ∈ exceptionalRows S P := by
  have hsupp : (vflip.system S).seed.support = vflip.pos '' S.seed.support :=
    vflip.support_assembly S.seed
  have hhead :
      (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).head.1 =
        vflip.pos P.head.1 :=
    head_sys vflip
  constructor
  · rintro ⟨⟨u, v⟩, hs, c, hh⟩
    rcases hs with ⟨hadj, hu, hv⟩ | ⟨hu, hadj, hv⟩
    · rw [hsupp] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      simp only [VerticalAt, vflip_pos_zero, vflip_pos_one] at hh
      refine ⟨(u', v'),
        Or.inl ⟨(vflip.adjacent_pos_iff u' v').1 hadj, hu', hv'⟩, c, ?_⟩
      simp only [VerticalAt]
      omega
    · rw [hsupp] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      have hu' : u = vflip.pos P.head.1 := by
        have h := hu
        simp only at h
        rw [h, hhead]
      subst hu'
      simp only [VerticalAt, vflip_pos_zero, vflip_pos_one] at hh
      refine ⟨(P.head.1, v'),
        Or.inr ⟨rfl, (vflip.adjacent_pos_iff _ v').1 hadj, hv'⟩, c, ?_⟩
      simp only [VerticalAt]
      omega
  · rintro ⟨⟨u, v⟩, hs, c, hh⟩
    simp only [VerticalAt] at hh
    rcases hs with ⟨hadj, hu, hv⟩ | ⟨hu, hadj, hv⟩
    · refine ⟨(vflip.pos u, vflip.pos v),
        Or.inl ⟨(vflip.adjacent_pos_iff u v).2 hadj,
          by rw [hsupp]; exact ⟨u, hu, rfl⟩,
          by rw [hsupp]; exact ⟨v, hv, rfl⟩⟩, c, ?_⟩
      simp only [VerticalAt, vflip_pos_zero, vflip_pos_one]
      omega
    · have hu' : u = P.head.1 := hu
      subst hu'
      refine ⟨(vflip.pos P.head.1, vflip.pos v),
        Or.inr ⟨hhead.symm, (vflip.adjacent_pos_iff _ v).2 hadj,
          by rw [hsupp]; exact ⟨v, hv, rfl⟩⟩, c, ?_⟩
      simp only [VerticalAt, vflip_pos_zero, vflip_pos_one]
      omega

/-- A north-pointing horizontal span of the reflected system pulls back
to a south-pointing horizontal span on the reflected glue row. -/
theorem horizontalSpanOnRow_south_of_vflip {s n : ℕ} {r : ℤ}
    (hspan : HorizontalSpanOnRow (vflip.system S)
      (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) s n r)
    (hnorth : SpanPointsNorth
      (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) s n) :
    HorizontalSpanOnRow S P s n (-r - 1) ∧ SpanPointsSouth P s n := by
  have hws : GlueVisible S P s west :=
    glueVisible_of_map vflip (by
      rw [show vflip.dir west = west from rfl]
      exact hspan.1.1)
  have hen : GlueVisible S P n east :=
    glueVisible_of_map vflip (by
      rw [vflip_dir_east]
      exact hspan.1.2.1)
  have hss : GluePoints P s south :=
    gluePoints_of_map vflip (by
      rw [vflip_dir_south]
      exact hnorth.1)
  have hns : GluePoints P n south :=
    gluePoints_of_map vflip (by
      rw [vflip_dir_south]
      exact hnorth.2)
  have hsY : pathPos P (s + 1) 1 = pathPos P s 1 - 1 := by
    have h := congrArg (fun p : Position 2 => p 1) hss.2
    simpa [Position.translate_apply, south, Direction.step,
      AxisSign.coefficient, sub_eq_add_neg, add_comm] using h
  refine ⟨⟨⟨hws, hen, ?_⟩, ?_⟩, hss, hns⟩
  · have hmid := hspan.1.2.2
    simp only [glueMid, scale4Midpoint, pathPos_sys, vflip_pos_one] at hmid ⊢
    omega
  · have hrow := hspan.2
    simp only [glueRow, pathPos_sys, vflip_pos_one] at hrow
    rw [hsY, min_eq_left (by omega)] at hrow
    unfold glueRow
    rw [hsY, min_eq_right (by omega)]
    omega

end SouthernTransport

/-- Corollary 4.4, southern case, conditional on the Shield lemma.

The cutoff y0 is in tile coordinates: the included glue-row indices are
P.last.1 1 ≤ z < y0. Their highest possible index is y0 - 1.
A glue row indexed by z has geometric height z + 1/2. -/
theorem corollary_4_4_south_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P)
    (hlast : LastUniqueSouth S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨
      ∃ a, a < P.nodes.length ∧ pathPos P a = q) :
    PumpableOrFragile S P ∨
      ∃ y0 : ℤ,
        q 1 - S.tileSet.card - S.seed.support.ncard ≤ y0 ∧
        y0 ≤ q 1 ∧
        (P.last.1 1 < y0 → y0 - 1 ∉ exceptionalRows S P) ∧
        ∀ z, P.last.1 1 ≤ z → z < y0 → z ∉ exceptionalRows S P →
          ∃ s n, HorizontalSpanOnRow S P s n z ∧ SpanPointsSouth P s n := by
  have hsupp : (vflip.system S).seed.support = vflip.pos '' S.seed.support :=
    vflip.support_assembly S.seed
  have hlastF :
      (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).last.1 1 =
        -P.last.1 1 := by
    rw [show
      (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).last =
        vflip.node P.last from LatticeSymmetry.path_last vflip P]
    exact vflip_pos_one _
  have hU : LastUniqueNorth (vflip.system S)
      (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) := by
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · rw [hsupp] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      rw [vflip_pos_one, hlastF]
      have h := hlast.1 p' hp'
      omega
    · rw [length_sys] at ha
      rw [pathPos_sys, vflip_pos_one, hlastF]
      have h := hlast.2 a ha
      omega
  have hqF :
      vflip.pos q ∈ (vflip.system S).seed.support ∨
        ∃ a,
          a < (vflip.path P :
            TypedPath 2 (vflip.system S).glue.interactionLaw).nodes.length ∧
          pathPos (vflip.path P :
            TypedPath 2 (vflip.system S).glue.interactionLaw) a = vflip.pos q := by
    rcases hq with hq | ⟨a, ha, rfl⟩
    · exact Or.inl (by rw [hsupp]; exact ⟨q, hq, rfl⟩)
    · exact Or.inr ⟨a, by rw [length_sys]; exact ha, by rw [pathPos_sys]⟩
  rcases corollary_4_4
      (S := vflip.system S)
      (P := (vflip.path P :
        TypedPath 2 (vflip.system S).glue.interactionLaw))
      shieldLemma htemp (producible_map vflip hP) hU hqF with
    h | ⟨a, hla, ha, haE, hall⟩
  · exact Or.inl (pumpableOrFragile_of_map vflip h)
  rw [vflip_pos_one] at hla ha
  rw [LatticeSymmetry.card_tileSet_system, LatticeSymmetry.system_seed,
    LatticeSymmetry.ncard_support] at ha
  refine Or.inr ⟨-a, by omega, by omega, ?_, ?_⟩
  · intro h he
    apply haE (by rw [hlastF]; omega)
    exact (exceptionalRows_vflip_iff (S := S) (P := P) a).2 he
  · intro z hzlast hzy hzE
    have hrow : -(-z - 1) - 1 = z := by omega
    have hrE :
        -z - 1 ∉ exceptionalRows (vflip.system S)
          (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) := by
      intro he
      have he' :=
        (exceptionalRows_vflip_iff (S := S) (P := P) (-z - 1)).1 he
      rw [hrow] at he'
      exact hzE he'
    obtain ⟨s, n, hspan, hpoints⟩ :=
      hall (-z - 1) (by omega) (by rw [hlastF]; omega) hrE
    have hpull :=
      horizontalSpanOnRow_south_of_vflip (S := S) (P := P) hspan hpoints
    rw [hrow] at hpull
    exact ⟨s, n, hpull⟩

/-- Corollary 4.4, northern case, with the Shield lemma discharged. -/
theorem corollary_4_4_north
    (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P)
    (hlast : LastUniqueNorth S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨
      ∃ a, a < P.nodes.length ∧ pathPos P a = q) :
    PumpableOrFragile S P ∨
      ∃ y0 : ℤ,
        q 1 ≤ y0 ∧
        y0 ≤ q 1 + S.tileSet.card + S.seed.support.ncard ∧
        (y0 < P.last.1 1 → y0 ∉ exceptionalRows S P) ∧
        ∀ z, y0 ≤ z → z < P.last.1 1 → z ∉ exceptionalRows S P →
          ∃ s n, HorizontalSpanOnRow S P s n z ∧ SpanPointsNorth P s n :=
  corollary_4_4 (S := S) (P := P) lemma_3_1 htemp hP hlast hq

/-- Corollary 4.4, southern case, with the Shield lemma discharged. -/
theorem corollary_4_4_south
    (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P)
    (hlast : LastUniqueSouth S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨
      ∃ a, a < P.nodes.length ∧ pathPos P a = q) :
    PumpableOrFragile S P ∨
      ∃ y0 : ℤ,
        q 1 - S.tileSet.card - S.seed.support.ncard ≤ y0 ∧
        y0 ≤ q 1 ∧
        (P.last.1 1 < y0 → y0 - 1 ∉ exceptionalRows S P) ∧
        ∀ z, P.last.1 1 ≤ z → z < y0 → z ∉ exceptionalRows S P →
          ∃ s n, HorizontalSpanOnRow S P s n z ∧ SpanPointsSouth P s n :=
  corollary_4_4_south_of_shieldLemma lemma_3_1 S P htemp hP hlast hq

end MRW20
end Tile
