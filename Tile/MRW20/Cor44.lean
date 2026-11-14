/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Theorem46

/-!
# MRW20 Corollary 4.4: horizontal spans pointing north (row 43)

MRW20 PLAN v10 §2 row **43** (Corollary 4.4, mrw. 2567–2576; P2 G3.1 last paragraph: "the
corrected finite-hole version of Lemma 4.3 and, by rotation, Corollary 4.4").

"The corollary statement is simply a rotation of the statement of Lemma 4.3" (mrw.
2567–2569).  Here the rotation is `rot : (x, y) ↦ (y, −x)` (north ↦ east, east ↦ south,
west ↦ north).  To read the rotated Lemma 4.3 back in the original frame we need visibility
in both directions of the transport:

* `image_obstacles_subset` — `g '' O(P,σ) ⊆ O(gP, gσ)` (the converse of SL4's
  `obstacles_path_subset`), hence `glueVisible_of_map`: visibility of the image glue gives
  visibility of the glue;
* `gluePoints_of_map` — pointing directions pull back;
* `exceptionalRows S P` — the glue rows crossed by a seed–seed or `P_0`–seed unit segment;
  `exceptionalColumns_rot`: they are the exceptional columns of the rotated path, so
  `|exceptionalRows| ≤ |σ|` (`exceptionalRows_card`).
* `LastUniqueNorth S P` — the last tile is the unique northernmost tile of `σ ∪ asm(P)`.
* `corollary_4_4` (row 43, the northern case): either `P` is pumpable or fragile, or there is a
  glue row `y_0 ≤ y_q + |T| + |σ|` such that on every glue row `z` with `y_0 ≤ z ≤ Y`
  (`Y = y_last − 1`) outside `exceptionalRows`, the horizontal span of `P` on `z` exists and
  points north.  The southern case is the same statement for the vertical mirror.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

/-! ## Visibility pulled back -/

section Pull

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw} (g : LatticeSymmetry 2)

/-- The image of the repaired obstacle set lies in the obstacle set of the image. -/
theorem image_obstacles_subset :
    g.segment '' obstacles S P ⊆ obstacles (g.system S) (g.path P) := by
  have hsupp : (g.system S).seed.support = g.pos '' S.seed.support :=
    g.support_assembly S.seed
  rintro _ ⟨⟨u, v⟩, ((hs | hs) | hs), rfl⟩
  · obtain ⟨a, ha, he⟩ := mem_pathObstacles_iff.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine Or.inl (Or.inl (mem_pathObstacles_iff.2 ⟨a, by rw [length_sys]; exact ha, ?_⟩))
    rw [pathPos_sys, pathPos_sys]
    rfl
  · obtain ⟨hadj, hu, hv⟩ := hs
    refine Or.inl (Or.inr ⟨(g.adjacent_pos_iff u v).2 hadj, ?_, ?_⟩)
    · rw [hsupp]; exact ⟨u, hu, rfl⟩
    · rw [hsupp]; exact ⟨v, hv, rfl⟩
  · obtain ⟨hu, hadj, hv⟩ := hs
    have hu' : u = P.head.1 := hu
    refine Or.inr ⟨?_, (g.adjacent_pos_iff u v).2 hadj, by rw [hsupp]; exact ⟨v, hv, rfl⟩⟩
    show g.pos u = _
    rw [head_sys, hu']

/-- Visibility of the image glue gives visibility of the glue. -/
theorem glueVisible_of_map {a : ℕ} {e : Direction 2}
    (h : GlueVisible (g.system S) (g.path P) a (g.dir e)) : GlueVisible S P a e := by
  refine ⟨by have := h.1; rwa [length_sys] at this, ?_⟩
  have h2 := h.2
  rw [pathPos_sys, pathPos_sys] at h2
  exact (LatticeSymmetry.visibleFrom_iff g _ e _ _).1
    (visibleFrom_mono (image_obstacles_subset g) h2)

/-- Pointing directions pull back. -/
theorem gluePoints_of_map {a : ℕ} {e : Direction 2}
    (h : GluePoints (g.path P : TypedPath 2 (g.system S).glue.interactionLaw) a (g.dir e)) :
    GluePoints P a e := by
  refine ⟨by have := h.1; rwa [length_sys] at this, ?_⟩
  have h2 := h.2
  rw [pathPos_sys, pathPos_sys, ← LatticeSymmetry.pos_step] at h2
  exact g.pos_injective h2

end Pull

/-! ## Rows, the rotated frame -/

section Rows

variable {Label : Type*} [DecidableEq Label]

/-- **Row 43, the exceptional rows** (P2 G3.1, "vertically the same proof applies"): glue
rows crossed by a vertical unit segment between two adjacent seed tiles or between `P_0` and
an adjacent seed tile. -/
def exceptionalRows (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) : Set ℤ :=
  crossedRows (seedObstacles S ∪ anchorObstacles S P)

/-- **Row 43 hypothesis** (mrw. 2570–2571): the last tile of `P` is the unique northernmost
tile of `σ ∪ asm(P)`. -/
def LastUniqueNorth (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  (∀ q ∈ S.seed.support, q 1 < P.last.1 1) ∧
    ∀ a, a + 1 < P.nodes.length → pathPos P a 1 < P.last.1 1

end Rows

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

theorem rot_dir_north : rot.dir north = east := rfl
theorem rot_dir_east : rot.dir east = south := rfl
theorem rot_dir_west : rot.dir west = north := rfl

/-- The exceptional columns of the rotated path are the exceptional rows. -/
theorem exceptionalColumns_rot :
    exceptionalColumns (rot.system S)
      (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) = exceptionalRows S P := by
  have hsupp : (rot.system S).seed.support = rot.pos '' S.seed.support :=
    rot.support_assembly S.seed
  have hhead : (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw).head.1 =
      rot.pos P.head.1 := head_sys rot
  ext c
  constructor
  · rintro ⟨⟨u, v⟩, hs, r, hh⟩
    simp only [HorizontalAt] at hh
    rcases hs with ⟨hadj, hu, hv⟩ | ⟨hu, hadj, hv⟩
    · rw [hsupp] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      simp only [rot_pos_zero, rot_pos_one] at hh
      refine ⟨(u', v'), Or.inl ⟨(rot.adjacent_pos_iff u' v').1 hadj, hu', hv'⟩, -r, ?_⟩
      simp only [VerticalAt]
      omega
    · rw [hsupp] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      have hu' : u = rot.pos P.head.1 := by
        have h := hu
        simp only at h
        rw [h, hhead]
      subst hu'
      simp only [rot_pos_zero, rot_pos_one] at hh
      refine ⟨(P.head.1, v'), Or.inr ⟨rfl, (rot.adjacent_pos_iff _ v').1 hadj, hv'⟩, -r, ?_⟩
      simp only [VerticalAt]
      omega
  · rintro ⟨⟨u, v⟩, hs, r, hh⟩
    simp only [VerticalAt] at hh
    rcases hs with ⟨hadj, hu, hv⟩ | ⟨hu, hadj, hv⟩
    · refine ⟨(rot.pos u, rot.pos v), Or.inl ⟨(rot.adjacent_pos_iff u v).2 hadj,
        by rw [hsupp]; exact ⟨u, hu, rfl⟩, by rw [hsupp]; exact ⟨v, hv, rfl⟩⟩, -r, ?_⟩
      simp only [HorizontalAt, rot_pos_zero, rot_pos_one]
      omega
    · have hu' : u = P.head.1 := hu
      subst hu'
      refine ⟨(rot.pos P.head.1, rot.pos v), Or.inr ⟨hhead.symm,
        (rot.adjacent_pos_iff _ v).2 hadj, by rw [hsupp]; exact ⟨v, hv, rfl⟩⟩, -r, ?_⟩
      simp only [HorizontalAt, rot_pos_zero, rot_pos_one]
      omega

/-- **Row 43, `|exceptionalRows| ≤ |σ|`.** -/
theorem exceptionalRows_card (hP : ProduciblePath S P) :
    (exceptionalRows S P).Finite ∧ (exceptionalRows S P).ncard ≤ S.seed.support.ncard := by
  have h := exceptionalColumns_card (producible_map rot hP)
  rw [exceptionalColumns_rot, LatticeSymmetry.system_seed, LatticeSymmetry.ncard_support] at h
  exact h

/-- An east glue of the rotated path is a north glue of the path, one row up. -/
theorem rot_east_facts {b : ℕ}
    (h : GluePoints (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) b east) :
    GluePoints P b north ∧ pathPos P (b + 1) 1 = pathPos P b 1 + 1 ∧
      pathPos P (b + 1) 0 = pathPos P b 0 := by
  refine ⟨gluePoints_of_map rot (by rw [rot_dir_north]; exact h), ?_⟩
  rw [gluePoints_east_iff, pathPos_sys, pathPos_sys] at h
  have h1 := h.2.1
  have h2 := h.2.2
  rw [rot_pos_zero, rot_pos_zero] at h1
  rw [rot_pos_one, rot_pos_one] at h2
  exact ⟨h1, by omega⟩

/-- **Row 43 — Corollary 4.4, northern case** (mrw. 2570–2576; P2 G3.1).  Let `P` be
producible with its last tile the unique northernmost tile of `σ ∪ asm(P)`, and `q` any tile
position of `σ ∪ asm(P)`.  Either `P` is pumpable or fragile, or there is a glue row
`y_0 ≤ y_q + |T| + |σ|` (not exceptional when `y_0 ≤ Y`) such that on every glue row `z` with
`y_0 ≤ z ≤ Y` (`Y = y_last − 1`) outside `exceptionalRows S P`, the horizontal span of `P` on
`z` exists and points north. -/
theorem corollary_4_4 (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueNorth S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = q) :
    PumpableOrFragile S P ∨
      ∃ y0 : ℤ, q 1 ≤ y0 ∧ y0 ≤ q 1 + S.tileSet.card + S.seed.support.ncard ∧
        (y0 < P.last.1 1 → y0 ∉ exceptionalRows S P) ∧
        ∀ z, y0 ≤ z → z < P.last.1 1 → z ∉ exceptionalRows S P →
          ∃ s n, HorizontalSpanOnRow S P s n z ∧ SpanPointsNorth P s n := by
  have hsupp : (rot.system S).seed.support = rot.pos '' S.seed.support :=
    rot.support_assembly S.seed
  have hlastR : (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw).last.1 0 =
      P.last.1 1 := by
    rw [show (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw).last =
      rot.node P.last from LatticeSymmetry.path_last rot P]
    exact rot_pos_zero _
  have hU : LastUniqueEast (rot.system S)
      (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) := by
    refine ⟨fun q hq => ?_, fun a ha => ?_⟩
    · rw [hsupp] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      rw [rot_pos_zero, hlastR]
      exact hlast.1 q' hq'
    · rw [length_sys] at ha
      rw [pathPos_sys, rot_pos_zero, hlastR]
      exact hlast.2 a ha
  have hqR : rot.pos q ∈ (rot.system S).seed.support ∨
      ∃ a, a < (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw).nodes.length ∧
        pathPos (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) a = rot.pos q := by
    rcases hq with hq | ⟨a, ha, rfl⟩
    · exact Or.inl (by rw [hsupp]; exact ⟨q, hq, rfl⟩)
    · exact Or.inr ⟨a, by rw [length_sys]; exact ha, by rw [pathPos_sys]⟩
  rcases lemma_4_3 (S := rot.system S) shieldLemma htemp (producible_map rot hP) hU hqR with
    h | ⟨a, hla, ha, haE, hall⟩
  · exact Or.inl (pumpableOrFragile_of_map rot h)
  have hE := exceptionalColumns_rot (S := S) (P := P)
  have hx0 : ∀ b, pathPos (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) b 0 =
      pathPos P b 1 := fun b => by rw [pathPos_sys, rot_pos_zero]
  rw [rot_pos_zero] at hla ha
  rw [LatticeSymmetry.card_tileSet_system, LatticeSymmetry.system_seed,
    LatticeSymmetry.ncard_support] at ha
  refine Or.inr ⟨a, hla, ha, fun h => by rw [← hE]; exact haE (by rw [hlastR]; exact h),
    fun z h1 h2 h3 => ?_⟩
  obtain ⟨s', n', ⟨⟨hvs, hvn, hmid⟩, hcol⟩, hes, hen⟩ :=
    hall z h1 (by rw [hlastR]; exact h2) (by rw [hE]; exact h3)
  have hx := span_x_eq ⟨hvs, hvn, hmid⟩ hes hen
  rw [hx0, hx0] at hx
  rw [glueColumn_of_east hes, hx0] at hcol
  obtain ⟨hns, hys, -⟩ := rot_east_facts hes
  obtain ⟨hnn, hyn, -⟩ := rot_east_facts hen
  have hvE : GlueVisible S P s' east :=
    glueVisible_of_map rot (by rw [rot_dir_east]; exact hvs)
  have hvW : GlueVisible S P n' west :=
    glueVisible_of_map rot (by rw [rot_dir_west]; exact hvn)
  refine ⟨n', s', ⟨⟨hvW, hvE, ?_⟩, ?_⟩, hnn, hns⟩
  · simp only [glueMid, scale4Midpoint]
    rw [hys, hyn]
    omega
  · rw [glueRow, hyn]
    rw [min_eq_left (by omega)]
    omega

end MRW20
end Tile
