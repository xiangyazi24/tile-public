/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.VisibleEast
import Tile.MRW20.WestGlues
import Tile.Geometry.Planar.SeedBounds

/-!
# MRW20 Lemma 4.3, hole-tolerant: east spans on all good columns (row 42)

MRW20 PLAN v10 §2 row **42** (Lemma 4.3, mrw. 2550–2566), repaired as P2 G3.1
(`plans/mrw20/rounds/r02-pro.md:886–896`; ledger S08 REPRODUCED-BY-2: seed columns may have
no span; S09: the absolute bound `x_0 ≤ |T| + |σ|` is not translation invariant).

* `exceptionalColumns S P` — the set `E` of glue columns crossed by a seed–seed unit segment
  or a `P_0`–seed unit segment (all of them, P2 A2): the columns on which the seed part of
  `O(P,σ)` may block a vertical ray.
* `exceptionalColumns_card` — `|E| ≤ |σ|` (P2 G3.1, first paragraph): the graph on the seed
  and `P_0` is connected with `|σ| + 1` vertices (`Geometry.Planar.crossedColumns_card_le`).
* `crossed_of_not_exceptional` — the no-empty-column fact (P2 G3.1, third paragraph): every
  glue column between a tile of `σ ∪ asm(P)` and the last tile, outside `E`, is crossed by a
  bond of `P`.
* `exists_south_visible_on_column`, `exists_north_visible_on_column` — on a column outside
  `E` crossed by `P`, the lowest (highest) crossing bond is visible from the south (north)
  (P2 G3.1, second paragraph).
* `lemma23_east_north`, `lemma_4_2_north` — Lemma 2.3 and Lemma 4.2 for north-visible glues,
  by the vertical mirror `vflip`.
* `east_columns_core` — the counting step: among `|T| + |σ| + 1` columns at most `|σ|` are
  exceptional; if all chosen visible glues on the remaining `≥ |T| + 1` columns point west,
  Lemma 4.2 applies; otherwise Lemma 2.3 propagates east from the first east one.
* `lemma_4_3` (row 42) — if the last tile of `P` is the unique easternmost tile of
  `σ ∪ asm(P)`, then for every tile position `q` of `σ ∪ asm(P)`, either `P` is pumpable or
  fragile, or there is `a ≤ x_q + |T| + |σ|` such that on every glue column `x` with
  `a ≤ x ≤ X` (`X = x_last − 1`) outside `E`, the span of `P` on `x` exists and points east.
  With `q` a westernmost tile (`x_q = 0` after normalisation) this is the paper's
  `x_0 ≤ |T| + |σ|`, with the holes `E` made explicit.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

/-! ## Exceptional columns -/

section Defs

variable {Label : Type*} [DecidableEq Label]

/-- **Row 42, the exceptional columns `E`** (P2 G3.1, A2): glue columns crossed by a unit
segment between two adjacent seed tiles or between `P_0` and an adjacent seed tile. -/
def exceptionalColumns (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) :
    Set ℤ :=
  crossedColumns (seedObstacles S ∪ anchorObstacles S P)

end Defs

/-- An adjacent pair on opposite sides of glue column `c` is a horizontal segment at `c`. -/
theorem horizontalAt_of_cross {u v : Position 2} (hadj : Adjacent u v) {c : ℤ}
    (h : (u 0 ≤ c ∧ c + 1 ≤ v 0) ∨ (v 0 ≤ c ∧ c + 1 ≤ u 0)) :
    HorizontalAt (u, v) c (u 1) := by
  show u 1 = u 1 ∧ v 1 = u 1 ∧ ((u 0 = c ∧ v 0 = c + 1) ∨ (u 0 = c + 1 ∧ v 0 = c))
  rcases adjacent_coords hadj with h' | h' | h' | h' <;> omega

/-- A grid walk from `x` to `y` crosses every glue column `c` with `x_0 ≤ c < y_0`. -/
theorem walk_crosses {V : Set (Position 2)} {x y : Position 2}
    (h : Relation.ReflTransGen (RestrictedEdge Adjacent V) x y) {c : ℤ} (hx : x 0 ≤ c)
    (hy : c < y 0) : ∃ u v, u ∈ V ∧ v ∈ V ∧ Adjacent u v ∧ HorizontalAt (u, v) c (u 1) := by
  revert hy
  induction h with
  | refl => intro hy; omega
  | @tail b z _ hbz ih =>
    intro hy
    by_cases hb : c < b 0
    · exact ih hb
    · exact ⟨b, z, hbz.1, hbz.2.1, hbz.2.2,
        horizontalAt_of_cross hbz.2.2 (Or.inl ⟨by omega, by omega⟩)⟩

section Path

variable {Label : Type*} [DecidableEq Label] {law : Model.InteractionLaw (GluePort Label)}

/-- A path crosses every glue column between two of its tiles (west to east). -/
theorem path_crosses (P : TypedPath 2 law) {c : ℤ} : ∀ n a, a + n < P.nodes.length →
    pathPos P a 0 ≤ c → c < pathPos P (a + n) 0 →
    ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1) := by
  intro n
  induction n with
  | zero => intro a _ h1 h2; simp only [Nat.add_zero] at h2; omega
  | succ n ih =>
    intro a ha h1 h2
    by_cases hb : pathPos P (a + 1) 0 ≤ c
    · exact ih (a + 1) (by omega) hb (by rw [show a + 1 + n = a + (n + 1) by omega]; exact h2)
    · exact ⟨a, by omega,
        horizontalAt_of_cross (pathPos_adjacent P (by omega)) (Or.inl ⟨h1, by omega⟩)⟩

end Path

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

theorem parent_mem_seed {parent : Node 2 (GluePort Label)} (hanch : SeedAnchored S parent P) :
    parent.1 ∈ S.seed.support := by
  have h := hanch.parent_occupied
  change S.seed parent.1 ≠ none
  change S.seed parent.1 = some parent.2 at h
  rw [h]
  exact Option.some_ne_none _

theorem head_adjacent_parent {parent : Node 2 (GluePort Label)}
    (hanch : SeedAnchored S parent P) : Adjacent P.head.1 parent.1 := by
  obtain ⟨e, hpos, -⟩ := hanch.parent_step
  exact ⟨e, hpos.symm⟩

/-- **Row 42, `|E| ≤ |σ|`** (P2 G3.1).  The seed together with `P_0` is grid-connected (seed
`IsAssembly`, the parent bond), has at most `|σ| + 1` cells, and every exceptional segment has
both endpoints in it. -/
theorem exceptionalColumns_card (hP : ProduciblePath S P) :
    (exceptionalColumns S P).Finite ∧
      (exceptionalColumns S P).ncard ≤ S.seed.support.ncard := by
  classical
  obtain ⟨parent, hanch⟩ := hP
  set V0 := S.seed_finite.toFinset with hV0
  have hmem : ∀ x, x ∈ V0 ↔ x ∈ S.seed.support := fun x => Set.Finite.mem_toFinset _
  have hpar := parent_mem_seed hanch
  have hadj := head_adjacent_parent hanch
  set V := insert P.head.1 V0 with hV
  have hseed : ∀ x ∈ S.seed.support, ∀ y ∈ S.seed.support,
      Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ Adjacent p q) x y := by
    intro x hx y hy
    have h := S.seed_isAssembly.connected hx hy
    clear hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      exact ih.tail ⟨Finset.mem_insert_of_mem ((hmem _).mpr hab.1),
        Finset.mem_insert_of_mem ((hmem _).mpr hab.2.1), hab.2.2⟩
  have hhp : P.head.1 ∈ V := Finset.mem_insert_self _ _
  have hpV : parent.1 ∈ V := Finset.mem_insert_of_mem ((hmem _).mpr hpar)
  have hconn : UnitConnected V := by
    intro x hx y hy
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ⟨hhp, hpV, hadj⟩ (hseed _ hpar _ ((hmem _).1 hy))
    · exact (hseed _ ((hmem _).1 hx) _ hpar).tail ⟨hpV, hhp, hadj.symm⟩
    · exact hseed _ ((hmem _).1 hx) _ ((hmem _).1 hy)
  have hO : ∀ s ∈ seedObstacles S ∪ anchorObstacles S P, s.1 ∈ V ∧ s.2 ∈ V := by
    rintro s (hs | hs)
    · exact ⟨Finset.mem_insert_of_mem ((hmem _).mpr hs.2.1),
        Finset.mem_insert_of_mem ((hmem _).mpr hs.2.2)⟩
    · exact ⟨by rw [hs.1]; exact hhp, Finset.mem_insert_of_mem ((hmem _).mpr hs.2.2)⟩
  obtain ⟨hfin, hcard⟩ := crossedColumns_card_le V ⟨_, hhp⟩ hconn _ hO
  refine ⟨hfin, ?_⟩
  have h1 : V.card ≤ V0.card + 1 := Finset.card_insert_le _ _
  have h2 : S.seed.support.ncard = V0.card := Set.ncard_eq_toFinset_card S.seed.support
      S.seed_finite
  unfold exceptionalColumns
  omega

/-- **Row 42, no empty column** (P2 G3.1).  Every glue column `c` outside `E` between a tile
`q` of `σ ∪ asm(P)` and the last tile is crossed by a bond of `P`. -/
theorem crossed_of_not_exceptional (hP : ProduciblePath S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = q) {c : ℤ}
    (hqc : q 0 ≤ c) (hcl : c < P.last.1 0) (hcE : c ∉ exceptionalColumns S P) :
    ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1) := by
  have hlen := P.nodes_length_pos
  have hlast := last_fst_eq P
  have hpath : ∀ a, a < P.nodes.length → pathPos P a 0 ≤ c → ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1) := by
    intro a ha h1
    refine path_crosses P (P.nodes.length - 1 - a) a (by omega) h1 ?_
    rw [show a + (P.nodes.length - 1 - a) = P.nodes.length - 1 by omega, ← hlast]
    exact hcl
  rcases hq with hq | ⟨a, ha, rfl⟩
  · obtain ⟨parent, hanch⟩ := hP
    have hpar := parent_mem_seed hanch
    have hadj := head_adjacent_parent hanch
    by_cases h1 : c < parent.1 0
    · exfalso
      obtain ⟨u, v, hu, hv, huv, hh⟩ := walk_crosses (S.seed_isAssembly.connected hq hpar) hqc h1
      exact hcE ⟨(u, v), Or.inl ⟨huv, hu, hv⟩, u 1, hh⟩
    · by_cases h2 : c < P.head.1 0
      · exfalso
        exact hcE ⟨(P.head.1, parent.1), Or.inr ⟨rfl, hadj, hpar⟩, P.head.1 1,
          horizontalAt_of_cross hadj (Or.inr ⟨by omega, by omega⟩)⟩
      · exact hpath 0 hlen (by rw [pathPos_zero]; omega)
  · exact hpath a ha hqc

theorem glueColumn_of_horizontalAt {b : ℕ} {c : ℤ}
    (h : HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) :
    glueColumn P b = c := by
  simp only [HorizontalAt] at h
  rcases h with ⟨-, -, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · rw [glueColumn, h0, h1]; exact min_eq_left (by omega)
  · rw [glueColumn, h0, h1]; exact min_eq_right (by omega)

/-- **Row 42, lowest crossing** (P2 G3.1).  On a glue column outside `E` crossed by `P`, the
lowest crossing bond is visible from the south under `O(P,σ)`. -/
theorem exists_south_visible_on_column {c : ℤ} (hcE : c ∉ exceptionalColumns S P)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) :
    ∃ b, GlueVisible S P b south ∧ glueColumn P b = c := by
  classical
  set F := (Finset.range P.nodes.length).filter (fun b => b + 1 < P.nodes.length ∧
    HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) with hF
  have hne : F.Nonempty := by
    obtain ⟨b, hb1, hb2⟩ := hb
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hb1, hb2⟩⟩
  obtain ⟨b, hbF, hmin⟩ := F.exists_min_image (fun b => pathPos P b 1) hne
  obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hbF
  refine ⟨b, ⟨hb1, ?_⟩, glueColumn_of_horizontalAt hb2⟩
  have hb2' := hb2
  simp only [HorizontalAt] at hb2'
  intro s hs x hx hhit
  obtain ⟨k, hk, hx1, hx2⟩ := hx
  rw [stepVector_south] at hx1 hx2
  simp only [scale4Midpoint] at hx1 hx2
  have hcol : x.1 = 4 * c + 2 := by omega
  have hy : x.2 < 4 * pathPos P b 1 := by omega
  obtain ⟨u, v⟩ := s
  have hc := hits_column hhit hcol
  rcases hs with ((hs | hs) | hs)
  · obtain ⟨a, ha, he⟩ := mem_pathObstacles_iff.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hh := horizontalAt_of_cross (pathPos_adjacent P ha) hc
    have haF : a ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ha, hh⟩
    have hm := hmin a haF
    simp only [HorizontalAt] at hh
    have hrow := hits_row hhit hh.2.1.symm
    omega
  · exact hcE ⟨(u, v), Or.inl hs, u 1, horizontalAt_of_cross hs.1 hc⟩
  · exact hcE ⟨(u, v), Or.inr hs, u 1, horizontalAt_of_cross hs.2.1 hc⟩

/-- **Row 42, highest crossing** (P2 G3.1): visible from the north. -/
theorem exists_north_visible_on_column {c : ℤ} (hcE : c ∉ exceptionalColumns S P)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) :
    ∃ b, GlueVisible S P b north ∧ glueColumn P b = c := by
  classical
  set F := (Finset.range P.nodes.length).filter (fun b => b + 1 < P.nodes.length ∧
    HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) with hF
  have hne : F.Nonempty := by
    obtain ⟨b, hb1, hb2⟩ := hb
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hb1, hb2⟩⟩
  obtain ⟨b, hbF, hmax⟩ := F.exists_max_image (fun b => pathPos P b 1) hne
  obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hbF
  refine ⟨b, ⟨hb1, ?_⟩, glueColumn_of_horizontalAt hb2⟩
  have hb2' := hb2
  simp only [HorizontalAt] at hb2'
  intro s hs x hx hhit
  obtain ⟨k, hk, hx1, hx2⟩ := hx
  rw [stepVector_north] at hx1 hx2
  simp only [scale4Midpoint] at hx1 hx2
  have hcol : x.1 = 4 * c + 2 := by omega
  have hy : 4 * pathPos P b 1 < x.2 := by omega
  obtain ⟨u, v⟩ := s
  have hc := hits_column hhit hcol
  rcases hs with ((hs | hs) | hs)
  · obtain ⟨a, ha, he⟩ := mem_pathObstacles_iff.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hh := horizontalAt_of_cross (pathPos_adjacent P ha) hc
    have haF : a ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ha, hh⟩
    have hm := hmax a haF
    simp only [HorizontalAt] at hh
    have hrow := hits_row hhit hh.2.1.symm
    omega
  · exact hcE ⟨(u, v), Or.inl hs, u 1, horizontalAt_of_cross hs.1 hc⟩
  · exact hcE ⟨(u, v), Or.inr hs, u 1, horizontalAt_of_cross hs.2.1 hc⟩

/-! ## North versions of Lemma 2.3 and Lemma 4.2 by the vertical mirror -/

theorem flip_gluePoints_west {a : ℕ} (h : GluePoints P a west) :
    GluePoints (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a west := by
  have := gluePoints_map vflip h
  rwa [show vflip.dir west = west from rfl] at this

theorem gluePoints_east_of_flip {a : ℕ}
    (h : GluePoints (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a east) :
    GluePoints P a east := by
  rw [gluePoints_east_iff] at h ⊢
  rw [flip_pathPos, flip_pathPos, flip_pathPos, flip_pathPos, length_sys] at h
  simp only [Fin.isValue, ↓reduceIte] at h
  exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-- **Lemma 2.3, north version** (mrw. 625–671 mirrored): if the last glue is visible from
the south, `glue i` and `glue j` are visible from the north, `glue i` points east and
`x_{P_i} < x_{P_j}`, then `glue j` points east. -/
theorem lemma23_east_north (hlast : GlueVisible S P (P.nodes.length - 2) south) {i j : ℕ}
    (hvi : GlueVisible S P i north) (hvj : GlueVisible S P j north)
    (hei : GluePoints P i east) (hx : pathPos P i 0 < pathPos P j 0) :
    GluePoints P j east := by
  have hl : GlueVisible (vflip.system S) (vflip.path P)
      ((vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).nodes.length - 2)
      north := by
    rw [length_sys]; exact flip_glueVisible_south hlast
  have hx' : pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) i 0 <
      pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) j 0 := by
    rw [flip_pathPos, flip_pathPos]
    simpa using hx
  exact gluePoints_east_of_flip (lemma23_east (vflip.system S) (vflip.path P) hl
    (flip_glueVisible_north hvi) (flip_glueVisible_north hvj) (flip_gluePoints_east hei) hx').2

/-- **Lemma 4.2, north version** (mrw. 2488–2510 mirrored; S06 `|T| + 1`). -/
theorem lemma_4_2_north (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) (W : Finset ℕ)
    (hW : S.tileSet.card + 1 ≤ W.card)
    (hWv : ∀ a ∈ W, GlueVisible S P a north ∧ GluePoints P a west) :
    PumpableOrFragile S P := by
  apply pumpableOrFragile_of_map vflip
  exact lemma_4_2 shieldLemma htemp (producible_map vflip hP) (flip_lastUniqueEast hlast) W
    (by rw [LatticeSymmetry.card_tileSet_system]; exact hW)
    (fun a ha => ⟨flip_glueVisible_north (hWv a ha).1, flip_gluePoints_west (hWv a ha).2⟩)

/-! ## The counting step -/

/-- **Row 42, counting core** (mrw. 2559–2566, P2 G3.1 fourth paragraph).  `V` is one
visibility side.  Among the columns `lo, …, lo + t + s`, at most `s` lie in `E`; if each
remaining column carries a `V`-glue and all of them point west, the Lemma 4.2 hypothesis
`h42` applies; otherwise the first east one at column `a` propagates east (Lemma 2.3,
`hprop`) to every column `≥ a` outside `E`. -/
theorem east_columns_core (V : ℕ → Prop) (E : Set ℤ) (hE : E.Finite) (t s : ℕ)
    (hEc : E.ncard ≤ s) (lo L : ℤ)
    (hcross : ∀ c, lo ≤ c → c < L → c ∉ E → ∃ a, V a ∧ glueColumn P a = c)
    (hhor : ∀ a, V a → GluePoints P a east ∨ GluePoints P a west)
    (hprop : ∀ i j, V i → V j → GluePoints P i east → pathPos P i 0 < pathPos P j 0 →
      GluePoints P j east)
    (h42 : ∀ W : Finset ℕ, t + 1 ≤ W.card → (∀ a ∈ W, V a ∧ GluePoints P a west) →
      PumpableOrFragile S P) :
    PumpableOrFragile S P ∨ ∃ a : ℤ, lo ≤ a ∧ a ≤ lo + t + s ∧ (a < L → a ∉ E) ∧
      ∀ c, a ≤ c → c < L → c ∉ E → ∃ i, V i ∧ glueColumn P i = c ∧ GluePoints P i east := by
  classical
  by_cases hshort : L ≤ lo + t + s
  · exact Or.inr ⟨lo + t + s, by omega, le_refl _, fun h => by omega, fun c h1 h2 _ => by omega⟩
  push_neg at hshort
  set C := (Finset.Icc lo (lo + t + s)).filter (fun c => c ∉ E) with hC
  have hCmem : ∀ c ∈ C, lo ≤ c ∧ c ≤ lo + t + s ∧ c < L ∧ c ∉ E := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    exact ⟨hc.1.1, hc.1.2, by omega, hc.2⟩
  have hCcard : t + 1 ≤ C.card := by
    have hsub : Finset.Icc lo (lo + t + s) ⊆ C ∪ hE.toFinset := by
      intro c hc
      by_cases h : c ∈ E
      · exact Finset.mem_union_right _ (hE.mem_toFinset.2 h)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : hE.toFinset.card = E.ncard := (Set.ncard_eq_toFinset_card E hE).symm
    have h3 : (Finset.Icc lo (lo + t + s)).card = t + s + 1 := by
      rw [Int.card_Icc]; omega
    omega
  have hcross' : ∀ c ∈ C, ∃ a, V a ∧ glueColumn P a = c := fun c hc =>
    hcross c (hCmem c hc).1 (hCmem c hc).2.2.1 (hCmem c hc).2.2.2
  choose! g hg using hcross'
  by_cases hex : ∃ c ∈ C, GluePoints P (g c) east
  · obtain ⟨c0, hc0, he0⟩ := hex
    obtain ⟨hlo0, hhi0, -, hE0⟩ := hCmem c0 hc0
    refine Or.inr ⟨c0, hlo0, hhi0, fun _ => hE0, fun c h1 h2 h3 => ?_⟩
    by_cases hcc : c = c0
    · rw [hcc]; exact ⟨g c0, (hg c0 hc0).1, (hg c0 hc0).2, he0⟩
    · obtain ⟨i, hVi, hci⟩ := hcross c (by omega) h2 h3
      refine ⟨i, hVi, hci, hprop (g c0) i (hg c0 hc0).1 hVi he0 ?_⟩
      have e1 := glueColumn_of_east he0
      rw [(hg c0 hc0).2] at e1
      have e2 : glueColumn P i ≤ pathPos P i 0 := min_le_left _ _
      omega
  · push_neg at hex
    left
    have hinj : Set.InjOn g ↑C := by
      intro x hx y hy hxy
      calc x = glueColumn P (g x) := ((hg x (Finset.mem_coe.1 hx)).2).symm
        _ = glueColumn P (g y) := by rw [hxy]
        _ = y := (hg y (Finset.mem_coe.1 hy)).2
    refine h42 (C.image g) (by rw [Finset.card_image_of_injOn hinj]; exact hCcard) ?_
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨(hg c hc).1, ?_⟩
    rcases hhor _ (hg c hc).1 with h | h
    · exact absurd h (hex c hc)
    · exact h

/-- The microgrid `x` of the midpoint of an east glue on column `c` is `4c + 2`. -/
theorem glueMid_fst_of_east {a : ℕ} {c : ℤ} (he : GluePoints P a east)
    (hc : glueColumn P a = c) : (glueMid P a).1 = 4 * c + 2 := by
  rw [glueColumn_of_east he] at hc
  rw [gluePoints_east_iff] at he
  simp only [glueMid, scale4Midpoint]
  rw [he.2.1]
  omega

/-! ## Lemma 4.3 -/

/-- **Row 42 — Lemma 4.3, hole-tolerant** (mrw. 2550–2566; P2 G3.1; S08, S09).  Let `P` be
producible and its last tile the unique easternmost tile of `σ ∪ asm(P)`, and let `q` be any
tile position of `σ ∪ asm(P)`.  Either `P` is pumpable or fragile, or there is a glue column
`a ≤ x_q + |T| + |σ|` such that for every glue column `x` with `a ≤ x ≤ X` (`X = x_last − 1`
the largest glue column) not in `E = exceptionalColumns S P`, the span of `P` on `x` exists
and points east; `a` itself is not exceptional when `a ≤ X` (P2: "the first such
nonexceptional column a").  `|E| ≤ |σ|` is `exceptionalColumns_card`. -/
theorem lemma_4_3 (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = q) :
    PumpableOrFragile S P ∨
      ∃ a : ℤ, q 0 ≤ a ∧ a ≤ q 0 + S.tileSet.card + S.seed.support.ncard ∧
        (a < P.last.1 0 → a ∉ exceptionalColumns S P) ∧
        ∀ x, a ≤ x → x < P.last.1 0 → x ∉ exceptionalColumns S P →
          ∃ s n, SpanOnColumn S P s n x ∧ SpanPointsEast P s n := by
  obtain ⟨hEfin, hEcard⟩ := exceptionalColumns_card hP
  have hS : ∀ c, q 0 ≤ c → c < P.last.1 0 → c ∉ exceptionalColumns S P →
      ∃ b, GlueVisible S P b south ∧ glueColumn P b = c := fun c h1 h2 h3 =>
    exists_south_visible_on_column h3 (crossed_of_not_exceptional hP hq h1 h2 h3)
  have hN : ∀ c, q 0 ≤ c → c < P.last.1 0 → c ∉ exceptionalColumns S P →
      ∃ b, GlueVisible S P b north ∧ glueColumn P b = c := fun c h1 h2 h3 =>
    exists_north_visible_on_column h3 (crossed_of_not_exceptional hP hq h1 h2 h3)
  rcases lemma_4_1 hlast with hA | hB
  · -- all north-visible glues point east; count south-visible glues
    rcases east_columns_core (fun a => GlueVisible S P a south) (exceptionalColumns S P) hEfin
        S.tileSet.card S.seed.support.ncard hEcard (q 0) (P.last.1 0) hS
        (fun a h => h.east_or_west)
        (fun i j hi hj hei hx =>
          (lemma23_east S P (hlast.last_visible_north (by have := hi.1; omega)) hi hj hei hx).2)
        (fun W hW hWv => lemma_4_2 shieldLemma htemp hP hlast W hW hWv) with
            h | ⟨a, hlo, ha, haE, hall⟩
    · exact Or.inl h
    · refine Or.inr ⟨a, hlo, ha, haE, fun x h1 h2 h3 => ?_⟩
      obtain ⟨s, hVs, hcs, hes⟩ := hall x h1 h2 h3
      obtain ⟨n, hVn, hcn⟩ := hN x (by omega) h2 h3
      refine ⟨s, n, ⟨⟨hVs, hVn, ?_⟩, hcs⟩, hes, hA n hVn⟩
      rw [glueMid_fst_of_east hes hcs, glueMid_fst_of_east (hA n hVn) hcn]
  · -- all south-visible glues point east; count north-visible glues
    rcases east_columns_core (fun a => GlueVisible S P a north) (exceptionalColumns S P) hEfin
        S.tileSet.card S.seed.support.ncard hEcard (q 0) (P.last.1 0) hN
        (fun a h => h.east_or_west)
        (fun i j hi hj hei hx =>
          lemma23_east_north (hlast.last_visible_south (by have := hi.1; omega)) hi hj hei hx)
        (fun W hW hWv => lemma_4_2_north shieldLemma htemp hP hlast W hW hWv)
        with h | ⟨a, hlo, ha, haE, hall⟩
    · exact Or.inl h
    · refine Or.inr ⟨a, hlo, ha, haE, fun x h1 h2 h3 => ?_⟩
      obtain ⟨n, hVn, hcn, hen⟩ := hall x h1 h2 h3
      obtain ⟨s, hVs, hcs⟩ := hS x (by omega) h2 h3
      refine ⟨s, n, ⟨⟨hVs, hVn, ?_⟩, hcs⟩, hB s hVs, hen⟩
      rw [glueMid_fst_of_east (hB s hVs) hcs, glueMid_fst_of_east hen hcn]

end MRW20
end Tile
