/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Compiled by the controller: mw17-sync-check int-v, 21 theorems, axioms propext, Classical.choice,
Quot.sound (draft Pro the source analysis; fixes: trivial for True, id hS, qualified pt2).

Intended file: Tile/MRW20/SpanRemarkDirected.lean
Target: Lean 4.33; Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
Project source inspected at xiangyazi24/tile, commit 35c0947ad.

The span results use the project's repaired visibility and exceptional sets.
The directedness results use the existing finite-or-omega production and
terminality predicates.
-/
import Tile.MRW20.EastSpans
import Tile.MRW20.Cor44
import Tile.MRW20.Headline
import Tile.ATAM.Transitivity

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label}
variable {P : TypedPath 2 S.glue.interactionLaw}

/-! ## The paper's seed-side qualification -/

/-- Geometric columns containing east or west side ports of seed tiles.

The integer c represents the half-integer glue column c + 1/2.
A seed tile at abscissa c or c + 1 has a side on that column.
There is no strength or binding filter: null/nonbinding sides and seed
sides abutting the first path tile are included. -/
def seedSideColumns (S : System 2 Label) : Set ℤ :=
  {c | ∃ p ∈ S.seed.support, p 0 = c ∨ p 0 = c + 1}

/-- The corresponding geometric footprint of north/south seed sides. -/
def seedSideRows (S : System 2 Label) : Set ℤ :=
  {r | ∃ p ∈ S.seed.support, p 1 = r ∨ p 1 = r + 1}

/-- Every exceptional obstacle column contains a geometric seed side.
This covers both seed--seed and first-path-tile--seed segments. -/
theorem exceptionalColumns_subset_seedSideColumns :
    exceptionalColumns S P ⊆ seedSideColumns S := by
  rintro c ⟨s, hs, r, hr⟩
  rcases hs with hs | hs
  · refine ⟨s.1, hs.2.1, ?_⟩
    rcases hr.2.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · refine ⟨s.2, hs.2.2, ?_⟩
    rcases hr.2.2 with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2

/-- Absence of seed sides on a column implies the repaired clearance
condition. No converse is asserted. -/
theorem not_exceptional_of_not_seedSideColumns {c : ℤ}
    (hc : c ∉ seedSideColumns S) :
    c ∉ exceptionalColumns S P := by
  intro h
  exact hc (exceptionalColumns_subset_seedSideColumns h)

/-- Every exceptional obstacle row contains a geometric seed side. -/
theorem exceptionalRows_subset_seedSideRows :
    exceptionalRows S P ⊆ seedSideRows S := by
  rintro r ⟨s, hs, c, hc⟩
  rcases hs with hs | hs
  · refine ⟨s.1, hs.2.1, ?_⟩
    rcases hc.2.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · refine ⟨s.2, hs.2.2, ?_⟩
    rcases hc.2.2 with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2

theorem not_exceptionalRow_of_not_seedSideRows {r : ℤ}
    (hr : r ∉ seedSideRows S) :
    r ∉ exceptionalRows S P := by
  intro h
  exact hr (exceptionalRows_subset_seedSideRows h)

/-! ## Vertical spans: uniqueness and existence -/

/-- The midpoint abscissa of a horizontal path bond is determined by its
glue column, regardless of its east/west orientation. -/
theorem spanRemark_mid_column {a : ℕ}
    (ha : a + 1 < P.nodes.length)
    (hh : pathPos P (a + 1) 1 = pathPos P a 1) :
    (glueMid P a).1 = 4 * glueColumn P a + 2 := by
  have hadj := adjacent_coords (pathPos_adjacent P ha)
  by_cases hle : pathPos P a 0 ≤ pathPos P (a + 1) 0
  · rw [glueColumn, min_eq_left hle]
    simp only [glueMid, scale4Midpoint]
    rcases hadj with ⟨hzero, hone⟩ | ⟨hzero, hone⟩ |
      ⟨hzero, hone⟩ | ⟨hzero, hone⟩ <;> omega
  · rw [glueColumn, min_eq_right (by omega)]
    simp only [glueMid, scale4Midpoint]
    rcases hadj with ⟨hzero, hone⟩ | ⟨hzero, hone⟩ |
      ⟨hzero, hone⟩ | ⟨hzero, hone⟩ <;> omega

/-- North-visible glues on the same glue column have the same index. -/
theorem spanRemark_north_column_eq {i j : ℕ}
    (hi : GlueVisible S P i north)
    (hj : GlueVisible S P j north)
    (hcol : (glueMid P i).1 = (glueMid P j).1) :
    i = j := by
  apply south_column_ne
    (flip_glueVisible_north hi) (flip_glueVisible_north hj)
  simpa only [glueMid, scale4Midpoint, flip_pathPos,
    Fin.isValue, ↓reduceIte] using hcol

/-- The full ordered pair defining a span on a fixed column is unique.
Uniqueness also holds on exceptional columns whenever a span exists. -/
theorem spanOnColumn_pair_eq {c : ℤ} {sn tn : ℕ × ℕ}
    (hs : SpanOnColumn S P sn.1 sn.2 c)
    (ht : SpanOnColumn S P tn.1 tn.2 c) :
    sn = tn := by
  have hcol : (glueMid P sn.1).1 = (glueMid P tn.1).1 := by
    rw [spanRemark_mid_column hs.1.1.1 hs.1.horizontal_s,
      spanRemark_mid_column ht.1.1.1 ht.1.horizontal_s,
      hs.2, ht.2]
  have hncol : (glueMid P sn.2).1 = (glueMid P tn.2).1 :=
    hs.1.2.2.symm.trans (hcol.trans ht.1.2.2)
  exact Prod.ext
    (south_column_ne hs.1.1 ht.1.1 hcol)
    (spanRemark_north_column_eq hs.1.2.1 ht.1.2.1 hncol)

/-- Remark after Definition 10, repaired: every path-crossed column
outside the seed/anchor exceptional set has exactly one span.

The crossing is a horizontal bond, not merely an arbitrary bond on
which the total function glueColumn happens to have value c. -/
theorem existsUnique_spanOnColumn_of_not_exceptional {c : ℤ}
    (hc : c ∉ exceptionalColumns S P)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1))
        c (pathPos P b 1)) :
    ∃! sn : ℕ × ℕ, SpanOnColumn S P sn.1 sn.2 c := by
  obtain ⟨s, hs, hscol⟩ := exists_south_visible_on_column hc hb
  obtain ⟨n, hn, hncol⟩ := exists_north_visible_on_column hc hb
  have hspan : SpanOnColumn S P s n c := by
    refine ⟨⟨hs, hn, ?_⟩, hscol⟩
    rw [spanRemark_mid_column hs.1 hs.horizontal,
      spanRemark_mid_column hn.1 hn.horizontal, hscol, hncol]
  refine ⟨(s, n), hspan, ?_⟩
  intro sn hsn
  exact spanOnColumn_pair_eq hsn hspan

/-- The paper's seed-free-column formulation follows through the
explicit seed-side-to-exceptional-column bridge. -/
theorem span_remark_of_no_seed_side {c : ℤ}
    (hc : c ∉ seedSideColumns S)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1))
        c (pathPos P b 1)) :
    ∃! sn : ℕ × ℕ, SpanOnColumn S P sn.1 sn.2 c :=
  existsUnique_spanOnColumn_of_not_exceptional
    (not_exceptional_of_not_seedSideColumns hc) hb

/-- The repaired remark, its seed-side bridge, and its exceptional-column
budget in one package. The budget counts obstacle columns, not all
seed-side columns. No absolute coordinate cutoff is asserted. -/
theorem span_remark (hP : ProduciblePath S P) :
    (exceptionalColumns S P).Finite ∧
      (exceptionalColumns S P).ncard ≤ S.seed.support.ncard ∧
      exceptionalColumns S P ⊆ seedSideColumns S ∧
      ∀ c, c ∉ exceptionalColumns S P →
        (∃ b, b + 1 < P.nodes.length ∧
          HorizontalAt (pathPos P b, pathPos P (b + 1))
            c (pathPos P b 1)) →
        ∃! sn : ℕ × ℕ, SpanOnColumn S P sn.1 sn.2 c := by
  obtain ⟨hfinite, hcard⟩ := exceptionalColumns_card hP
  exact ⟨hfinite, hcard, exceptionalColumns_subset_seedSideColumns,
    fun _ hc hb => existsUnique_spanOnColumn_of_not_exceptional hc hb⟩

/-! ## Horizontal spans via the existing quarter-turn transport -/

private theorem glueRow_eq_of_equal_midpoints {a b : ℕ}
    (ha : a + 1 < P.nodes.length) (hb : b + 1 < P.nodes.length)
    (hmid : (glueMid P a).2 = (glueMid P b).2) :
    glueRow P a = glueRow P b := by
  have hca := Geometry.Planar.Adjacent.coord_le (pathPos_adjacent P ha) 1
  have hcb := Geometry.Planar.Adjacent.coord_le (pathPos_adjacent P hb) 1
  simp only [glueMid, scale4Midpoint] at hmid
  unfold glueRow
  rcases le_total (pathPos P a 1) (pathPos P (a + 1) 1) with ha_le | ha_le <;>
    rcases le_total (pathPos P b 1) (pathPos P (b + 1) 1) with hb_le | hb_le
  · rw [min_eq_left ha_le, min_eq_left hb_le]
    omega
  · rw [min_eq_left ha_le, min_eq_right hb_le]
    omega
  · rw [min_eq_right ha_le, min_eq_left hb_le]
    omega
  · rw [min_eq_right ha_le, min_eq_right hb_le]
    omega

private theorem glueMid_fst_rot_eq_snd (a : ℕ) :
    (glueMid
      (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) a).1 =
      (glueMid P a).2 := by
  simp only [glueMid, scale4Midpoint, pathPos_sys, rot_pos_zero]

private theorem glueColumn_rot_eq_glueRow (a : ℕ) :
    glueColumn
      (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) a =
      glueRow P a := by
  simp only [glueColumn, glueRow, pathPos_sys, rot_pos_zero]

/-- The existing quarter turn sends the horizontal span (s,n) to the
vertical span (n,s). The endpoint swap is essential. -/
theorem horizontalSpanOnRow_iff_rot {s n : ℕ} {r : ℤ} :
    HorizontalSpanOnRow S P s n r ↔
      SpanOnColumn (rot.system S) (rot.path P) n s r := by
  constructor
  · rintro ⟨⟨hs, hn, hmid⟩, hrow⟩
    have hrows := glueRow_eq_of_equal_midpoints hs.1 hn.1 hmid
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa only [rot_dir_east] using (glueVisible_map rot hn)
    · simpa only [rot_dir_west] using (glueVisible_map rot hs)
    · rw [glueMid_fst_rot_eq_snd, glueMid_fst_rot_eq_snd]
      exact hmid.symm
    · rw [glueColumn_rot_eq_glueRow]
      exact hrows.symm.trans hrow
  · rintro ⟨⟨hn, hs, hmid⟩, hcol⟩
    have hs' : GlueVisible S P s west :=
      glueVisible_of_map rot (by rw [rot_dir_west]; exact hs)
    have hn' : GlueVisible S P n east :=
      glueVisible_of_map rot (by rw [rot_dir_east]; exact hn)
    rw [glueMid_fst_rot_eq_snd, glueMid_fst_rot_eq_snd] at hmid
    rw [glueColumn_rot_eq_glueRow] at hcol
    exact ⟨⟨hs', hn', hmid.symm⟩,
      (glueRow_eq_of_equal_midpoints hs'.1 hn'.1 hmid.symm).trans hcol⟩

/-- A horizontal span is unique whenever it exists, even on an
exceptional row. -/
theorem horizontalSpanOnRow_pair_eq {r : ℤ} {sn tn : ℕ × ℕ}
    (hs : HorizontalSpanOnRow S P sn.1 sn.2 r)
    (ht : HorizontalSpanOnRow S P tn.1 tn.2 r) : sn = tn := by
  have heq : (sn.2, sn.1) = (tn.2, tn.1) :=
    spanOnColumn_pair_eq (horizontalSpanOnRow_iff_rot.mp hs)
      (horizontalSpanOnRow_iff_rot.mp ht)
  exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)

/-- The repaired Remark on Definition 10, horizontal version. -/
theorem existsUnique_horizontalSpanOnRow_of_not_exceptional {r : ℤ}
    (hr : r ∉ exceptionalRows S P)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      VerticalAt (pathPos P b, pathPos P (b + 1)) r (pathPos P b 0)) :
    ∃! sn : ℕ × ℕ, HorizontalSpanOnRow S P sn.1 sn.2 r := by
  have hr' : r ∉ exceptionalColumns (rot.system S) (rot.path P) := by
    rwa [exceptionalColumns_rot]
  have hb' : ∃ b,
      b + 1 <
        (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw).nodes.length ∧
      HorizontalAt
        (pathPos (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw) b,
          pathPos (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw)
            (b + 1))
        r
        (pathPos (rot.path P : TypedPath 2 (rot.system S).glue.interactionLaw)
          b 1) := by
    obtain ⟨b, hblen, hv⟩ := hb
    refine ⟨b, by rw [length_sys]; exact hblen, ?_⟩
    simp only [VerticalAt] at hv
    simp only [HorizontalAt, pathPos_sys, rot_pos_zero, rot_pos_one]
    exact ⟨trivial, congrArg (fun z : ℤ => -z) hv.2.1, hv.2.2⟩
  obtain ⟨sn, hsn, _⟩ :=
    existsUnique_spanOnColumn_of_not_exceptional hr' hb'
  have hw : HorizontalSpanOnRow S P sn.2 sn.1 r :=
    horizontalSpanOnRow_iff_rot.mpr hsn
  exact ⟨(sn.2, sn.1), hw,
    fun tn htn => horizontalSpanOnRow_pair_eq htn hw⟩

/-- Horizontal version of the paper's seed-side qualification. -/
theorem horizontal_span_remark_of_no_seed_side {r : ℤ}
    (hr : r ∉ seedSideRows S)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      VerticalAt (pathPos P b, pathPos P (b + 1)) r (pathPos P b 0)) :
    ∃! sn : ℕ × ℕ, HorizontalSpanOnRow S P sn.1 sn.2 r :=
  existsUnique_horizontalSpanOnRow_of_not_exceptional
    (not_exceptionalRow_of_not_seedSideRows hr) hb

/-- Horizontal remark with its existing exceptional-row budget and
explicit seed-side bridge. -/
theorem horizontal_span_remark (hP : ProduciblePath S P) :
    (exceptionalRows S P).Finite ∧
      (exceptionalRows S P).ncard ≤ S.seed.support.ncard ∧
      exceptionalRows S P ⊆ seedSideRows S ∧
      ∀ r, r ∉ exceptionalRows S P →
        (∃ b, b + 1 < P.nodes.length ∧
          VerticalAt (pathPos P b, pathPos P (b + 1))
            r (pathPos P b 0)) →
        ∃! sn : ℕ × ℕ, HorizontalSpanOnRow S P sn.1 sn.2 r := by
  obtain ⟨hfinite, hcard⟩ := exceptionalRows_card hP
  exact ⟨hfinite, hcard, exceptionalRows_subset_seedSideRows,
    fun _ hr hb => existsUnique_horizontalSpanOnRow_of_not_exceptional hr hb⟩

/-! ## Directed systems and the introduction's footnote -/

/-- A directed system has exactly one seed-producible terminal assembly.
The terminal assembly may be finite or infinite. Equality is equality
of anchored states, not equality up to translation. -/
def IsDirected (S : System 2 Label) : Prop :=
  ∃! terminal : S.State, S.Producible terminal ∧ S.Terminal terminal

/-- Every producible assembly of a directed system produces its unique
producible terminal assembly. The production may be finite or omega. -/
theorem produces_terminal_of_directed
    (S : System 2 Label) (hS : IsDirected S)
    {α terminal : S.State}
    (hα : S.Producible α)
    (hterminal : S.Producible terminal)
    (hterminalEnd : S.Terminal terminal) :
    S.Produces α terminal := by
  obtain ⟨uniqueTerminal, _, hunique⟩ := hS
  obtain ⟨β, hαβ, hβterminal⟩ := S.exists_terminalExtension α
  have hβ : S.Producible β :=
    System.Produces.trans S hα hαβ
  have hsame : β = terminal :=
    (hunique β ⟨hβ, hβterminal⟩).trans
      (hunique terminal ⟨hterminal, hterminalEnd⟩).symm
  exact hsame ▸ hαβ

/-- MRW20, footnote to mrw. 139–145: a producible path in a directed
temperature-one system is not fragile. Both the path assembly and any
conflicting producible assembly extend to the same terminal assembly. -/
theorem not_fragilePath_of_directed
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    (hS : IsDirected S)
    (P : TypedPath 2 S.glue.interactionLaw)
    (hP : ProduciblePath S P) :
    ¬ FragilePath S P := by
  rintro ⟨β, hβ, z, hz, t, ht, hne⟩
  obtain ⟨terminal, hterminal, _⟩ := id hS
  obtain ⟨α, hα, hon, _⟩ := producible_produces S htemperature hP
  have hαterminal : S.Produces α terminal :=
    produces_terminal_of_directed S hS
      (System.FiniteProduces.toProduces S hα)
      hterminal.1 hterminal.2
  have hβterminal : S.Produces β terminal :=
    produces_terminal_of_directed S hS
      (System.FiniteProduces.toProduces S hβ)
      hterminal.1 hterminal.2
  have hterminalTile : terminal.1 z.1 = some t :=
    System.Produces.isSubconfiguration S hβterminal z.1 t ht
  have hterminalPath : terminal.1 z.1 = some z.2 :=
    System.Produces.isSubconfiguration S hαterminal z.1 z.2 (hon z hz)
  exact hne (Configuration.value_unique hterminalTile hterminalPath)

/-- MRW20 Theorem 1.1 for a directed temperature-one system:
every sufficiently large finite producible path is pumpable. -/
theorem theorem_1_1_finite_directed
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    (hS : IsDirected S)
    (P : TypedPath 2 S.glue.interactionLaw)
    (hP : ProduciblePath S P)
    (hlarge :
      ExtentAtLeast P.nodes 0
          (theorem11Bound S.tileSet.card S.seed.support.ncard) ∨
        ExtentAtLeast P.nodes 1
          (theorem11Bound S.tileSet.card S.seed.support.ncard)) :
    Pumpable S P := by
  rcases theorem_1_1_finite S htemperature P hP
    (hlarge.imp (fun h => ExtentAtLeast.mono h (by omega))
      (fun h => ExtentAtLeast.mono h (by omega))) with
    hpumpable | hfragile
  · exact hpumpable
  · exact (not_fragilePath_of_directed S htemperature hS P hP hfragile).elim

/-! ## Concrete MRW20-S07 counting counterexample -/

namespace SpanRemarkExample

open ATAM.Transport2D.Example (planeSystem seedRaw_support)

/-- The one seed tile at (0,0) has side ports on columns -1 and 0. -/
theorem singleton_seed_side_columns :
    seedSideColumns planeSystem = ({(-1 : ℤ), 0} : Set ℤ) := by
  have hseed : planeSystem.seed.support = {ATAM.Transport2D.Example.pt2 0 0} := seedRaw_support
  ext c
  simp only [seedSideColumns, Set.mem_setOf_eq, hseed,
    Set.mem_singleton_iff, exists_eq_left, Set.mem_insert_iff]
  change (0 = c ∨ 0 = c + 1) ↔ c = -1 ∨ c = 0
  omega

/-- Counting all seed-side columns by the number of seed tiles fails
already for the existing one-tile seed of the temperature-one plane system. -/
theorem singleton_seed_column_count :
    (seedSideColumns planeSystem).ncard = 2 ∧
      planeSystem.seed.support.ncard = 1 ∧
      ¬ (seedSideColumns planeSystem).ncard ≤
        planeSystem.seed.support.ncard := by
  have hcols : (seedSideColumns planeSystem).ncard = 2 := by
    rw [singleton_seed_side_columns]
    exact Set.ncard_pair (by norm_num)
  have hseed : planeSystem.seed.support.ncard = 1 := by
    rw [show planeSystem.seed.support = {ATAM.Transport2D.Example.pt2 0 0} from seedRaw_support]
    exact Set.ncard_singleton _
  rw [hcols, hseed]
  norm_num

end SpanRemarkExample

end MRW20
end Tile
