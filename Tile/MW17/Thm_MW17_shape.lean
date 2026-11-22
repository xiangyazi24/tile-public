/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_shape
import Tile.MW17.Lemmas.M2Core
import Tile.MW17.Lemmas.Term
import Tile.MW17.Lemmas.Z3Zone
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.Thm61Core
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# MW17 Theorem 6.1, shape forms (statements; frozen, the frozen statement list, reading C
section 5.1)
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- A represented singleton finite seed forces the empty local content to be
undefined. This is used for T in the clean/fuzz-permitting form. -/
theorem emptyUndefined_of_seedShape
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hseed : SeedShapeMatches S N m R) :
    R.EmptyUndefined := by
  classical
  haveI : Infinite (Geometry.Position 2) :=
    Infinite.of_injective (fun z : ℤ => (fun _ => z : Fin 2 → ℤ))
      (fun a b h => congrFun h 0)
  refine R.emptyUndefined_of_finite_supports (SliceEmbedding.sameDimension 2) S.seed
    S.seed_finite ?_
  rw [hseed]
  exact (FlippedL.system.{u} N).seed_finite

/-- Reading A adapter: a decoder defined on every nonempty same-dimensional
block makes every raw source configuration map cleanly with displacement zero. -/
theorem mapsCleanly_of_nonemptyDecodes
    {Label : Type v} [DecidableEq Label]
    {N : ℕ} {m : ℕ+}
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hdecode : NonemptyDecodes R)
    (a : Raw Label) :
    R.MapsCleanly (SliceEmbedding.sameDimension 2) a := by
  right
  intro p hp
  obtain ⟨t, ht⟩ := hdecode _ hp
  refine ⟨p, ?_, WithinOneFace.refl p⟩
  change R.represented (SliceEmbedding.sameDimension 2) a p ≠ none
  simp [Representation.represented, ht]

/-- Reading B adapter: terminal-support equality, represented-seed equality,
seed cleanliness, and terminal cleanliness derive exactly Z, Seed, and T.
Adjacent fuzz remains permitted. -/
theorem shapeFacts_of_clean_terminal_shapes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ShapeFacts S N m := by
  classical
  have hempty := emptyUndefined_of_seedShape S N m R hseed
  have hms : (0 : ℤ) < ((m : ℕ) : ℤ) := by exact_mod_cast m.pos
  refine ⟨?_, ?_, ?_⟩
  · -- Z
    intro a ha p hp
    obtain ⟨β, hαβ, hterm⟩ := S.exists_terminalExtension a
    have hβ : S.Producible β := System.Produces.trans S ha hαβ
    have hsub : Configuration.IsSubconfiguration a.1 β.1 :=
      System.Produces.isSubconfiguration S hαβ
    have hpβ : p ∈ β.1.support := hsub.support_mono hp
    have hocc : OccupiedBlock m β.1 (blockIndex m p) :=
      (occupiedBlock_iff_exists_physical β.1 (blockIndex m p)).2
        ⟨p, (mem_cells_iff m (blockIndex m p) p).2 rfl, hpβ⟩
    apply Z3.zone_of_block m N p
    change Z3.BlockOK N (blockIndex m p)
    have hmem : (R.represented (SliceEmbedding.sameDimension 2) β.1).support ∈
        RepresentedTerminalShapes S N m R := ⟨β, hβ, hterm, rfl⟩
    rw [hshapes] at hmem
    obtain ⟨b, hb, -, hbsupp⟩ := hmem
    rcases hterminalClean β hβ hterm with horigin | hreg
    · rw [horigin _ hocc]
      have h0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
      have h1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
      unfold Z3.BlockOK
      omega
    · obtain ⟨q, hqsupp, hnear⟩ := hreg _ hocc
      rw [← hbsupp] at hqsupp
      have hτq : b.1 q ≠ none := hqsupp
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hτq
      obtain ⟨n, hn, -, -⟩ := FlippedL.tinv_of_producible N hb q t ht
      have hqL : (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨
          (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1) := by
        rw [hn]
        rcases FlippedL.lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
      exact Z3.blockOK_of_near N _ q hqL hnear
  · -- Seed cage
    intro p hp
    have hpn : S.seed p ≠ none := hp
    have hocc : OccupiedBlock m S.seed (blockIndex m p) :=
      (occupiedBlock_iff_exists_physical S.seed (blockIndex m p)).2
        ⟨p, (mem_cells_iff m (blockIndex m p) p).2 rfl, hp⟩
    obtain ⟨l0, u0⟩ := Z3.cell_lo_hi ((m : ℕ) : ℤ) (p 0) hms
    obtain ⟨l1, u1⟩ := Z3.cell_lo_hi ((m : ℕ) : ℤ) (p 1) hms
    have key : (-1 ≤ p 0 / ((m : ℕ) : ℤ) ∧ p 0 / ((m : ℕ) : ℤ) ≤ 1 ∧
        -1 ≤ p 1 / ((m : ℕ) : ℤ) ∧ p 1 / ((m : ℕ) : ℤ) ≤ 1) →
        -(m : ℤ) ≤ p 0 ∧ p 0 < 2 * (m : ℤ) ∧ -(m : ℤ) ≤ p 1 ∧ p 1 < 2 * (m : ℤ) := by
      intro ⟨h1, h2, h3, h4⟩
      generalize p 0 / ((m : ℕ) : ℤ) = b0 at h1 h2 l0 u0
      generalize p 1 / ((m : ℕ) : ℤ) = b1 at h3 h4 l1 u1
      have k1 := mul_le_mul_of_nonneg_left h1 hms.le
      have k2 := mul_le_mul_of_nonneg_left h2 hms.le
      have k3 := mul_le_mul_of_nonneg_left h3 hms.le
      have k4 := mul_le_mul_of_nonneg_left h4 hms.le
      have e : ((m : ℕ+) : ℤ) = ((m : ℕ) : ℤ) := rfl
      rw [e]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    apply key
    have e0 : blockIndex m p 0 = p 0 / ((m : ℕ) : ℤ) := rfl
    have e1 : blockIndex m p 1 = p 1 / ((m : ℕ) : ℤ) := rfl
    rcases hseedClean with horigin | hreg
    · have hb := horigin _ hocc
      have h0 : p 0 / ((m : ℕ) : ℤ) = 0 := congrFun hb 0
      have h1 : p 1 / ((m : ℕ) : ℤ) = 0 := congrFun hb 1
      omega
    · obtain ⟨q, hqsupp, hnear⟩ := hreg _ hocc
      rw [hseed] at hqsupp
      have hq0 : q = Geometry.Position.origin := by
        by_contra hne
        apply hqsupp
        rw [FlippedL.seed, System.SingletonRoot.raw_of_ne _ hne]
      subst hq0
      rcases hnear with he | ⟨e, he⟩
      · have h0 := congrFun he 0
        have h1 := congrFun he 1
        have o0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
        have o1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
        simp only [SliceEmbedding.sameDimension_embed] at h0 h1
        omega
      · have h0 := congrFun he 0
        have h1 := congrFun he 1
        have o0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
        have o1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
        simp only [SliceEmbedding.sameDimension_embed, Position.translate_apply] at h0 h1
        rcases dir_cases e with rfl | rfl | rfl | rfl <;>
          simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
            north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega
  · -- T
    intro a ha hterm
    have hmem : (R.represented (SliceEmbedding.sameDimension 2) a.1).support ∈
        RepresentedTerminalShapes S N m R := ⟨a, ha, hterm, rfl⟩
    rw [hshapes] at hmem
    obtain ⟨b, hb, hbterm, hbsupp⟩ := hmem
    have hfull := FlippedL.terminal_full_all N hb hbterm (N + 11)
    have hq : FlippedL.lpos N (N + 11) = ![(N : ℤ) + 1, 10] := by
      apply pos_ext
      · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, b, _⟩
        · omega
        · rw [b]
          rfl
      · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, _, c⟩
        · omega
        · rw [c, vec2_one]
          push_cast
          ring
    have hmemsupp : (![(N : ℤ) + 1, 10] : Pos) ∈
        (R.represented (SliceEmbedding.sameDimension 2) a.1).support := by
      rw [← hbsupp, ← hq]
      exact hfull
    have hdec : R.decode (extract m a.1 ![(N : ℤ) + 1, 10]) ≠ none := hmemsupp
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock
      (show ¬ OccupiedBlock m a.1 ![(N : ℤ) + 1, 10] from h), hempty] at hdec
    exact hdec rfl

/-- Reading A adapter: global no-erasure plus the two support equalities derives
Z, Seed, and T. This gives a smaller physical zone than required and zero fuzz. -/
theorem shapeFacts_of_nonempty_decodes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hdecode : NonemptyDecodes R) :
    ShapeFacts S N m :=
  shapeFacts_of_clean_terminal_shapes S htemp N m R hshapes hseed
    (mapsCleanly_of_nonemptyDecodes R hdecode S.seed)
    (fun a _ _ => mapsCleanly_of_nonemptyDecodes R hdecode a.1)

/-- Repaired shape form of MW17 Theorem 6.1, preferred adjudicated statement.

Source: printed Theorem 6.1 and its opening clean-map proof language.
Reading followed: B for the weaker clean/fuzz-permitting interface.
The theorem allows Definition-2.1 adjacent fuzz but explicitly controls the seed
and every producible terminal source assembly. -/
theorem not_equivalentTerminalShapes_of_seed_terminal_clean_wide
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ¬ EquivalentTerminalShapes S N m R := fun hshapes =>
  MW17.Final.shapeFacts_false_of_wide_threshold S htemp N hN m
    (shapeFacts_of_clean_terminal_shapes S htemp N m R hshapes hseed hseedClean hterminalClean)

/-- Stronger no-erasure corollary of the repaired shape theorem.

Source: Section 7 footnote 35's chosen occupancy decoder.
Reading followed: A. This is the direct application interface for the Section 7
construction, but it is not imposed on general representations. -/
theorem not_equivalentTerminalShapes_of_nonemptyDecodes_wide
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hdecode : NonemptyDecodes R)
    (hseed : SeedShapeMatches S N m R) :
    ¬ EquivalentTerminalShapes S N m R := fun hshapes =>
  MW17.Final.shapeFacts_false_of_wide_threshold S htemp N hN m
    (shapeFacts_of_nonempty_decodes S htemp N m R hshapes hseed hdecode)

end MW17
