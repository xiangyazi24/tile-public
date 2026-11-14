/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_shape
import Tile.MW17.Lemmas.Term
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part E3: the constant-occupancy decoder and the shape comparison

For any system whose terminal producible states occupy exactly the macroblocks of the flipped L
`FlippedL.shape N`, the constant-occupancy decoder gives `EquivalentTerminalShapes`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

theorem lpos_mem_shape' (N n : ℕ) : FlippedL.lpos N n ∈ FlippedL.shape N := by
  change
    ((FlippedL.lpos N n) 1 = 0 ∧ 0 ≤ (FlippedL.lpos N n) 0 ∧ (FlippedL.lpos N n) 0 ≤ (N : ℤ) + 1) ∨
    ((FlippedL.lpos N n) 0 = (N : ℤ) + 1 ∧ 0 ≤ (FlippedL.lpos N n) 1)
  rcases FlippedL.lpos_coords N n with ⟨hn, hx, hy⟩ | ⟨hn, hx, hy⟩
  · exact Or.inl ⟨hy, by omega, by omega⟩
  · exact Or.inr ⟨hx, by omega⟩

theorem exists_lpos_of_mem_shape' (N : ℕ) {p : Pos} (hp : p ∈ FlippedL.shape N) :
    ∃ n : ℕ, p = FlippedL.lpos N n := by
  change (p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ (N : ℤ) + 1) ∨ (p 0 = (N : ℤ) + 1 ∧ 0 ≤ p 1) at hp
  rcases hp with ⟨hy, hx0, hxN⟩ | ⟨hx, hy0⟩
  · let n : ℕ := Int.toNat (p 0)
    have hnCast : (n : ℤ) = p 0 := by
      dsimp [n]
      exact Int.toNat_of_nonneg hx0
    have hnLe : n ≤ N + 1 := by
      exact_mod_cast (show (n : ℤ) ≤ (N : ℤ) + 1 by omega)
    refine ⟨n, FlippedL.eq_lpos_of N (Or.inl ⟨hnLe, ?_, hy⟩)⟩
    exact hnCast.symm
  · by_cases hyZero : p 1 = 0
    · refine ⟨N + 1, FlippedL.eq_lpos_of N (Or.inl ⟨by omega, ?_, hyZero⟩)⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hx
    · let y : ℕ := Int.toNat (p 1)
      have hyCast : (y : ℤ) = p 1 := by
        dsimp [y]
        exact Int.toNat_of_nonneg hy0
      have hyPos : 0 < y := by omega
      let n : ℕ := N + 1 + y
      refine ⟨n, FlippedL.eq_lpos_of N (Or.inr ⟨?_, hx, ?_⟩)⟩
      · dsimp [n]
        omega
      · dsimp [n]
        push_cast
        omega

theorem target_terminal_support (N : ℕ) {τ : (FlippedL.system.{u} N).State}
    (hτ : (FlippedL.system.{u} N).Producible τ) (hterm : (FlippedL.system.{u} N).Terminal τ) :
    τ.1.support = FlippedL.shape N := by
  apply Set.ext
  intro p
  constructor
  · intro hp
    change τ.1 p ≠ none at hp
    obtain ⟨tile, htile⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨n, hpEq, _, _⟩ := FlippedL.tinv_of_producible N hτ p tile htile
    rw [hpEq]
    exact lpos_mem_shape' N n
  · intro hp
    obtain ⟨n, hpEq⟩ := exists_lpos_of_mem_shape' N hp
    change τ.1 p ≠ none
    rw [hpEq]
    exact FlippedL.terminal_full_all N hτ hterm n

theorem targetShapes_eq (N : ℕ) : TargetTerminalShapes.{u} N = {FlippedL.shape N} := by
  ext D
  simp only [TargetTerminalShapes, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, hbt, rfl⟩
    exact target_terminal_support N hb hbt
  · rintro rfl
    obtain ⟨b, hb, hbt⟩ := (FlippedL.system.{u} N).exists_terminalExtension
      (FlippedL.system.{u} N).seedState
    exact ⟨b, hb, hbt, target_terminal_support N hb hbt⟩

open Classical in
/-- The footnote-35 decoder: nonempty content decodes to a fixed target tile. -/
noncomputable def constDecoder (m : ℕ+) (A B : Type*) (target : B) :
    Representation 2 2 m A B where
  decode c := if c.support.Nonempty then some target else none
  valid := by
    intro small large target' hsub h
    by_cases hs : small.support.Nonempty
    · have hl : large.support.Nonempty :=
        hs.mono (Configuration.IsSubconfiguration.support_mono hsub)
      rw [if_pos hs] at h
      rw [if_pos hl]
      exact h
    · rw [if_neg hs] at h
      exact absurd h (by simp)

theorem constDecoder_decode_of_nonempty {m : ℕ+} {A B : Type*} (target : B)
    {c : Content 2 m A} (h : c.support.Nonempty) : (constDecoder m A B target).decode c = some target := by
  classical
  unfold constDecoder
  simp only
  rw [if_pos h]

theorem constDecoder_spec (m : ℕ+) (A B : Type*) (target : B) :
    ConstantOccupancyDecoder (constDecoder m A B target) target := by
  refine ⟨?_, fun c hc => constDecoder_decode_of_nonempty target hc⟩
  unfold Representation.EmptyUndefined constDecoder
  simp only
  rw [if_neg]
  rintro ⟨x, hx⟩
  exact hx rfl

theorem mem_represented_const (m : ℕ+) (A B : Type*) (target : B)
    (a : Configuration (Geometry.Position 2) A) (q : Pos) :
    q ∈ ((constDecoder m A B target).represented (SliceEmbedding.sameDimension 2) a).support ↔
      OccupiedBlock m a q := by
  rw [Representation.mem_represented_support_iff]
  simp only [SliceEmbedding.sameDimension_embed]
  constructor
  · rintro ⟨t, ht⟩
    by_contra hne
    have : (constDecoder m A B target).decode (extract m a q) = none := by
      classical
      unfold constDecoder
      simp only
      exact if_neg hne
    rw [this] at ht
    exact absurd ht (by simp)
  · intro h
    exact ⟨target, constDecoder_decode_of_nonempty target h⟩

theorem seedShape_of {L : Type v} [DecidableEq L] (S' : System 2 L) (N : ℕ) (m : ℕ+)
    (hocc : ∀ q, OccupiedBlock m S'.seed q ↔ q = Position.origin) :
    SeedShapeMatches.{u} S' N m
      (constDecoder m (TTy L) (TTy (FlippedL.Label.{u} N)) (FlippedL.seedTile.{u} N)) := by
  unfold SeedShapeMatches
  have : (FlippedL.seed.{u} N).support = {Position.origin} := by
    unfold FlippedL.seed
    exact System.SingletonRoot.raw_support _ _
  rw [this]
  ext q
  rw [mem_represented_const, hocc]
  simp

theorem equivShapes_of {L : Type v} [DecidableEq L] (S' : System 2 L) (N : ℕ) (m : ℕ+)
    (hocc : ∀ a : S'.State, S'.Producible a → S'.Terminal a →
      ∀ q, OccupiedBlock m a.1 q ↔ q ∈ FlippedL.shape N) :
    EquivalentTerminalShapes.{u} S' N m
      (constDecoder m (TTy L) (TTy (FlippedL.Label.{u} N)) (FlippedL.seedTile.{u} N)) := by
  unfold EquivalentTerminalShapes
  rw [targetShapes_eq]
  ext D
  simp only [RepresentedTerminalShapes, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, hp, ht, rfl⟩
    ext q
    rw [mem_represented_const, hocc a hp ht q]
  · rintro rfl
    obtain ⟨b, hb, hbt⟩ := S'.exists_terminalExtension S'.seedState
    refine ⟨b, hb, hbt, ?_⟩
    ext q
    rw [mem_represented_const, hocc b hb hbt q]

end Sec7

end MW17
