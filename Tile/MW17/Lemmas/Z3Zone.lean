/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.TNPrefix
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Z3: every tile of a producible simulator assembly lies in the simulation zone

`MW17.zone_of_producible` (statement verbatim from `Theorems/Z3_Zone.lean`).  Proof: the block
`b = blockIndex m p` of an occupied cell is occupied; clean mapping puts `b` at the origin or
within one face of a represented target cell `q`; the represented image is `T_N`-producible, so
`q = lpos N n` lies on the flipped L; the blocks within one face of the L lie in the block
version of `A ∪ B ∪ C`, and Euclidean division turns block bounds into cell bounds.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

namespace Z3

theorem cell_lo_hi (s x : ℤ) (hs : 0 < s) : s * (x / s) ≤ x ∧ x ≤ s * (x / s) + s - 1 := by
  have h1 := Int.mul_ediv_add_emod x s
  have h2 := Int.emod_nonneg x (ne_of_gt hs)
  have h3 := Int.emod_lt_of_pos x hs
  constructor <;> linarith

/-- Block version of the zone `A ∪ B ∪ C`. -/
def BlockOK (N : ℕ) (b : Pos) : Prop :=
  (0 ≤ b 0 ∧ b 0 ≤ (N : ℤ) + 1 ∧ -1 ≤ b 1 ∧ b 1 ≤ 1) ∨ (b 0 = -1 ∧ b 1 = 0) ∨
    ((N : ℤ) ≤ b 0 ∧ b 0 ≤ (N : ℤ) + 2 ∧ 0 ≤ b 1)

theorem zone_of_block (m : ℕ+) (N : ℕ) (p : Pos)
    (hb : BlockOK N (fun i => p i / ((m : ℕ) : ℤ))) : p ∈ simulationZone m N := by
  have hs : (0 : ℤ) < ((m : ℕ) : ℤ) := by exact_mod_cast m.pos
  obtain ⟨l0, u0⟩ := cell_lo_hi ((m : ℕ) : ℤ) (p 0) hs
  obtain ⟨l1, u1⟩ := cell_lo_hi ((m : ℕ) : ℤ) (p 1) hs
  simp only [BlockOK] at hb
  simp only [simulationZone, Set.mem_setOf_eq]
  generalize p 0 / ((m : ℕ) : ℤ) = b0 at hb l0 u0
  generalize p 1 / ((m : ℕ) : ℤ) = b1 at hb l1 u1
  rcases hb with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have k1 := mul_le_mul_of_nonneg_left h1 hs.le
    have k2 := mul_le_mul_of_nonneg_left h2 hs.le
    have k3 := mul_le_mul_of_nonneg_left h3 hs.le
    have k4 := mul_le_mul_of_nonneg_left h4 hs.le
    left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · subst h1 h2
    right; left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · have k1 := mul_le_mul_of_nonneg_left h1 hs.le
    have k2 := mul_le_mul_of_nonneg_left h2 hs.le
    have k3 := mul_le_mul_of_nonneg_left h3 hs.le
    right; right
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem blockOK_of_near (N : ℕ) (b q : Pos)
    (hq : (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨ (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1))
    (hnear : WithinOneFace b q) : BlockOK N b := by
  unfold BlockOK
  rcases hnear with rfl | ⟨e, he⟩
  · omega
  · have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp only [Position.translate_apply] at h0 h1
    rcases dir_cases e with rfl | rfl | rfl | rfl <;>
      simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
        north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

end Z3

open Z3 in
/-- **Z3 / Z4** (PLAN §3 rows Z2-Z3; F r01 §3.3 Z3-Z4; MW17 Figure 4.1, L1790-1794): under the
fixed-target setup every tile of every producible simulator assembly lies in the physical
zone `A ∪ B ∪ C`. -/
theorem zone_of_producible.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α) (p : Pos) (hp : p ∈ α.1.support) :
    p ∈ simulationZone m N := by
  have hocc : OccupiedBlock m α.1 (blockIndex m p) :=
    (occupiedBlock_iff_exists_physical α.1 (blockIndex m p)).2
      ⟨p, (mem_cells_iff m (blockIndex m p) p).2 rfl, hp⟩
  apply zone_of_block m N p
  change BlockOK N (blockIndex m p)
  rcases hEP.clean α hα with horigin | hreg
  · rw [horigin _ hocc]
    have h0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
    have h1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
    unfold BlockOK
    omega
  · obtain ⟨q, hqsupp, hnear⟩ := hreg _ hocc
    obtain ⟨τ, hτ, hτeq⟩ := hEP.image_sound hα
    have hτq : τ.1 q ≠ none := by rw [hτeq]; exact hqsupp
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hτq
    obtain ⟨n, hn, -, -⟩ := FlippedL.tinv_of_producible N hτ q t ht
    have hqL : (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨ (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1) := by
      rw [hn]
      rcases FlippedL.lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
    exact blockOK_of_near N _ q hqL hnear

end MW17
