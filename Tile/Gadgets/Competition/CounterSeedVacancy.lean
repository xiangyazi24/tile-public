/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Seed.Vacancy

/-!
# Row-zero counter routes against the canonical seed

The seed does not obstruct a cycle reading its actual bits. An arbitrary input
word can instead send a reader into a seeded bump. The exact collision set
below also specifies the largest vacant sub-route for an arbitrary input word.
These are geometric vacancy results, not an attachment or execution theorem.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.CounterSeedVacancy

open Tile.ATAM
open Tile.Gadgets.CounterProbe
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.GeneratedRow
open Tile.Gadgets.CounterProbe.EowComposition
open Tile.Gadgets.CounterProbe.Seed

/-- Within an ordinary column's hub-plane window the only possible seed
obstacle is its own bump. This follows from the exact seed site families. -/
theorem vacant_reader_except_bump (L : Layout.Data) {i : ℕ} (hi : i < L.width)
    {q : Tile.Geometry.Position 3} (hy : q 1 = 0)
    (hx0 : columnBase i ≤ q 0) (hx1 : q 0 ≤ columnBase i + 3)
    (hne : Frame.frameEmbed L q ≠ bumpCell L i) :
    Configuration.Vacant (rawSeed L) (Frame.frameEmbed L q) := by
  simp only [columnBase] at hx0 hx1
  refine vacant_frameEmbed ?_
  intro s hs hq
  have e0 := congrFun hq 0
  have e1 := congrFun hq 1
  cases s with
  | start => simp only [localPos, Layout.pt_zero] at e0; omega
  | capWest => simp only [localPos, Layout.pt_one] at e1; omega
  | lane j => simp only [localPos, Layout.pt_one] at e1; omega
  | connector j => simp only [localPos, Layout.pt_one] at e1; omega
  | bump j =>
      simp only [localPos, Layout.pt_zero, columnBase] at e0
      have hji : j = i := by omega
      subst j
      apply hne
      exact congrArg (Frame.frameEmbed L) hq.symm
  | turn s => simp only [localPos, Layout.pt_one] at e1; omega
  | elbow s => simp only [localPos, Layout.pt_one] at e1; omega
  | blocker s =>
      simp only [localPos, Layout.pt_zero, columnBase] at e0
      omega

/-- Every ordinary column cell other than its seeded bump is vacant, even
when the proposed input bit disagrees with the seed. -/
theorem vacant_column_except_bump (L : Layout.Data) {i : ℕ} (hi : i < L.width)
    (bI bO : Bool) (k : Fin 26)
    (hne : Frame.frameEmbed L (Incidence.columnCell i 0 bI bO k) ≠ bumpCell L i) :
    Configuration.Vacant (rawSeed L)
      (Frame.frameEmbed L (Incidence.columnCell i 0 bI bO k)) := by
  have hm := Incidence.columnCell_mem i 0 bI bO k
  have hy := columnPath_y_bounds i 0 bI bO hm
  have hx := columnPath_x_bounds i 0 bI bO hm
  simp only [sweepPlane, Nat.cast_zero, mul_zero, zero_sub] at hy
  by_cases hp : Incidence.columnCell i 0 bI bO k 1 = 0
  · exact vacant_reader_except_bump L hi hp hx.1 hx.2 hne
  · apply vacant_of_inwardDepth_pos
    rw [Frame.inwardDepth_frameEmbed]
    omega

/-- The whole cycle is vacant when each ordinary column reads the actual
seed bit. Output bits remain arbitrary: their cells are strictly inward. -/
theorem vacant_cycle_zero (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (hbits : ∀ i, i < L.width → bIn i = bit L i)
    {p : Tile.Geometry.Position 3} (hp : p ∈ Frame.placedCycle L 0 bIn bOut) :
    Configuration.Vacant (rawSeed L) p := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rcases (mem_rowCycle_iff L.width 0 bIn bOut).mp hq with hr | he
  · obtain ⟨i, hi, k, rfl⟩ := (mem_generatedRow_iff 0 bIn bOut L.width q).mp hr
    rw [hbits i hi]
    exact vacant_columnCell L hi (bOut i) k
  · exact vacant_eowRoute L (mem_eowRoute_of_mem_tail he)

/-- A wrong input bit puts phase one exactly on the seed's occupied bump. -/
theorem mismatched_bump_mem_cycle (L : Layout.Data) (bIn bOut : ℕ → Bool)
    {i : ℕ} (hi : i < L.width) (hbit : bIn i ≠ bit L i) :
    bumpCell L i ∈ Frame.placedCycle L 0 bIn bOut := by
  have heq : Frame.frameEmbed L (Incidence.columnCell i 0 (bIn i) (bOut i) 1) =
      bumpCell L i := by
    rw [Incidence.columnCell_one]
    unfold probeCell bumpCell
    have hs : -signOf (bIn i) = signOf (bit L i) := by
      cases hb : bIn i <;> cases hs : bit L i <;> simp_all [signOf]
    simp only [sweepPlane, Nat.cast_zero, mul_zero, hs]
  rw [← heq]
  apply List.mem_map.mpr
  refine ⟨_, (mem_rowCycle_iff L.width 0 bIn bOut).mpr (Or.inl ?_), rfl⟩
  exact columnCell_mem_generatedRow 0 bIn bOut hi 1

/-- Exact collision classification: only bumps whose input bit is wrong.
No backbone, guard, launch control, or sentinel blocker lies on the cycle. -/
theorem cycle_zero_collision_iff (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (p : Tile.Geometry.Position 3) :
    (p ∈ Frame.placedCycle L 0 bIn bOut ∧ ¬ Configuration.Vacant (rawSeed L) p) ↔
      ∃ i, i < L.width ∧ bIn i ≠ bit L i ∧ p = bumpCell L i := by
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rcases (mem_rowCycle_iff L.width 0 bIn bOut).mp hq with hr | he
    · obtain ⟨i, hi, k, rfl⟩ := (mem_generatedRow_iff 0 bIn bOut L.width q).mp hr
      have hb : bIn i ≠ bit L i := by
        intro hb
        apply hn
        rw [hb]
        exact vacant_columnCell L hi (bOut i) k
      refine ⟨i, hi, hb, ?_⟩
      by_contra hne
      exact hn (vacant_column_except_bump L hi (bIn i) (bOut i) k hne)
    · exact (hn (vacant_eowRoute L (mem_eowRoute_of_mem_tail he))).elim
  · rintro ⟨i, hi, hb, rfl⟩
    refine ⟨mismatched_bump_mem_cycle L bIn bOut hi hb, ?_⟩
    change rawSeed L (bumpCell L i) ≠ none
    rw [occupied_bumpCell L hi]
    exact Option.some_ne_none _

/-- The missing input agreement is necessary as well as sufficient. -/
theorem cycle_zero_vacant_iff (L : Layout.Data) (bIn bOut : ℕ → Bool) :
    (∀ p ∈ Frame.placedCycle L 0 bIn bOut, Configuration.Vacant (rawSeed L) p) ↔
      ∀ i, i < L.width → bIn i = bit L i := by
  constructor
  · intro hv i hi
    by_contra hb
    have hc := (cycle_zero_collision_iff L bIn bOut (bumpCell L i)).mpr
      ⟨i, hi, hb, rfl⟩
    exact hc.2 (hv _ hc.1)
  · intro hb p hp
    exact vacant_cycle_zero L bIn bOut hb hp

/-- A checked counterexample for every layout: flip every input bit. The
layout's positive width supplies an occupied phase-one witness at column zero. -/
theorem flipped_input_not_vacant (L : Layout.Data) (bOut : ℕ → Bool) :
    ¬ ∀ p ∈ Frame.placedCycle L 0 (fun i => !(bit L i)) bOut,
      Configuration.Vacant (rawSeed L) p := by
  rw [cycle_zero_vacant_iff]
  intro h
  have h0 := h 0 (by have := L.one_le_width; omega)
  cases hb : bit L 0 <;> simp [hb] at h0

/-- The largest vacant sub-route preserves precisely the cycle entries outside
the explicit collision set. This is a list subsequence, not a claim that the
filtered cells still form an executable or adjacent route. -/
noncomputable def vacantSubroute (L : Layout.Data) (bIn bOut : ℕ → Bool) :
    List (Tile.Geometry.Position 3) := by
  classical
  exact (Frame.placedCycle L 0 bIn bOut).filter
    (fun p => ¬ ∃ i, i < L.width ∧ bIn i ≠ bit L i ∧ p = bumpCell L i)

/-- Membership in the filtered route is exactly original membership plus
seed vacancy; thus no vacant entry is discarded. -/
theorem mem_vacantSubroute_iff (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (p : Tile.Geometry.Position 3) :
    p ∈ vacantSubroute L bIn bOut ↔
      p ∈ Frame.placedCycle L 0 bIn bOut ∧ Configuration.Vacant (rawSeed L) p := by
  classical
  simp only [vacantSubroute, List.mem_filter, decide_eq_true_eq]
  rw [← cycle_zero_collision_iff]
  tauto

#print axioms vacant_reader_except_bump
#print axioms vacant_column_except_bump
#print axioms vacant_cycle_zero
#print axioms mismatched_bump_mem_cycle
#print axioms cycle_zero_collision_iff
#print axioms cycle_zero_vacant_iff
#print axioms flipped_input_not_vacant
#print axioms mem_vacantSubroute_iff

end Tile.Gadgets.Competition.CounterSeedVacancy
