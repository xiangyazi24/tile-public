/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7E2
import Tile.MW17.Lemmas.Sec7E3
import Tile.MW17.Lemmas.Sec7B
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part F: assembling the reduction

Builds the uniform augmented family `F'` and proves the frozen conclusion of
`section7_shape_reduction` (the frozen-form theorem in `Thm_MW17_thm12` just calls
`section7_reduction_core`).
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem parityShift_facts (t B : ℕ) :
    ((t % 2 = 0 ∧ (parityShift t B) 0 = B) ∨ (t % 2 = 1 ∧ (parityShift t B) 0 = 0)) ∧
      (parityShift t B) 1 = 0 := by
  unfold parityShift
  by_cases h : t % 2 = 0
  · simp [h]
  · refine ⟨Or.inr ⟨by omega, ?_⟩, ?_⟩ <;> simp [h]

theorem inert_system {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ}
    {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (haccepts : ∃ x : BoundedTM.Input, M.Accepts x)
    (x : BoundedTM.Input) : Inert (F.system x).glue (F.system x).tileSet H := by
  have := inert_of_accepted hsim haccepts
  rw [F.same_glue x, F.same_tileSet x]
  exact this

theorem seedOcc {S : System 2 Label} {H : TTy Label} {B : ℕ} {w : Pos}
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    (hB : 1 ≤ B) (hw : w 0 = 0 ∨ w 0 = B) (hw1 : w 1 = 0)
    (hseed : S.seed.support ⊆ rectangle B B) (m : ℕ+) (hm : (m : ℕ) = 2 * B) (q : Pos) :
    OccupiedBlock m (sys7 S H w hT hin).seed q ↔ q = Position.origin := by
  have hpos : (0 : ℤ) < 2 * B := by omega
  rw [occupiedBlock_iff_exists_physical]
  constructor
  · rintro ⟨c, hc, hcs⟩
    rw [mem_cells_iff] at hc
    obtain ⟨⟨hb0, hb0'⟩, hb1, hb1'⟩ := bounds_of_blockIndex hm c q hc hB
    have hcs' : S.seed (c - w) ≠ none := by
      have h1 : (sys7 S H w hT hin).seed c ≠ none := hcs
      have h2 : (retagAssembly H S.seed) (c - w) ≠ none := h1
      rw [retagAssembly_apply] at h2
      intro h
      rw [h] at h2
      exact h2 rfl
    have hr := hseed hcs'
    simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hr
    have a1 : q 0 < 1 := lt_of_bounds hpos (by rcases hw with h | h <;> linarith [hr.2.1])
    have a2 : 0 < q 0 + 1 := lt_of_bounds hpos (by rcases hw with h | h <;> linarith [hr.1])
    have a3 : q 1 < 1 := lt_of_bounds hpos (by linarith [hr.2.2.2])
    have a4 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hr.2.2.1])
    apply pos_ext
    · simp [Position.origin]; omega
    · simp [Position.origin]; omega
  · rintro rfl
    obtain ⟨s, hs⟩ := S.seed_isAssembly.1
    have hsr := hseed hs
    simp only [rectangle, Set.mem_setOf_eq] at hsr
    have hcell : (sys7 S H w hT hin).seed (w + s) ≠ none := by
      have hs' : S.seed s ≠ none := hs
      cases h : S.seed s with
      | none => exact absurd h hs'
      | some σ =>
        show ((retagAssembly H S.seed).translate w) (w + s) ≠ none
        rw [translate_apply_add, retagAssembly_apply, h]
        simp
    refine ⟨w + s, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm _ _ ?_ ?_ hB), hcell⟩
    · simp only [Position.origin, Pi.add_apply, Pi.zero_apply]
      rcases hw with h | h <;> constructor <;> linarith [hsr.1, hsr.2.1]
    · simp only [Position.origin, Pi.add_apply, Pi.zero_apply]
      constructor <;> linarith [hsr.2.2.1, hsr.2.2.2]

theorem sys7_shape_conclusion {S : System 2 Label} {H : TTy Label} {t B N : ℕ} {w : Pos}
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    (hB : 1 ≤ B) (ht : 2 ≤ t) (hN : N + 1 = t / 2)
    (hw : (t % 2 = 0 ∧ w 0 = B) ∨ (t % 2 = 1 ∧ w 0 = 0)) (hw1 : w 1 = 0)
    (hg : AccGeo S H (t * B) B (((B * (t - 1) : ℕ) : ℤ) + 1))
    (hseed : S.seed.support ⊆ rectangle B B) (m : ℕ+) (hm : (m : ℕ) = 2 * B) :
    SeedShapeMatches.{u} (sys7 S H w hT hin) N m
      (constDecoder m (TTy (Section7Label Label)) (TTy (FlippedL.Label.{u} N))
        (FlippedL.seedTile.{u} N)) ∧
    EquivalentTerminalShapes.{u} (sys7 S H w hT hin) N m
      (constDecoder m (TTy (Section7Label Label)) (TTy (FlippedL.Label.{u} N))
        (FlippedL.seedTile.{u} N)) := by
  refine ⟨seedShape_of _ N m (seedOcc hT hin hB ?_ hw1 hseed m hm), ?_⟩
  · rcases hw with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
  · exact equivShapes_of _ N m (fun a hp ht' q =>
      occupied_iff_shape hT hin hB ht hN hw hw1 hg hseed hp ht' m hm q)

/-- The uniform augmented family. -/
noncomputable def augFamily {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ}
    {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    SimulatorFamily (Section7Label Label) where
  glue := section7Physics F.glue
  tileSet := section7Inventory F.tileSet H
  system := fun x => sys7 (F.system x) H (parityShift (t x.length) (B x.length))
    (F.temperatureOne x) (inert_system hsim haccepts x)
  same_glue := fun x => by
    show section7Physics (F.system x).glue = _
    rw [F.same_glue x]
  same_tileSet := fun x => by
    show section7Inventory (F.system x).tileSet H = _
    rw [F.same_tileSet x]
  temperatureOne := fun _ => rfl

theorem section7_reduction_core
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hsim : BoundedSimulation M t s B F H)
    (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    ∃ F' : SimulatorFamily (Section7Label Label),
      IsSection7Augmentation F H t B F' ∧
      F'.tileSet.card ≤ F.tileSet.card + 2 ∧
      ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
        ∃ N : ℕ, ∃ m : ℕ+,
        ∃ R : Representation 2 2 m
          (TTy (Section7Label Label))
          (TTy (FlippedL.Label.{u} N)),
          (m : ℕ) = 2 * B x.length ∧
          N + 1 = t x.length / 2 ∧
          ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
          SeedShapeMatches (F'.system x) N m R ∧
          EquivalentTerminalShapes (F'.system x) N m R := by
  refine ⟨augFamily hsim haccepts, ⟨rfl, rfl, fun x => rfl⟩, ?_, ?_⟩
  · show (section7Inventory F.tileSet H).card ≤ F.tileSet.card + 2
    unfold section7Inventory
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_two)
  · intro x hx ht
    have hB := box_pos hsim x
    have hg := accGeo_of_bounded hsim hx
    obtain ⟨hwc, hw1⟩ := parityShift_facts (t x.length) (B x.length)
    have hN : (t x.length / 2 - 1) + 1 = t x.length / 2 := by omega
    obtain ⟨hs1, hs2⟩ := sys7_shape_conclusion.{u} (F.temperatureOne x)
      (inert_system hsim haccepts x) hB ht hN hwc hw1 hg (hsim.2.2 x).1
      ⟨2 * B x.length, by omega⟩ rfl
    exact ⟨t x.length / 2 - 1, ⟨2 * B x.length, by omega⟩,
      constDecoder _ _ _ (FlippedL.seedTile.{u} _), rfl, hN, constDecoder_spec _ _ _ _, hs1, hs2⟩

end Sec7

end MW17
