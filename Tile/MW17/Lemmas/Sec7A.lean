/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_shape
import Tile.MW17.Lemmas.TNPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part A: tile-level facts about `retagTile`, `rayStart`, `rayUp`

Pure facts about single tiles and glue strengths (no assemblies).
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem west_ne_east : west ≠ east := by
  intro h
  have := congrArg Direction.sign h
  simp [west, east] at this

theorem north_ne_east : north ≠ east := by
  intro h
  have := congrArg Direction.axis h
  simp [north, east] at this

theorem south_ne_east : south ≠ east := by
  intro h
  have := congrArg Direction.axis h
  simp [south, east] at this

theorem retag_east_self (H : TTy Label) :
    retagTile H H east = some (Sum.inr 0) := by
  simp [retagTile]

theorem retag_east_of_ne {H σ : TTy Label} (h : σ ≠ H) :
    retagTile H σ east = (σ east).map Sum.inl := by
  simp [retagTile, h]

theorem retag_west (H σ : TTy Label) :
    retagTile H σ west = (σ west).map Sum.inl := by
  simp [retagTile, west_ne_east]

theorem retag_north (H σ : TTy Label) :
    retagTile H σ north = (σ north).map Sum.inl := by
  simp [retagTile, north_ne_east]

theorem retag_south (H σ : TTy Label) :
    retagTile H σ south = (σ south).map Sum.inl := by
  simp [retagTile, south_ne_east]

theorem retag_east_cases (H σ : TTy Label) :
    (σ = H ∧ retagTile H σ east = some (Sum.inr 0)) ∨
      (σ ≠ H ∧ retagTile H σ east = (σ east).map Sum.inl) := by
  by_cases h : σ = H
  · subst h
    exact Or.inl ⟨rfl, retag_east_self _⟩
  · exact Or.inr ⟨h, retag_east_of_ne h⟩

/-- `retagTile` is injective. -/
theorem retag_injective (H : TTy Label) : Function.Injective (retagTile H) := by
  intro σ σ' h
  by_cases h1 : σ = H
  · by_cases h2 : σ' = H
    · rw [h1, h2]
    · exfalso
      have := congrFun h east
      rw [h1, retag_east_self, retag_east_of_ne h2] at this
      cases hh : σ' east with
      | none => simp [hh] at this
      | some g => simp [hh] at this
  · by_cases h2 : σ' = H
    · exfalso
      have := congrFun h east
      rw [h2, retag_east_self, retag_east_of_ne h1] at this
      cases hh : σ east with
      | none => simp [hh] at this
      | some g => simp [hh] at this
    · funext d
      rcases dir_cases d with rfl | rfl | rfl | rfl
      · have := congrFun h east
        rw [retag_east_of_ne h1, retag_east_of_ne h2] at this
        cases h3 : σ east <;> cases h4 : σ' east <;> simp_all
      · have := congrFun h west
        rw [retag_west, retag_west] at this
        cases h3 : σ west <;> cases h4 : σ' west <;> simp_all
      · have := congrFun h north
        rw [retag_north, retag_north] at this
        cases h3 : σ north <;> cases h4 : σ' north <;> simp_all
      · have := congrFun h south
        rw [retag_south, retag_south] at this
        cases h3 : σ south <;> cases h4 : σ' south <;> simp_all

/-! ### Ray tiles -/

theorem rayStart_north : rayStart Label north = some (Sum.inr 1) := rfl
theorem rayStart_east : rayStart Label east = none := rfl
theorem rayStart_south : rayStart Label south = none := rfl
theorem rayStart_west : rayStart Label west = some (Sum.inr 0) := rfl
theorem rayUp_north : rayUp Label north = some (Sum.inr 1) := rfl
theorem rayUp_east : rayUp Label east = none := rfl
theorem rayUp_south : rayUp Label south = some (Sum.inr 1) := rfl
theorem rayUp_west : rayUp Label west = none := rfl

theorem rayStart_ne_rayUp : rayStart Label ≠ rayUp Label := by
  intro h
  have := congrFun h south
  simp [rayStart_south, rayUp_south] at this

theorem rayStart_ne_retag (H σ : TTy Label) : rayStart Label ≠ retagTile H σ := by
  intro h
  have := congrFun h west
  rw [rayStart_west, retag_west] at this
  cases hh : σ west <;> simp [hh] at this

theorem rayUp_ne_retag (H σ : TTy Label) : rayUp Label ≠ retagTile H σ := by
  intro h
  have := congrFun h north
  rw [rayUp_north, retag_north] at this
  cases hh : σ north <;> simp [hh] at this

/-! ### Inverse of `retagTile` -/

open Classical in
/-- Partial inverse of `retagTile`: `none` on the two fresh ray tiles. -/
noncomputable def unretag (H : TTy Label) (τ : TTy (Section7Label Label)) :
    Option (TTy Label) :=
  if h : ∃ σ, retagTile H σ = τ then some h.choose else none

theorem unretag_retag (H σ : TTy Label) : unretag H (retagTile H σ) = some σ := by
  have h : ∃ σ', retagTile H σ' = retagTile H σ := ⟨σ, rfl⟩
  rw [unretag, dif_pos h]
  exact congrArg some (retag_injective H h.choose_spec)

theorem unretag_rayStart (H : TTy Label) : unretag H (rayStart Label) = none := by
  rw [unretag, dif_neg]
  rintro ⟨σ, hσ⟩
  exact rayStart_ne_retag H σ hσ.symm

theorem unretag_rayUp (H : TTy Label) : unretag H (rayUp Label) = none := by
  rw [unretag, dif_neg]
  rintro ⟨σ, hσ⟩
  exact rayUp_ne_retag H σ hσ.symm

theorem retag_of_unretag {H : TTy Label} {τ : TTy (Section7Label Label)} {σ : TTy Label}
    (h : unretag H τ = some σ) : retagTile H σ = τ := by
  rw [unretag] at h
  split_ifs at h with hex
  · cases h
    exact hex.choose_spec

/-- Membership in the augmented inventory. -/
theorem mem_inventory_cases {V : Finset (TTy Label)} {τ : TTy (Section7Label Label)}
    {H' : TTy Label} (h : τ ∈ section7Inventory V H') :
    (∃ σ ∈ V, retagTile H' σ = τ) ∨ τ = rayStart Label ∨ τ = rayUp Label := by
  unfold section7Inventory at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨σ, hσ, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact Or.inr h

theorem retag_mem_inventory {V : Finset (TTy Label)} {H σ : TTy Label} (h : σ ∈ V) :
    retagTile H σ ∈ section7Inventory V H :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem rayStart_mem_inventory (V : Finset (TTy Label)) (H : TTy Label) :
    rayStart Label ∈ section7Inventory V H := by
  unfold section7Inventory
  simp

theorem rayUp_mem_inventory (V : Finset (TTy Label)) (H : TTy Label) :
    rayUp Label ∈ section7Inventory V H := by
  unfold section7Inventory
  simp

/-! ### Glue strengths -/

theorem section7_strength_inl (G : GluePhysics Label) (a : Label) :
    (section7Physics G).strength (Sum.inl a) = G.strength a := by
  cases G; rfl

theorem section7_strength_inr (G : GluePhysics Label) (k : Fin 2) :
    (section7Physics G).strength (Sum.inr k) = 1 := by
  cases G; rfl

theorem bond7_map_inl (G : GluePhysics Label) (a b : GluePort Label) :
    (section7Physics G).bond (a.map Sum.inl) (b.map Sum.inl) = G.bond a b := by
  cases a with
  | none => simp
  | some a =>
    cases b with
    | none => simp
    | some b =>
      by_cases h : a = b
      · subst h
        simp [GluePhysics.bond, section7_strength_inl]
      · simp [GluePhysics.bond, h]

theorem bond7_inr_map_inl (G : GluePhysics Label) (k : Fin 2) (b : GluePort Label) :
    (section7Physics G).bond (some (Sum.inr k)) (b.map Sum.inl) = 0 := by
  cases b <;> simp [GluePhysics.bond]

theorem bond7_map_inl_inr (G : GluePhysics Label) (k : Fin 2) (a : GluePort Label) :
    (section7Physics G).bond (a.map Sum.inl) (some (Sum.inr k)) = 0 := by
  cases a <;> simp [GluePhysics.bond]

theorem bond7_inr_self (G : GluePhysics Label) (k : Fin 2) :
    (section7Physics G).bond (some (Sum.inr k)) (some (Sum.inr k)) = 1 := by
  simp [GluePhysics.bond, section7_strength_inr]

/-- `H`'s east glue is inert on the inventory `V`. -/
def Inert (G : GluePhysics Label) (V : Finset (TTy Label)) (H : TTy Label) : Prop :=
  ∀ σ ∈ V, G.bond (H east) (σ west) = 0

/-- On an inert inventory, retagging preserves every bond strength between old tiles. -/
theorem bondStrength_retag {G : GluePhysics Label} {V : Finset (TTy Label)} {H : TTy Label}
    (hin : Inert G V H) {σ σ' : TTy Label} (hσ : σ ∈ V) (hσ' : σ' ∈ V) (e : Direction 2) :
    bondStrength (section7Physics G).interactionLaw (retagTile H σ) (retagTile H σ') e =
      bondStrength G.interactionLaw σ σ' e := by
  unfold bondStrength
  show (section7Physics G).bond _ _ = G.bond _ _
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · simp only [east_opposite, retag_west]
    rcases retag_east_cases H σ with ⟨rfl, h1⟩ | ⟨_, h1⟩
    · rw [h1, bond7_inr_map_inl]
      exact (hin σ' hσ').symm
    · rw [h1, bond7_map_inl]
  · simp only [west_opposite, retag_west]
    rcases retag_east_cases H σ' with ⟨rfl, h1⟩ | ⟨_, h1⟩
    · rw [h1, bond7_map_inl_inr, GluePhysics.bond_symmetric]
      exact (hin σ hσ).symm
    · rw [h1, bond7_map_inl]
  · simp only [north_opposite, retag_north, retag_south, bond7_map_inl]
  · simp only [south_opposite, retag_north, retag_south, bond7_map_inl]

end Sec7

end MW17
