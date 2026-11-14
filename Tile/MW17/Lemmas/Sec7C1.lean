/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7B
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part C1: ray structure invariant

Bond classification between retagged tiles and the two ray tiles, the ray-structure predicate
`RayStruct`, and its preservation under attaching a tile.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem bs_def (G : GluePhysics Label) (τ nb : TTy (Section7Label Label)) (e : Direction 2) :
    bondStrength (section7Physics G).interactionLaw τ nb e =
      (section7Physics G).bond (τ e) (nb e.opposite) := rfl

/-- Tiles that can occur in the augmented inventory. -/
def InvTile (H : TTy Label) (nb : TTy (Section7Label Label)) : Prop :=
  (∃ σ, nb = retagTile H σ) ∨ nb = rayStart Label ∨ nb = rayUp Label

theorem invTile_of_mem {V : Finset (TTy Label)} {H : TTy Label}
    {a : Raw (Section7Label Label)} (hU : UsesOnly (section7Inventory V H) a) {p : Pos}
    {nb : TTy (Section7Label Label)} (h : a p = some nb) : InvTile H nb := by
  rcases mem_inventory_cases (hU _ _ h) with ⟨σ, _, hσ⟩ | h | h
  · exact Or.inl ⟨σ, hσ.symm⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### Bonds with the ray tiles -/

theorem bond_retag_rayUp (G : GluePhysics Label) (H σ : TTy Label) (e : Direction 2) :
    bondStrength (section7Physics G).interactionLaw (retagTile H σ) (rayUp Label) e = 0 := by
  rw [bs_def]
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · simp [rayUp_west]
  · simp [rayUp_east]
  · simp only [north_opposite, rayUp_south, retag_north]
    exact bond7_map_inl_inr G 1 _
  · simp only [south_opposite, rayUp_north, retag_south]
    exact bond7_map_inl_inr G 1 _

theorem bond_retag_rayStart (G : GluePhysics Label) (H σ : TTy Label) (e : Direction 2)
    (h : ¬(σ = H ∧ e = east)) :
    bondStrength (section7Physics G).interactionLaw (retagTile H σ) (rayStart Label) e = 0 := by
  rw [bs_def]
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · simp only [east_opposite, rayStart_west]
    have hσ : σ ≠ H := fun h' => h ⟨h', rfl⟩
    rw [retag_east_of_ne hσ]
    exact bond7_map_inl_inr G 0 _
  · simp [rayStart_east]
  · simp [rayStart_south]
  · simp only [south_opposite, rayStart_north, retag_south]
    exact bond7_map_inl_inr G 1 _

theorem bond_rayStart_east (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayStart Label) nb east = 0 := by
  rw [bs_def]; simp [rayStart_east]

theorem bond_rayStart_south (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayStart Label) nb south = 0 := by
  rw [bs_def]; simp [rayStart_south]

theorem bond_rayUp_east (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayUp Label) nb east = 0 := by
  rw [bs_def]; simp [rayUp_east]

theorem bond_rayUp_west (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayUp Label) nb west = 0 := by
  rw [bs_def]; simp [rayUp_west]

theorem bond_rayStart_north (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayStart Label) nb north) :
    nb = rayUp Label := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · rw [bs_def] at h
    simp only [north_opposite, rayStart_north, retag_south] at h
    rw [bond7_inr_map_inl] at h
    exact absurd h (lt_irrefl 0)
  · rw [bs_def] at h
    simp [rayStart_south] at h
  · rfl

theorem bond_rayStart_west (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayStart Label) nb west) :
    nb = retagTile H H := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · by_cases hσ : σ = H
    · subst hσ; rfl
    · exfalso
      rw [bs_def] at h
      simp only [west_opposite, rayStart_west] at h
      rw [retag_east_of_ne hσ, bond7_inr_map_inl] at h
      exact absurd h (lt_irrefl 0)
  · rw [bs_def] at h
    simp [rayStart_east] at h
  · rw [bs_def] at h
    simp [rayUp_east] at h

theorem bond_rayUp_north (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) nb north) :
    nb = rayUp Label := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · rw [bs_def] at h
    simp only [north_opposite, rayUp_north, retag_south] at h
    rw [bond7_inr_map_inl] at h
    exact absurd h (lt_irrefl 0)
  · rw [bs_def] at h
    simp [rayStart_south] at h
  · rfl

theorem bond_rayUp_south (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) nb south) :
    nb = rayStart Label ∨ nb = rayUp Label := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · exfalso
    rw [bs_def] at h
    simp only [south_opposite, rayUp_south, retag_north] at h
    rw [bond7_inr_map_inl] at h
    exact absurd h (lt_irrefl 0)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### The ray structure -/

/-- A ray tile at `x` is supported by a run `p0 .. x` of ray tiles in its column starting with a
`rayStart` whose west neighbour is `H'`. -/
def RayWitness (H : TTy Label) (a : Raw (Section7Label Label)) (x : Pos) : Prop :=
  ∃ p0 : Pos, p0 0 = x 0 ∧ p0 1 ≤ x 1 ∧ a p0 = some (rayStart Label) ∧
    a (Position.translate west.step p0) = some (retagTile H H) ∧
    ∀ q : Pos, q 0 = x 0 → p0 1 < q 1 → q 1 ≤ x 1 → a q = some (rayUp Label)

def RayStruct (H : TTy Label) (a : Raw (Section7Label Label)) : Prop :=
  ∀ x, (a x = some (rayStart Label) ∨ a x = some (rayUp Label)) → RayWitness H a x

theorem RayWitness.mono {H : TTy Label} {a b : Raw (Section7Label Label)} {x : Pos}
    (h : RayWitness H a x) (hs : Configuration.IsSubconfiguration a b) : RayWitness H b x := by
  obtain ⟨p0, h0, h1, h2, h3, h4⟩ := h
  exact ⟨p0, h0, h1, hs _ _ h2, hs _ _ h3, fun q hq1 hq2 hq3 => hs _ _ (h4 q hq1 hq2 hq3)⟩

theorem rayStruct_rayStart_west {H : TTy Label} {a : Raw (Section7Label Label)}
    (hR : RayStruct H a) {x : Pos} (hx : a x = some (rayStart Label)) :
    a (Position.translate west.step x) = some (retagTile H H) := by
  obtain ⟨p0, h0, h1, h2, h3, h4⟩ := hR x (Or.inl hx)
  by_cases hlt : p0 1 < x 1
  · have := h4 x rfl hlt le_rfl
    rw [hx] at this
    exact absurd (Option.some.inj this) rayStart_ne_rayUp
  · have hp : p0 = x := pos_ext h0 (by omega)
    subst hp
    exact h3

theorem rayStruct_south_occupied {H : TTy Label} {a : Raw (Section7Label Label)}
    (hR : RayStruct H a) {p : Pos} (h : a (Position.translate north.step p) = some (rayUp Label)) :
    a p ≠ none := by
  obtain ⟨p0, h0, h1, h2, h3, h4⟩ := hR _ (Or.inr h)
  have hx0 : (Position.translate north.step p) 0 = p 0 := by simp [Position.translate]
  have hx1 : (Position.translate north.step p) 1 = p 1 + 1 := by
    simp [Position.translate]; omega
  rw [hx0] at h0
  rw [hx1] at h1
  by_cases hlt : p0 1 < p 1
  · have := h4 p (by omega) hlt (by rw [hx1]; omega)
    rw [this]; simp
  · by_cases heq : p0 1 = p 1
    · have hp : p0 = p := pos_ext (by omega) heq
      subst hp
      rw [h2]; simp
    · exfalso
      have hq : p0 = Position.translate north.step p := pos_ext (by omega) (by omega)
      rw [hq] at h2
      rw [h2] at h
      exact rayStart_ne_rayUp (Option.some.inj h)

theorem rayStruct_place_nonray {H : TTy Label} {a : Raw (Section7Label Label)}
    (hR : RayStruct H a) {p : Pos} (hvac : a p = none) {τ : TTy (Section7Label Label)}
    (hτ1 : τ ≠ rayStart Label) (hτ2 : τ ≠ rayUp Label) :
    RayStruct H (a.place p τ) := by
  intro x hx
  have hsub := Configuration.isSubconfiguration_place (x := τ) hvac
  by_cases hxp : x = p
  · subst hxp
    rw [Configuration.place_same] at hx
    rcases hx with hx | hx
    · exact absurd (Option.some.inj hx) hτ1
    · exact absurd (Option.some.inj hx) hτ2
  · rw [Configuration.place_of_ne _ _ hxp] at hx
    exact (hR x hx).mono hsub

end Sec7

end MW17
