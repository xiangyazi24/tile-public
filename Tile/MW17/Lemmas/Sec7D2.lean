/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7D
import Mathlib.Data.Int.Interval
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part D2: the answer tile and the full ray in a terminal state
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem exists_finset_rect (W Ht : ℕ) : ∃ s : Finset Pos, ∀ p, p ∈ rectangle W Ht → p ∈ s := by
  refine ⟨(Finset.Icc (0 : ℤ) W ×ˢ Finset.Icc (0 : ℤ) Ht).image (fun ab => ![ab.1, ab.2]),
    fun p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine Finset.mem_image.mpr ⟨(p 0, p 1), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · apply pos_ext <;> simp

theorem bond_rayStart_west_pos (G : GluePhysics Label) (H : TTy Label) :
    0 < bondStrength (section7Physics G).interactionLaw (rayStart Label) (retagTile H H) west := by
  rw [bs_def]
  simp only [west_opposite, rayStart_west, retag_east_self]
  rw [bond7_inr_self]
  exact Nat.one_pos

theorem bond_rayUp_south_start (G : GluePhysics Label) :
    0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) (rayStart Label) south := by
  rw [bs_def]
  simp only [south_opposite, rayUp_south, rayStart_north]
  rw [bond7_inr_self]
  exact Nat.one_pos

theorem bond_rayUp_south_up (G : GluePhysics Label) :
    0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) (rayUp Label) south := by
  rw [bs_def]
  simp only [south_opposite, rayUp_south, rayUp_north]
  rw [bond7_inr_self]
  exact Nat.one_pos

section Terminal2

variable {S : System 2 Label} {H : TTy Label} {W Ht : ℕ} {lo : ℤ} (hg : AccGeo S H W Ht lo)
  {w : Pos} (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)

include hg

theorem no_ray {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hno : ∀ p, α.1 p ≠ some (retagTile H H)) (x : Pos) :
    α.1 x ≠ some (rayStart Label) ∧ α.1 x ≠ some (rayUp Label) := by
  have hR := (inv_of_producible S H w hT hin hα).2
  constructor
  · intro h
    obtain ⟨p0, _, _, _, h3, _⟩ := hR x (Or.inl h)
    exact hno _ h3
  · intro h
    obtain ⟨p0, _, _, _, h3, _⟩ := hR x (Or.inr h)
    exact hno _ h3

theorem old_eq_of_no_H {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {O : S.State} (hO : S.Producible O)
    (h2 : ∀ p ∈ ((exists_finset_rect W Ht).choose : Finset Pos), O.1 p = oldPart H w α.1 p) :
    O.1 = oldPart H w α.1 := by
  funext p
  by_cases hp : p ∈ rectangle W Ht
  · exact h2 p ((exists_finset_rect W Ht).choose_spec p hp)
  · have a1 : O.1 p = none := by
      cases h : O.1 p with
      | none => rfl
      | some σ => exact absurd (hg.rect O hO (by simp [Configuration.mem_support, h])) hp
    have a2 : oldPart H w α.1 p = none := by
      cases h : oldPart H w α.1 p with
      | none => rfl
      | some σ => exact absurd (old_rect hg hT hin hα h) hp
    rw [a1, a2]

theorem exists_H' {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hterm : (sys7 S H w hT hin).Terminal α) : ∃ p, α.1 p = some (retagTile H H) := by
  by_contra hno
  push Not at hno
  have hnoray := no_ray hg hT hin hα hno
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1
    ((exists_finset_rect W Ht).choose)
  have hOeq := old_eq_of_no_H hg hT hin hα hO h2
  have hOterm : S.Terminal O := by
    rw [S.terminal_iff_no_canAttach]
    rintro p σ ⟨hσ, hvac, hstr⟩
    have hvac' : oldPart H w α.1 p = none := by rw [← hOeq]; exact hvac
    have hv : α.1 (w + p) = none := by
      cases h : α.1 (w + p) with
      | none => rfl
      | some τ =>
        rcases invTile_of_mem α.2.1 h with ⟨σ', rfl⟩ | rfl | rfl
        · have := oldPart_eq_some_iff.mpr h
          rw [hvac'] at this
          exact absurd this (by simp)
        · exact absurd h (hnoray _).1
        · exact absurd h (hnoray _).2
    have hstr' : 1 ≤ attachmentStrength (section7Physics S.glue).interactionLaw α.1 (w + p)
        (retagTile H σ) := by
      rw [attachmentStrength_old_eq hin α.2.1 (inv_of_producible S H w hT hin hα).2 hv hσ, ← hOeq,
        ← hT]
      exact hstr
    exact ((sys7 S H w hT hin).terminal_iff_no_canAttach α).mp hterm (w + p) (retagTile H σ)
      ⟨retag_mem_inventory hσ, hv, hstr'⟩
  obtain ⟨p, hp⟩ := hg.answer O hO hOterm
  apply hno (w + p)
  apply oldPart_eq_some_iff.mp
  rw [← hOeq]; exact hp

theorem old_le {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH c : Pos} {σ : TTy Label} (hpH : α.1 pH = some (retagTile H H))
    (hc : α.1 c = some (retagTile H σ)) : c 0 ≤ pH 0 := by
  have h1 : oldPart H w α.1 (pH - w) = some H :=
    oldPart_eq_some_iff.mpr (by simpa using hpH)
  have h2 : oldPart H w α.1 (c - w) = some σ :=
    oldPart_eq_some_iff.mpr (by simpa using hc)
  have := old_pair hg hT hin hα h1 h2
  simp only [Pi.sub_apply] at this
  omega

theorem H'_col {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH pH' : Pos} (hpH : α.1 pH = some (retagTile H H))
    (hpH' : α.1 pH' = some (retagTile H H)) : pH' 0 = pH 0 :=
  le_antisymm (old_le hg hT hin hα hpH hpH') (old_le hg hT hin hα hpH' hpH)

theorem H'_rect {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) :
    (pH - w) ∈ rectangle W Ht :=
  old_rect hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hpH))

theorem H'_lo {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) : lo ≤ (pH - w) 0 :=
  old_H_lo hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hpH))

theorem ray_col {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) (hw1 : w 1 = 0) {x : Pos}
    (hx : α.1 x = some (rayStart Label) ∨ α.1 x = some (rayUp Label)) :
    x 0 = pH 0 + 1 ∧ 0 ≤ x 1 := by
  obtain ⟨p0, h0, h1, _, h3, _⟩ := (inv_of_producible S H w hT hin hα).2 x hx
  have hc := H'_col hg hT hin hα hpH h3
  have hr := H'_rect hg hT hin hα h3
  rw [tr_west_0] at hc
  simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply, tr_west_1] at hr
  refine ⟨by omega, by omega⟩

theorem ray_or_vacant {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) {c : Pos} (hc : c 0 = pH 0 + 1)
    {τ : TTy (Section7Label Label)} (h : α.1 c = some τ) :
    τ = rayStart Label ∨ τ = rayUp Label := by
  rcases invTile_of_mem α.2.1 h with ⟨σ, rfl⟩ | h' | h'
  · have := old_le hg hT hin hα hpH h
    omega
  · exact Or.inl h'
  · exact Or.inr h'

theorem ray_all {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hterm : (sys7 S H w hT hin).Terminal α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) :
    ∀ n : ℕ, ∀ z : Pos, z 0 = pH 0 + 1 → z 1 = pH 1 + n →
      α.1 z = some (rayStart Label) ∨ α.1 z = some (rayUp Label) := by
  intro n
  induction n with
  | zero =>
    intro z hz0 hz1
    cases hv : α.1 z with
    | none =>
      exfalso
      have hwest : Position.translate west.step z = pH := by
        apply pos_ext
        · rw [tr_west_0]; omega
        · rw [tr_west_1]; simpa using hz1
      have hen : EnabledAt 1 (section7Physics S.glue).interactionLaw α.1 z (rayStart Label) :=
        enabledAt_of_bond _ _ z _ hv west (nb := retagTile H H) (by rw [hwest]; exact hpH)
          (bond_rayStart_west_pos _ _)
      exact ((sys7 S H w hT hin).terminal_iff_no_canAttach α).mp hterm z (rayStart Label)
        ⟨rayStart_mem_inventory _ _, hen⟩
    | some τ =>
      rcases ray_or_vacant hg hT hin hα hpH hz0 hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  | succ n ih =>
    intro z hz0 hz1
    have hs0 : (Position.translate south.step z) 0 = pH 0 + 1 := by rw [tr_south_0]; exact hz0
    have hs1 : (Position.translate south.step z) 1 = pH 1 + n := by
      rw [tr_south_1, hz1]; push_cast; ring
    have hray := ih _ hs0 hs1
    cases hv : α.1 z with
    | none =>
      exfalso
      have hen : EnabledAt 1 (section7Physics S.glue).interactionLaw α.1 z (rayUp Label) := by
        rcases hray with hr | hr
        · exact enabledAt_of_bond _ _ z _ hv south hr (bond_rayUp_south_start _)
        · exact enabledAt_of_bond _ _ z _ hv south hr (bond_rayUp_south_up _)
      exact ((sys7 S H w hT hin).terminal_iff_no_canAttach α).mp hterm z (rayUp Label)
        ⟨rayUp_mem_inventory _ _, hen⟩
    | some τ =>
      rcases ray_or_vacant hg hT hin hα hpH hz0 hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

end Terminal2

end Sec7

end MW17
