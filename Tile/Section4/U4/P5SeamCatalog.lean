/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.P5SeamRepair

@[expose] public section


/-!
# P5 production repair, slice S2: aggregate physical-key replacement

Design: `docs/P5-production-repair.md`, slice S2. This module is additive.

The old terminal fork `oldFork j p` is installed by more than one family. `z10b j` installs it
(`oldFork_mem_framed_base`), and so does the numeric `q6e j` through `forkReplacement`. A Z10B-only switch would
therefore leave the old receiver installed. This module instead replaces the six old keys
(frames `0, 1, 3`) as physical tiles in every family of an inventory:

* `seamRepairAll`: the tile map. It sends `oldFork j p` to `seamFork j p` for every `j`;
  frame 2 is fixed (`seamFork 2 = oldFork 2`). Every tile that is not one of the six old keys
  (`Delete6`) is fixed.
* `mapInventory`: apply a tile map to every family of an inventory, keeping the family names.
* `mem_seamStock_iff`: the whole-catalog stock equation. The repaired stock is the old stock
  without the six old keys, plus the six seam keys, provided the old keys were installed.
* `mem_seamFibre_iff`, `seamFibre_eq_of_faces`: receiver fibres. Any fibre whose label is not
  carried on that face by an old or seam key is unchanged, so every existing census transfers.
* `seamFibre_guide`: the guide-fork fibre of the repaired inventory, from the old fibre.

Everything here is generic in the inventory. The production instance is `r5Inventory`; its
closure does not fit the cloud, so `P5SeamCatalogR5` (source-only) instantiates it.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.P5SeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open P5ForkReplacementDesign

/-! ## Cross-frame separation of the old and seam keys -/

theorem oldFork_ne_cross (j k : Fin 4) (p q : Bool) (h : j ≠ k) :
    oldFork j p ≠ oldFork k q := by
  fin_cases j <;> fin_cases k <;> cases p <;> cases q
  all_goals first | exact absurd rfl h | decide +kernel

theorem seamFork_ne_oldFork_cross (j k : Fin 4) (p q : Bool) (h : j ≠ k) :
    seamFork j p ≠ oldFork k q := by
  fin_cases j <;> fin_cases k <;> cases p <;> cases q
  all_goals first | exact absurd rfl h | decide +kernel

theorem seamRepair_oldFork_cross (j k : Fin 4) (p : Bool) (h : j ≠ k) :
    seamRepair k (oldFork j p) = oldFork j p :=
  seamRepair_of_ne k _ (oldFork_ne_cross j k p true h) (oldFork_ne_cross j k p false h)

theorem seamRepair_seamFork_cross (j k : Fin 4) (p : Bool) (h : j ≠ k) :
    seamRepair k (seamFork j p) = seamFork j p :=
  seamRepair_of_ne k _ (seamFork_ne_oldFork_cross j k p true h)
    (seamFork_ne_oldFork_cross j k p false h)

/-! ## The aggregate tile map -/

/-- **Aggregate physical-key replacement.** Frame 2 needs no step, since `seamRepair 2 = id`. -/
def seamRepairAll (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  seamRepair 0 (seamRepair 1 (seamRepair 3 t))

theorem seamRepairAll_oldFork (j : Fin 4) (p : Bool) :
    seamRepairAll (oldFork j p) = seamFork j p := by
  unfold seamRepairAll
  by_cases h3 : j = 3
  · subst h3
    rw [seamRepair_oldFork, seamRepair_seamFork_cross 3 1 p (by decide),
      seamRepair_seamFork_cross 3 0 p (by decide)]
  · rw [seamRepair_oldFork_cross j 3 p h3]
    by_cases h1 : j = 1
    · subst h1
      rw [seamRepair_oldFork, seamRepair_seamFork_cross 1 0 p (by decide)]
    · rw [seamRepair_oldFork_cross j 1 p h1]
      by_cases h0 : j = 0
      · subst h0
        rw [seamRepair_oldFork]
      · rw [seamRepair_oldFork_cross j 0 p h0]
        have h2 : j = 2 := by
          revert h3 h1 h0
          fin_cases j <;> decide
        subst h2
        exact (seamFork_two p).symm

theorem ne_oldFork_of_not_delete6 (t : PhysicalTile 3 String) (h : ¬ Delete6 t)
    (j : Fin 4) (p : Bool) (hj : j ≠ 2) : t ≠ oldFork j p := by
  rintro rfl
  exact h ((delete6_oldFork_iff j p).mpr hj)

theorem seamRepairAll_of_not_delete6 (t : PhysicalTile 3 String) (h : ¬ Delete6 t) :
    seamRepairAll t = t := by
  have hne := ne_oldFork_of_not_delete6 t h
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true (by decide)) (hne 3 false (by decide)),
    seamRepair_of_ne 1 t (hne 1 true (by decide)) (hne 1 false (by decide)),
    seamRepair_of_ne 0 t (hne 0 true (by decide)) (hne 0 false (by decide))]

/-- The six old keys are exactly the old forks outside frame two. -/
theorem delete6_iff (t : PhysicalTile 3 String) :
    Delete6 t ↔ ∃ j p, j ≠ 2 ∧ t = oldFork j p := by
  constructor
  · rintro ⟨s, p, hs, rfl⟩
    refine ⟨s + 2, p, ?_, rfl⟩
    revert hs
    fin_cases s <;> decide
  · rintro ⟨j, p, hj, rfl⟩
    exact (delete6_oldFork_iff j p).mpr hj

/-! ## Inventories -/

/-- Apply one tile map to every family of an inventory, keeping the family names. -/
def mapInventory (φ : PhysicalTile 3 String → PhysicalTile 3 String) (I : Inventory String) :
    Inventory String where
  Fam := I.Fam
  family f := (I.family f).map φ

theorem stock_mapInventory (φ : PhysicalTile 3 String → PhysicalTile 3 String)
    (I : Inventory String) : (mapInventory φ I).stock = I.stock.image φ := by
  ext t
  rw [Inventory.mem_stock, Finset.mem_image]
  constructor
  · rintro ⟨f, hf⟩
    change t ∈ ((I.family f).map φ).stock at hf
    rw [Family.stock_map, Finset.mem_image] at hf
    obtain ⟨u, hu, rfl⟩ := hf
    exact ⟨u, Inventory.mem_stock.mpr ⟨f, hu⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨f, hf⟩ := Inventory.mem_stock.mp hu
    refine ⟨f, ?_⟩
    change φ u ∈ ((I.family f).map φ).stock
    rw [Family.stock_map]
    exact Finset.mem_image_of_mem φ hf

/-- **The whole-catalog stock equation.** If the six old keys were installed, the repaired stock
is the old stock without them, plus the six seam keys. -/
theorem mem_seamStock_iff (I : Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).stock ↔
      (t ∈ I.stock ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p := by
  rw [stock_mapInventory, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases hd : Delete6 u
    · obtain ⟨j, p, hj, rfl⟩ := (delete6_iff u).mp hd
      exact Or.inr ⟨j, p, hj, seamRepairAll_oldFork j p⟩
    · rw [seamRepairAll_of_not_delete6 u hd]
      exact Or.inl ⟨hu, hd⟩
  · rintro (⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩)
    · exact ⟨t, ht, seamRepairAll_of_not_delete6 t hd⟩
    · exact ⟨oldFork j p, hold j p hj, seamRepairAll_oldFork j p⟩

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Inventory.mem_fibre, mem_seamStock_iff I hold, Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Inventory.mem_fibre.mp ht).2

/-- The seam key keeps every face of the old key except the output face. -/
theorem seamFork_face_eq_oldFork (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  seamFork_off_output j p d h

/-- **The guide-fork fibre after the repair.** If the old inventory's guide fibre in frame `k` is
the old fork alone (the earlier draft's census target), the repaired fibre is the seam fork alone, in every
frame, including frame 2. The guide face `rot k xm` is not the output face, so the seam key keeps
the guide label. -/
theorem seamFibre_guide (I : Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (k : Fin 4) (p : Bool) (g : GluePort String)
    (hold_guide : I.fibre (Race55Source.rot k Tile.Checker.TreeStock.xm) g = {oldFork k p})
    (hseam : ∀ j q, j ≠ 2 → seamFork j q (Race55Source.rot k Tile.Checker.TreeStock.xm) = g →
      j = k ∧ q = p) :
    (mapInventory seamRepairAll I).fibre (Race55Source.rot k Tile.Checker.TreeStock.xm) g =
      {seamFork k p} := by
  ext t
  rw [mem_seamFibre_iff I hold, hold_guide, Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, hd⟩ | ⟨j, q, hj, rfl, he⟩)
    · by_cases hk : k = 2
      · subst hk
        exact (seamFork_two p).symm
      · exact absurd ((delete6_oldFork_iff k p).mpr hk) hd
    · obtain ⟨rfl, rfl⟩ := hseam j q hj he
      rfl
  · rintro rfl
    by_cases hk : k = 2
    · subst hk
      refine Or.inl ⟨seamFork_two p, ?_⟩
      rw [seamFork_two, delete6_oldFork_iff]
      exact fun h => h rfl
    · refine Or.inr ⟨k, p, hk, rfl, ?_⟩
      have hg : oldFork k p ∈ I.fibre (Race55Source.rot k Tile.Checker.TreeStock.xm) g := by
        rw [hold_guide]; exact Finset.mem_singleton_self _
      rw [seamFork_face_eq_oldFork k p _ ?_]
      · exact (Inventory.mem_fibre.mp hg).2
      · intro hx
        have : Race55Source.rot k Tile.Checker.TreeStock.xm ≠ outputDir k := by
          fin_cases k <;> decide
        exact this hx

end Tile.Section4.U4.P5SeamRepair

#print axioms Tile.Section4.U4.P5SeamRepair.seamRepairAll_oldFork
#print axioms Tile.Section4.U4.P5SeamRepair.seamRepairAll_of_not_delete6
#print axioms Tile.Section4.U4.P5SeamRepair.mem_seamStock_iff
#print axioms Tile.Section4.U4.P5SeamRepair.mem_seamFibre_iff
#print axioms Tile.Section4.U4.P5SeamRepair.seamFibre_eq_of_faces
#print axioms Tile.Section4.U4.P5SeamRepair.seamFibre_guide
