/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationCone
public import Tile.Section4.Round3.R5NativeSeedCerts

@[expose] public section


/-!
# Orientation: `GateFaces` from the stability of the seed

`R5StarOrientationCone.GateFaces`: at every valid singleton code, a seed tile of `S*` whose
`zp` neighbour is vacant has a nonblank face other than `zp`.

Proof.  The seed of `S*` is the emitted manifest `fullM` (`simulator_seed_raw`), which lists
two distinct trunk cells (`centreM`, `j = 0, 1`), so the cut that separates one seed position
from the rest of the seed is nontrivial.  The seed is stable at temperature `1`
(`System.seed_stable`, `simulator_temperature`), so that cut carries a positive bond `f`
leaving the position.  Its neighbour is occupied, hence `f.direction ≠ zp` (the `zp`
neighbour is vacant), and a positive bond needs a nonblank face on the tile
(`R5StarOrientationProjection.positive_faces`).

No `sorry`, `axiom` or `native_decide`; no stock or table is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationGateFaces

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock Tile.Checker.FiniteSeed
open Tile.Section4.U4
open Tile.Section4.Round3.MacroSeedR5Valid (fullM centreM trunkT mem_fullM_centre)
open Tile.Section4.Round3.MacroSeedR5Glue (moveCell move move_injective raw_ne_none_of_mem)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory R5StarConstruction.simulator

/-- The emitted seed lists two distinct occupied cells. -/
theorem two_cells (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    ∃ p₁ p₂ : Position 3, p₁ ≠ p₂ ∧
      (R5StarConstruction.simulator code hcode hseed 0 []).seed p₁ ≠ none ∧
      (R5StarConstruction.simulator code hcode hseed 0 []).seed p₂ ≠ none := by
  rw [R5StarConstruction.simulator_seed_raw]
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  let mask := input.mask hcode
  let c : ℕ → SeedCell 3 ℕ := fun j =>
    ⟨MacroSeedR5Census.pos 0 0 (-15 - (j : ℤ)), (trunkT mask j).tile⟩
  have hc : ∀ j, j < 18 → c j ∈ centreM mask := fun j hj =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hm := fun j (hj : j < 18) => raw_ne_none_of_mem
    (mem_fullM_centre (ι := R5SeedInventory.runtimeLabel) (n := code.tiles.length)
      (y₀ := input.origin) (words := input.words hcode) (hc j hj))
  refine ⟨_, _, ?_, hm 0 (by norm_num), hm 1 (by norm_num)⟩
  intro h
  have h' := move_injective _ _ h
  have h2 := congrFun h' 2
  simp [c, MacroSeedR5Census.pos] at h2

/-- **`GateFaces`.** -/
theorem gateFaces : R5StarOrientationCone.GateFaces := by
  intro code hcode hseed position t hpos hvac
  obtain ⟨q, hq, hqne⟩ : ∃ q, (R5StarConstruction.simulator code hcode hseed 0 []).seed q ≠ none ∧
      q ≠ position := by
    obtain ⟨p₁, p₂, hne, h₁, h₂⟩ := two_cells code hcode hseed
    by_cases h : p₁ = position
    · exact ⟨p₂, h₂, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨p₁, h₁, h⟩
  let side : Window 3 := fun p => decide (p ≠ position)
  have hcut : NontrivialCut (R5StarConstruction.simulator code hcode hseed 0 []).seed side := by
    refine ⟨⟨position, ?_, ?_⟩, ⟨q, hq, ?_⟩⟩
    · change _ ≠ none
      rw [hpos]; exact Option.some_ne_none _
    · simp [side]
    · simp [side, hqne]
  obtain ⟨edges, hedges, hweight⟩ :=
    (R5StarConstruction.simulator code hcode hseed 0 []).seed_stable side hcut
  rw [R5StarConstruction.simulator_temperature] at hweight
  obtain ⟨f, hf⟩ : edges.Nonempty := by
    rcases Finset.eq_empty_or_nonempty edges with h | h
    · rw [h, Finset.sum_empty] at hweight; omega
    · exact h
  obtain ⟨hfc, hfn, hpb⟩ := hedges f hf
  have hcell : f.cell = position := by simpa [side] using hfc
  obtain ⟨u, hu⟩ := exists_neighbor_tile_of_positiveBond hpb
  unfold PositiveBond faceStrength at hpb
  rw [hcell, hpos, hu, R5StarConstruction.simulator_glue] at hpb
  obtain ⟨l, hl, -⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpb
  refine ⟨f.direction, ?_, by rw [hl]; rfl⟩
  intro hz
  have hn : f.neighbor = nbr position zp := by
    change Position.translate f.direction.step f.cell = _
    rw [hcell, hz]; rfl
  rw [hn, hvac] at hu
  cases hu

end Tile.Section4.Round3.R5StarOrientationGateFaces

#print axioms Tile.Section4.Round3.R5StarOrientationGateFaces.two_cells
#print axioms Tile.Section4.Round3.R5StarOrientationGateFaces.gateFaces
