/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.CodeBuilderSeedDecoder
public import Tile.Construction.Family.SeedFrozenRoots

@[expose] public section


/-!
# Source-static seed classifier for A7

The eventual static bundle for the native S1 decoder is classifier-in-X,
`Tile.Construction.Seed.Closure.XEntryOnlyUp`, `Tile.Construction.Seed.Closure.SeedPortsClosed`, and
`Tile.Construction.Seed.Rooted.SeedOnGate`. The final closure X must contain the source SEED family
and be established independently of the decoder's answer. This first component identifies
the native emitted centre with one source constructor and derives its family
membership. The target code may have any number of tile types; only its seed
is required to contain the one tile expected by `seedOfSeedC`.

The spelling equation concerns the source-private downward bond only. It
does not assume stock membership or any A7 semantic conclusion. An eventual
native label-map producer must discharge this equation. Arbitrary decoder
tables have no classifier-in-X theorem.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.A7SeedStatic

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Seed.CodeBuilderSeedDecoder

/-- Only the two vertical private bonds occur on a normalized source
SEED constructor's downward face. Masks and source roles remain symbolic. -/
private theorem source_zm_label (i : Tile.Construction.Family.Seed.rawFamily.Index) (ℓ : String)
    (hℓ : GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.rawFamily.gen i)
      Tile.Checker.TreeStock.zm = some ℓ) :
    ℓ = "SEED:zm" ∨ ℓ = "SEED:zp" := by
  /- Reduce the physical `zm` face once, before unfolding any constructor. -/
  have source_tile_zm (f : Fin 6 → GluePort String) :
      Tile.Construction.Family.Seed.tile f Tile.Checker.TreeStock.zm = f (4 : Fin 6) := by
    simp [Tile.Construction.Family.Seed.tile,
      Tile.Checker.TreeStock.zm,
      Tile.Checker.TreeStock.xm,
      Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.ym,
      Tile.Checker.TreeStock.yp]

  /- Closed normalization facts.  No symbolic parent, mask, or launch tag is
     present while these definitions reduce. -/
  have normalized_bond_zm :
      Option.map Tile.Construction.Family.Seed.normalize (Tile.Construction.Family.Seed.bond 4) =
        some "SEED:zm" := by
    rfl
  have normalized_bond_zp :
      Option.map Tile.Construction.Family.Seed.normalize
          (Tile.Construction.Family.Seed.bond (Tile.Construction.Family.Seed.oppositeCode 4)) =
        some "SEED:zp" := by
    rfl

  have fin4_nat : (4 : Fin 6).val = (4 : Nat) := rfl

  rcases i with ⟨parent, mask⟩ | (⟨parent, mask, tag⟩ | mask)

  · /- `node`: side 4 is either the parent, one selected child, or blank. -/
    change Option.map Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.node parent mask Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [Tile.Construction.Family.Seed.node, source_tile_zm] at hℓ
    simp only [fin4_nat] at hℓ

    by_cases hp : parent = (4 : Fin 6)
    · subst parent
      simp only [fin4_nat] at hℓ
      simp only [if_true, normalized_bond_zp] at hℓ
      exact Or.inr (Option.some.inj hℓ).symm
    · have hside : (4 : Fin 6) ≠ parent := Ne.symm hp
      rw [if_neg hside] at hℓ
      by_cases hb :
          Nat.testBit mask.val
            (if (4 : Nat) < parent.val then
              4
            else
              4 - 1)
      · rw [if_pos hb, normalized_bond_zm] at hℓ
        exact Or.inl (Option.some.inj hℓ).symm
      · rw [if_neg hb] at hℓ
        change (none : Option String) = some ℓ at hℓ
        cases hℓ

  · /- `root`: side 4 is never the side-5 launch.  It is either the parent,
       one selected child, or blank.  In particular `tag` is never unfolded. -/
    change Option.map Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.root parent mask tag Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [Tile.Construction.Family.Seed.root, source_tile_zm] at hℓ
    simp only [fin4_nat] at hℓ

    have h45 : (4 : Nat) ≠ 5 := by decide
    rw [if_neg h45] at hℓ

    by_cases hp : parent.val = 4
    · rw [if_pos hp.symm, hp, normalized_bond_zp] at hℓ
      exact Or.inr (Option.some.inj hℓ).symm
    · rw [if_neg (Ne.symm hp)] at hℓ
      by_cases hb :
          Nat.testBit mask.val
            (if (4 : Nat) < parent.val then
              4
            else
              4 - 1)
      · rw [if_pos hb, normalized_bond_zm] at hℓ
        exact Or.inl (Option.some.inj hℓ).symm
      · rw [if_neg hb] at hℓ
        change (none : Option String) = some ℓ at hℓ
        cases hℓ

  · /- `centre`: the downward bit is either present with `bond 4`, or blank. -/
    change Option.map Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.centre mask Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [Tile.Construction.Family.Seed.centre, source_tile_zm] at hℓ
    simp only [fin4_nat] at hℓ

    by_cases hb : Nat.testBit (mask.val + 1) (4 : Nat)
    · rw [if_pos hb, normalized_bond_zm] at hℓ
      exact Or.inl (Option.some.inj hℓ).symm
    · rw [if_neg hb] at hℓ
      change (none : Option String) = some ℓ at hℓ
      cases hℓ

/-- The installed source SEED family never presents a runtime launch label
downward. Its only possible downward labels are these two private bonds. -/
theorem seedFamily_zm_label (τ : TileType 3 (GluePort String))
    (hτ : τ ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) (ℓ : String)
    (hℓ : τ Tile.Checker.TreeStock.zm = some ℓ) :
    ℓ = "SEED:zm" ∨ ℓ = "SEED:zp" := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union] at hτ
  rcases Finset.mem_union.mp hτ with hτ | hτ
  · rw [Tile.Construction.Family.Seed.seedFamily_eq] at hτ
    rcases Tile.Construction.Family.Family.mem_stock.mp hτ with ⟨i, rfl⟩
    exact source_zm_label i ℓ hℓ
  · change τ ∈ ([Tile.Construction.Family.SeedFrozenRoots.tdnRoot 0,
      Tile.Construction.Family.SeedFrozenRoots.tdnRoot 1,
      Tile.Construction.Family.SeedFrozenRoots.oddRoot 0,
          Tile.Construction.Family.SeedFrozenRoots.oddRoot 1].toFinset) at hτ
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl | rfl
    all_goals
      change some "SEED:zm" = some ℓ at hℓ
      exact Or.inl (Option.some.inj hℓ).symm

#print axioms seedFamily_zm_label

end Tile.Construction.Seed.A7SeedStatic
