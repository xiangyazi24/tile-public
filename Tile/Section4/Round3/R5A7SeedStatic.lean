/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CodeBuilderSeedDecoder
public import Tile.Section4.U4.FamilySeedV7g

@[expose] public section


/-!
# Source-static seed classifier for A7

The eventual static bundle for the native S1 decoder is classifier-in-X,
`R5SeedClosure.XEntryOnlyUp`, `R5SeedClosure.SeedPortsClosed`, and
`R5SeedRooted.SeedOnGate`. The final closure X must contain the source SEED family and be established
independently of the decoder's answer. This first component identifies
the native emitted centre with one source constructor and derives its family
membership. The target code may have any number of tile types; only its seed
is required to contain the one tile expected by `seedOfSeedC`.

The spelling equation concerns the source-private downward bond only. It
does not assume stock membership or any A7 semantic conclusion. An eventual
native label-map producer must discharge this equation. Arbitrary decoder
tables have no classifier-in-X theorem.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5A7SeedStatic

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5CodeBuilderSeedDecoder

/-- The source centre with its downward child is exactly the emitted native
SEEDC. Its mask is the single downward bit of the six-face source constructor. -/
theorem seedCTile_eq_source_centre (ι : ℕ × Fin 4 → String)
    (hdown : ι (4, 0) = "SEED:zm") :
    GlueLift.liftTile FamilySeed.normalize (FamilySeed.centre ⟨15, by decide⟩) =
      seedCTile ι := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> try rfl
  change some (FamilySeed.normalize "SEED:zm") = some (ι (4, 0))
  rw [hdown]
  rfl

/-- One explicit source constructor supplies membership in the installed
SEED family; the stock is never enumerated. -/
theorem seedCTile_mem_seedFamily (ι : ℕ × Fin 4 → String)
    (hdown : ι (4, 0) = "SEED:zm") :
    seedCTile ι ∈ FamilySeedV7g.seedFamily.stock := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union]
  apply Finset.mem_union_left
  rw [FamilySeed.seedFamily_eq]
  apply Family.mem_stock.mpr
  refine ⟨.inr (.inr ⟨15, by decide⟩), ?_⟩
  exact seedCTile_eq_source_centre ι hdown

/-- Native seed classification implies actual source-family membership,
uniformly in the number of target tile types and all other label spellings. -/
theorem seed_classifier_in_seedFamily (code : CanonicalTargetCode 2)
    (hseed : code.seed.length = 1) (ι : ℕ × Fin 4 → String)
    (hdown : ι (4, 0) = "SEED:zm")
    (τ : TileType 3 (GluePort String)) (t : TileType 2 (GluePort code.Label))
    (hdecode : seedOfSeedC code hseed ι τ = some t) :
    τ ∈ FamilySeedV7g.seedFamily.stock := by
  unfold seedOfSeedC at hdecode
  split at hdecode
  · rename_i hcentre
    rw [hcentre]
    exact seedCTile_mem_seedFamily ι hdown
  · cases hdecode

/-- Only the two vertical private bonds occur on a normalized source
SEED constructor's downward face. Masks and source roles remain symbolic. -/
private theorem source_zm_label (i : FamilySeed.rawFamily.Index) (ℓ : String)
    (hℓ : GlueLift.liftTile FamilySeed.normalize (FamilySeed.rawFamily.gen i)
      Tile.Checker.TreeStock.zm = some ℓ) :
    ℓ = "SEED:zm" ∨ ℓ = "SEED:zp" := by
  /- Reduce the physical `zm` face once, before unfolding any constructor. -/
  have source_tile_zm (f : Fin 6 → GluePort String) :
      FamilySeed.tile f Tile.Checker.TreeStock.zm = f (4 : Fin 6) := by
    simp [FamilySeed.tile,
      Tile.Checker.TreeStock.zm,
      Tile.Checker.TreeStock.xm,
      Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.ym,
      Tile.Checker.TreeStock.yp]

  /- Closed normalization facts.  No symbolic parent, mask, or launch tag is
     present while these definitions reduce. -/
  have normalized_bond_zm :
      Option.map FamilySeed.normalize (FamilySeed.bond 4) =
        some "SEED:zm" := by
    rfl
  have normalized_bond_zp :
      Option.map FamilySeed.normalize
          (FamilySeed.bond (FamilySeed.oppositeCode 4)) =
        some "SEED:zp" := by
    rfl

  have fin4_nat : (4 : Fin 6).val = (4 : Nat) := rfl

  rcases i with ⟨parent, mask⟩ | (⟨parent, mask, tag⟩ | mask)

  · /- `node`: side 4 is either the parent, one selected child, or blank. -/
    change Option.map FamilySeed.normalize
      (FamilySeed.node parent mask Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [FamilySeed.node, source_tile_zm] at hℓ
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
    change Option.map FamilySeed.normalize
      (FamilySeed.root parent mask tag Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [FamilySeed.root, source_tile_zm] at hℓ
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
    change Option.map FamilySeed.normalize
      (FamilySeed.centre mask Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [FamilySeed.centre, source_tile_zm] at hℓ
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
    (hτ : τ ∈ FamilySeedV7g.seedFamily.stock) (ℓ : String)
    (hℓ : τ Tile.Checker.TreeStock.zm = some ℓ) :
    ℓ = "SEED:zm" ∨ ℓ = "SEED:zp" := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union] at hτ
  rcases Finset.mem_union.mp hτ with hτ | hτ
  · rw [FamilySeed.seedFamily_eq] at hτ
    rcases Family.mem_stock.mp hτ with ⟨i, rfl⟩
    exact source_zm_label i ℓ hℓ
  · change τ ∈ ([FamilySeedV7g.tdnRoot 0, FamilySeedV7g.tdnRoot 1,
      FamilySeedV7g.oddRoot 0, FamilySeedV7g.oddRoot 1].toFinset) at hτ
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl | rfl
    all_goals
      change some "SEED:zm" = some ℓ at hℓ
      exact Or.inl (Option.some.inj hℓ).symm

#print axioms seedCTile_eq_source_centre
#print axioms seedCTile_mem_seedFamily
#print axioms seed_classifier_in_seedFamily
#print axioms seedFamily_zm_label

end Tile.Section4.Round3.R5A7SeedStatic
