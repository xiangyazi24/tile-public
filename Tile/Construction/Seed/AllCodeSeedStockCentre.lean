/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.ApexSeamSeedPreservation
public import Tile.Construction.Seed.Inventory
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Init.Data.Fin.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-! Every emitted centre key belongs to the actual source SEED family,
for every productive-side mask. Membership uses explicit source constructors. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.AllCodeSeedStockCentre
open Tile.ATAM Tile.Geometry
open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue
open Tile.Construction.Seed.Inventory

/-- Four horizontal child bits of the source hub node. -/
def hubMask (mask : Fin 4 → Bool) : Fin 32 :=
  Fin.ofNat 32 ((if mask 1 then 1 else 0) + (if mask 3 then 2 else 0) +
    (if mask 2 then 4 else 0) + (if mask 0 then 8 else 0))

/-- The emitted hub is the source node with parent above and the selected children. -/
theorem hub_source (mask : Fin 4 → Bool) :
    mapTile (runtimeLabel ∘ sideLabel 0) (hubE mask).tile =
      GlueLift.liftTile Tile.Construction.Family.Seed.normalize
          (Tile.Construction.Family.Seed.node 5 (hubMask mask)) := by
  cases h0 : mask 0 <;> cases h1 : mask 1 <;>
    cases h2 : mask 2 <;> cases h3 : mask 3 <;>
    funext d <;> rcases d with ⟨axis, sign⟩ <;> fin_cases axis <;> cases sign <;>
    simp only [hubE, hubMask, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- One source centre supplies the downward-facing SEEDC. -/
theorem seedc_source : mapTile (runtimeLabel ∘ sideLabel 0) seedcE.tile =
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.centre 15) := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- The vertical trunk is the node with parent above and child below. -/
theorem trunk_source : mapTile (runtimeLabel ∘ sideLabel 0) trunkE.tile =
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.node 5 16) := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

private theorem base_mem (i : Tile.Construction.Family.Seed.rawFamily.Index) :
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.rawFamily.gen i) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  change _ ∈ (Tile.Construction.Family.Seed.seedFamily.union
      Tile.Construction.Family.SeedFrozenRoots.tdnRoots).stock
  rw [Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Seed.seedFamily_eq]
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩

/-- Every centre tile is supplied by the actual source SEED constructors. -/
theorem centre_seed_stock (mask : Fin 4 → Bool) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : t ∈ centreTiles mask) :
    mapTile (runtimeLabel ∘ sideLabel 0) t ∈
        Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  simp only [centreTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [seedc_source]
    exact base_mem (.inr (.inr 15))
  · rw [trunk_source]
    exact base_mem (.inl (5, 16))
  · rw [hub_source]
    exact base_mem (.inl (5, hubMask mask))

-- Keep the finite inventory abstract during transport; no stock enumeration is needed.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- A centre key has an original-catalog generator witness. The platform
conversion below additionally proves that this source seed key survives the
physical P5 replacement, without normalizing the finite inventory. -/
theorem hstockC (mask : Fin 4 → Bool) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : t ∈ centreTiles mask) :
    ∃ f, ∃ i : (Tile.Construction.Labels.Inventory.r5Inventory.family f).Index,
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).gen i =
        mapTile (runtimeLabel ∘ sideLabel 0) t := by
  apply Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp
  exact @Tile.Construction.Seed.Inventory.seed_mem_inventory
    (mapTile (runtimeLabel ∘ sideLabel 0) t) (centre_seed_stock mask t ht)

/-- Exact conversion from original-catalog generator witnesses to the repaired
centre-stock argument consumed by codeDataOfSeed. Source seed preservation
discharges the replacement side condition; both stocks remain abstract. -/
theorem hstockC_input (mask : Fin 4 → Bool) :
    (∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet) ↔
    (∀ t ∈ centreTiles mask, ∃ f, ∃ i : (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).Index,
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).gen i =
        mapTile (runtimeLabel ∘ sideLabel 0) t) := by
  constructor
  · intro _ t ht
    exact hstockC mask t ht
  · intro h t ht
    exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _
      (Tile.Construction.Family.Inventory.mem_stock_iff_gen.mpr (h t ht))
      (Tile.Construction.Seed.ApexSeamSeedPreservation.seed_not_delete6 _
          (centre_seed_stock mask t ht))

#print axioms centre_seed_stock
#print axioms hstockC
#print axioms hstockC_input
end Tile.Construction.Seed.AllCodeSeedStockCentre
