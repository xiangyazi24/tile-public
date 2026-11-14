/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.P5SeamCatalog
import all Init.Prelude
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
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-!
# Apex receiving fibres are unchanged by the six-key seam repair

Adapted from the archived additive candidate with source API pin:
cfaf0f1e7219a8b11180b141f956be6d5fcc8fa3.

Each of the two literal tables has 48 relevant entries: six physical keys
times four receiving sides times two receiving parities. The 16 frame-two
branches are contradictory premises, not stock computations.

The finite checks use the actual physical old/seam keys, receiving direction,
and String labels. In particular, old guide and north faces are not silently
replaced by side-tagged RACE55 spellings. The generic transfer retains the
existing catalog theorem's installed-old-key premise. It proves equality with
the old entire inventory fibre, not that either fibre is a singleton.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5CensusSeamTransfer

open Tile.Section4.U4

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open P5ForkReplacementDesign P5SeamRepair

/-- None of the six deleted physical keys carries the apex receiving label.
The finite check includes cross-side and cross-parity cases; frame two is
excluded because it is not deleted. -/
theorem oldFork_apex_receiving_ne (j : Fin 4) (q : Bool)
    (s : Fin 4) (p : Bool) (hj : j ≠ 2) :
    oldFork j q (outputDir (s + 2)).opposite ≠ some (seamLabel s p) := by
  fin_cases j <;> fin_cases s <;> cases q <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel

/-- None of the six inserted seam keys carries the apex receiving label.
This checks the direction convention independently: an inserted key on the
queried output face has the opposite side tag, not the queried side tag. -/
theorem seamFork_apex_receiving_ne (j : Fin 4) (q : Bool)
    (s : Fin 4) (p : Bool) (hj : j ≠ 2) :
    seamFork j q (outputDir (s + 2)).opposite ≠ some (seamLabel s p) := by
  fin_cases j <;> fin_cases s <;> cases q <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel

/-- The repair preserves the entire old apex receiving fibre for any catalog
containing the six old keys. The old fibre's singleton census remains separate. -/
theorem seamFibre_apex_eq (I : Inventory String)
    (hold : ∀ j q, j ≠ 2 → oldFork j q ∈ I.stock)
    (s : Fin 4) (p : Bool) :
    (mapInventory seamRepairAll I).fibre (outputDir (s + 2)).opposite
        (some (seamLabel s p)) =
      I.fibre (outputDir (s + 2)).opposite (some (seamLabel s p)) := by
  exact seamFibre_eq_of_faces I hold (outputDir (s + 2)).opposite
    (some (seamLabel s p))
    (fun j q hj => oldFork_apex_receiving_ne j q s p hj)
    (fun j q hj => seamFork_apex_receiving_ne j q s p hj)

/-- The actual RACE55 apex head cannot be one of the deleted keys: its
receiving face carries the seam label, while every deleted key excludes it. -/
theorem apex_not_Delete6 (s : Fin 4) (p : Bool) :
    ¬ Delete6 (apexHead s p) := by
  intro hd
  obtain ⟨j, q, hj, heq⟩ := (delete6_iff (apexHead s p)).mp hd
  have hface := (seamFork_bonds_apexHead s p).2
  rw [heq] at hface
  exact oldFork_apex_receiving_ne j q s p hj hface

/-- Aggregate seam replacement leaves every apex head physically unchanged. -/
theorem seamRepairAll_apexHead (s : Fin 4) (p : Bool) :
    seamRepairAll (apexHead s p) = apexHead s p :=
  seamRepairAll_of_not_delete6 (apexHead s p) (apex_not_Delete6 s p)

/-- Aggregate replacement preserves the entire apex receiving fibre even when
some deleted keys were absent. Neither an excluded old key nor its image can
contribute to this fibre; every other physical tile is fixed. -/
theorem seamFibre_apex_eq_without_installation (I : Inventory String)
    (s : Fin 4) (p : Bool) :
    (mapInventory seamRepairAll I).fibre (outputDir (s + 2)).opposite
        (some (seamLabel s p)) =
      I.fibre (outputDir (s + 2)).opposite (some (seamLabel s p)) := by
  classical
  ext t
  rw [Inventory.mem_fibre, stock_mapInventory, Finset.mem_image, Inventory.mem_fibre]
  constructor
  · rintro ⟨⟨u, hu, heq⟩, hface⟩
    by_cases hd : Delete6 u
    · obtain ⟨j, q, hj, rfl⟩ := (delete6_iff u).mp hd
      rw [seamRepairAll_oldFork] at heq
      rw [← heq] at hface
      exact False.elim (seamFork_apex_receiving_ne j q s p hj hface)
    · rw [seamRepairAll_of_not_delete6 u hd] at heq
      subst t
      exact ⟨hu, hface⟩
  · rintro ⟨ht, hface⟩
    have hd : ¬ Delete6 t := by
      intro hdel
      obtain ⟨j, q, hj, rfl⟩ := (delete6_iff t).mp hdel
      exact oldFork_apex_receiving_ne j q s p hj hface
    exact ⟨⟨t, ht, seamRepairAll_of_not_delete6 t hd⟩, hface⟩

end Tile.Section4.Round3.P5CensusSeamTransfer

#print axioms Tile.Section4.Round3.P5CensusSeamTransfer.oldFork_apex_receiving_ne

#print axioms Tile.Section4.Round3.P5CensusSeamTransfer.seamFork_apex_receiving_ne

#print axioms Tile.Section4.Round3.P5CensusSeamTransfer.seamFibre_apex_eq

#print axioms Tile.Section4.Round3.P5CensusSeamTransfer.apex_not_Delete6

#print axioms Tile.Section4.Round3.P5CensusSeamTransfer.seamRepairAll_apexHead

#print axioms Tile.Section4.Round3.P5CensusSeamTransfer.seamFibre_apex_eq_without_installation
