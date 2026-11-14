/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5Q6Lo3Q6DAbsorption
public import Tile.Section4.U4.DelayStructuralSpellingFields
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Init.Prelude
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
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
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
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Core

@[expose] public section


/-! Uniform physical-frame and origin-prefix exclusions for the installed odd
Q6SER LO3 receiver. These arguments inspect label grammar, never stock rows. -/
set_option autoImplicit false
namespace Tile.Section4.U4.R5Q6Lo3ForeignFrames
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3 Q6StructuralState Q6StructuralReader Q6StructuralSpelling
open R5Inventory

/-- The receiver spelling under examination, with an arbitrary source state. -/
def query (s : State) : String := labelSpell (.north (.lo true s 3))

/-- The query's final bracket separates it from every nonzero frozen frame. -/
theorem query_ne_frozen (s : State) (j : Fin 4) (hj : j ≠ 0) (a : String) :
    query s ≠ FrozenFrames.label j a := by
  have hshape : ∃ stem : String, query s = stem ++ "]" := by
    refine ⟨("c43-r1-north[north17[base," ++
      ("lo[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
        toString (3 : Nat) ++ "]")) ++ "]", ?_⟩
    dsimp only [query, labelSpell, northPortSpell, northBase]
    simp only [String.append_assoc]
    rfl
  obtain ⟨stem, hs⟩ := hshape
  rw [hs]
  intro he
  fin_cases j
  · exact hj rfl
  · have hn : Nat.repr 1 = "1" := by decide
    have he' : stem ++ "]" = (a ++ "@F") ++ "1" := by
      simpa [FrozenFrames.label, FrozenFrames.suffix, hn, String.append_assoc] using he
    have hf := DelayStructuralSpellingFields.string_fixed_suffix_inj
      stem "]" (a ++ "@F") "1" (by decide) he'
    have hc := hf.2
    contradiction
  · have hn : Nat.repr 2 = "2" := by decide
    have he' : stem ++ "]" = (a ++ "@F") ++ "2" := by
      simpa [FrozenFrames.label, FrozenFrames.suffix, hn, String.append_assoc] using he
    have hf := DelayStructuralSpellingFields.string_fixed_suffix_inj
      stem "]" (a ++ "@F") "2" (by decide) he'
    have hc := hf.2
    contradiction
  · have hn : Nat.repr 3 = "3" := by decide
    have he' : stem ++ "]" = (a ++ "@F") ++ "3" := by
      simpa [FrozenFrames.label, FrozenFrames.suffix, hn, String.append_assoc] using he
    have hf := DelayStructuralSpellingFields.string_fixed_suffix_inj
      stem "]" (a ++ "@F") "3" (by decide) he'
    have hc := hf.2
    contradiction

/-- All stock images under a nonzero frozen frame have empty query fibre. -/
theorem frozen_fibre_empty (F : Family String) (j : Fin 4) (hj : j ≠ 0) (s : State) :
    (FrozenFrames.family j F).fibre zm (some (query s)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  rw [FrozenFrames.stock_family] at hs
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp hf
  exact query_ne_frozen s j hj a ha.symm

private theorem first_character_append (s t : String)
    (h : s.toList.take 1 = ['c']) : (s ++ t).toList.take 1 = ['c'] := by
  rw [String.toList_append]
  cases hs : s.toList with
  | nil =>
    simp only [hs, List.take_nil] at h
    cases h
  | cons a rest =>
    simpa only [hs, List.cons_append, List.take_succ_cons, List.take_zero] using h

/-- Origin tagging has a distinct initial character, retained in all frames. -/
theorem query_ne_origin (s : State) (j : Fin 4) (a : String) :
    query s ≠ FamilyOriginE.frameLabel j (FamilyOriginE.tag a) := by
  have hprefix : (query s).toList.take 1 = ['c'] := by
    dsimp only [query, labelSpell, northPortSpell, northBase]
    repeat (apply first_character_append)
    rfl
  intro h
  have hc := congrArg (fun x : String => x.toList.take 1) h
  rw [hprefix] at hc
  by_cases hj : j.val = 0 <;>
    simp [FamilyOriginE.frameLabel, FamilyOriginE.tag, hj,
      String.toList_append] at hc

/-- Prefix exclusion applies to arbitrary source families before origin transport. -/
theorem origin_fibre_empty (F : Family String) (j : Fin 4) (s : State) :
    ((F.map (GlueLift.liftTile FamilyOriginE.tag)).map
      (FamilyOriginE.rotate j)).fibre zm (some (query s)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  rw [Family.stock_map, Family.stock_map] at hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
  simp only [FamilyOriginE.rotate, GlueLift.liftTile_apply, Option.map_map] at hf
  obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp hf
  exact query_ne_origin s j a ha.symm

#print axioms origin_fibre_empty
end Tile.Section4.U4.R5Q6Lo3ForeignFrames
