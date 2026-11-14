/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.P5ForkReplacementDesign
import all Init.Prelude
import all Init.Data.Option.Basic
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
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic

@[expose] public section


/-! SOURCE_ONLY / UNCOMPILED. Stage the previously reviewed design module at
Tile/Section4/U4/P5ForkReplacementDesign.lean. No production file is changed.
Fin-4 addition s+2 is the existing definition of R5ServiceInstallLayout.opp;
this file needs no import of that larger layout closure.
The bounded decisions below concern only four sides, two parities, and six
explicit semantic faces. No generated stock/table enumeration is involved.
-/
set_option autoImplicit false

namespace Tile.Section4.U4.P5ForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def oldKey (s : Fin 4) (p : Bool) : PhysicalTile 3 String := oldFork (s + 2) p
def newKey (s : Fin 4) (p : Bool) : PhysicalTile 3 String := newFork (s + 2) s p

def faceSignature (t : PhysicalTile 3 String) :=
  (t Race55Source.xm, t Race55Source.xp, t Race55Source.ym,
    t Race55Source.yp, t Race55Source.zm, t Race55Source.zp)

theorem side_zero_unchanged (p : Bool) : newKey 0 p = oldKey 0 p := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> cases p <;> decide +kernel

theorem nonzero_output_changed (s : Fin 4) (p : Bool) (hs : s ≠ 0) :
    some (seamLabel s p) ≠ oldFork (s + 2) p (outputDir (s + 2)) := by
  fin_cases s <;> cases p
  all_goals first | exact False.elim (hs rfl) | decide +kernel

theorem nonzero_key_changed (s : Fin 4) (p : Bool) (hs : s ≠ 0) :
    newKey s p ≠ oldKey s p := by
  intro h
  have hp := congrFun h (outputDir (s + 2))
  change newFork (s + 2) s p (outputDir (s + 2)) =
    oldFork (s + 2) p (outputDir (s + 2)) at hp
  rw [newFork_output] at hp
  exact nonzero_output_changed s p hs hp

theorem old_signature_injective (s t : Fin 4) (p q : Bool) :
    faceSignature (oldKey s p) = faceSignature (oldKey t q) → s = t ∧ p = q := by
  fin_cases s <;> fin_cases t <;> cases p <;> cases q <;> decide +kernel

theorem new_signature_injective (s t : Fin 4) (p q : Bool) :
    faceSignature (newKey s p) = faceSignature (newKey t q) → s = t ∧ p = q := by
  fin_cases s <;> fin_cases t <;> cases p <;> cases q <;> decide +kernel

theorem oldKey_injective (s t : Fin 4) (p q : Bool)
    (h : oldKey s p = oldKey t q) : s = t ∧ p = q :=
  old_signature_injective s t p q (congrArg faceSignature h)

theorem newKey_injective (s t : Fin 4) (p q : Bool)
    (h : newKey s p = newKey t q) : s = t ∧ p = q :=
  new_signature_injective s t p q (congrArg faceSignature h)

/-- Every nonzero-side new key differs from every old semantic key, not
only from the old key at the same side/parity. This says nothing about
unrelated installed tiles, whose exclusion remains a census obligation. -/
theorem new_old_signature_ne (s t : Fin 4) (p q : Bool) (hs : s ≠ 0) :
    faceSignature (newKey s p) ≠ faceSignature (oldKey t q) := by
  fin_cases s <;> fin_cases t <;> cases p <;> cases q
  all_goals first | exact False.elim (hs rfl) | decide +kernel

theorem newKey_ne_oldKey (s t : Fin 4) (p q : Bool) (hs : s ≠ 0) :
    newKey s p ≠ oldKey t q := by
  intro h
  exact new_old_signature_ne s t p q hs (congrArg faceSignature h)

/-- Exact physical deletion keys; side zero is deliberately excluded. -/
def Delete6 (t : PhysicalTile 3 String) : Prop :=
  ∃ (s : Fin 4) (p : Bool), s ≠ 0 ∧ t = oldKey s p

/-- `Delete6` is decidable (finite `Fin 4 × Bool` search, tile equality over six faces), so
`decide +kernel` can settle `¬ Delete6 t` for concrete tiles. -/
instance : DecidablePred Delete6 := fun t => by unfold Delete6; infer_instance

theorem delete6_oldKey_iff (s : Fin 4) (p : Bool) :
    Delete6 (oldKey s p) ↔ s ≠ 0 := by
  constructor
  · rintro ⟨t, q, ht, he⟩
    exact (oldKey_injective s t p q he).1.symm ▸ ht
  · intro hs
    exact ⟨s, p, hs, rfl⟩

/-- Frame two is retained. Terminal-source classification alone is not a
deletion criterion: the physical frame must also be different from two. -/
theorem delete6_oldFork_iff (j : Fin 4) (p : Bool) :
    Delete6 (oldFork j p) ↔ j ≠ 2 := by
  have hj : (j + 2 : Fin 4) + 2 = j := by fin_cases j <;> decide
  have hside : (j + 2 : Fin 4) ≠ 0 ↔ j ≠ 2 := by fin_cases j <;> decide
  have he : oldKey (j + 2) p = oldFork j p := by rw [oldKey, hj]
  rw [← he, delete6_oldKey_iff, hside]

end Tile.Section4.U4.P5ForkReplacementDesign

#print axioms Tile.Section4.U4.P5ForkReplacementDesign.side_zero_unchanged
#print axioms Tile.Section4.U4.P5ForkReplacementDesign.nonzero_key_changed
#print axioms Tile.Section4.U4.P5ForkReplacementDesign.oldKey_injective
#print axioms Tile.Section4.U4.P5ForkReplacementDesign.newKey_injective
#print axioms Tile.Section4.U4.P5ForkReplacementDesign.newKey_ne_oldKey
#print axioms Tile.Section4.U4.P5ForkReplacementDesign.delete6_oldFork_iff
