/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ApexSeamRepair
import all Init.Data.List.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.Option.Basic
import all Init.Data.Repr
import all Init.Prelude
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
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Bool
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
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
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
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
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Init.Core

@[expose] public section


/-!
# P5 repair: neither the deleted nor the inserted fork keys carry a CBP (`c43-r1-BF`) label

The SELECT exhaustion (`Tile.Construction.Labels.SelExhaustion`) reads receivers of a BF label
(`BFNs`: `c43-r1-BF` prefix) as a fibre of the old inventory. After the P5 key replacement the
installed stock is `r5InventorySeam`. That fibre is unchanged when no deleted key (`oldFork j p`,
`j ≠ 2`) and no inserted key (`seamFork j p`, `j ≠ 2`) carries the label on the queried face.
These are the two side conditions of `r5InventorySeam_fibre_eq`.

This module proves the stronger face fact for all frames, parities and faces: no face label of
`oldFork j p` or `seamFork j p` begins with `c43-r1-BF`. Each statement is one kernel check over
the 4 × 2 × 6 faces (`decide +kernel`, no `native_decide`).
-/

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The CBP namespace head `c43-r1-BF`, as characters. -/
abbrev bfChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F']

theorem oldFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (oldFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

theorem seamFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (seamFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

private theorem not_prefix_of_take9 (l : String)
    (h : (some l).all (fun l => l.toList.take 9 != bfChars) = true) :
    ¬ bfChars <+: l.toList := by
  intro hp
  simp only [Option.all_some, bne_iff_ne, ne_eq] at h
  apply h
  exact (List.prefix_iff_eq_take.mp hp).symm

/-- **No face of a deleted key is in the CBP namespace.** -/
theorem oldFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : oldFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := oldFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

/-- **No face of an inserted seam key is in the CBP namespace.** -/
theorem seamFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : seamFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := seamFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

end Tile.Construction.FrameZero.ApexSeamRepair

#print axioms Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF
#print axioms Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF
