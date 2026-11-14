/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5PartialCatalog
public import Tile.Section4.Round3.Q6StructuralStringLo3
import all Init.Prelude
import all Mathlib.Data.Fintype.Defs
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
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Init.Data.Zero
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
import all Init.Data.List.Sublist
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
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
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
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

@[expose] public section


/-! Frame-zero Q6D contributes only its odd HEAD landing key to an odd LO3
query. That key already belongs to the structural odd station component of
installed frame-zero Z10B. Only the two literal replacement keys are inspected. -/

set_option autoImplicit false

namespace Tile.Section4.U4.R5Q6Lo3Q6DAbsorption

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralSpelling

/-- The odd replacement key is the HEAD station's LU tile, for either bit. -/
theorem q6d_head_duplicate (b : Bool) :
    FamiliesSmall.q6dKeys[1] = physicalSpell (readerTile true .head b .lu) := by
  cases b <;> decide +kernel

/-- Parity is separated before the arbitrary state-name suffix is inspected. -/
private theorem even_odd_prefix_ne (a b : String) : "e" ++ a ≠ "o" ++ b := by
  intro he
  have hl := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at hl
  change 'e' :: a.toList = 'o' :: b.toList at hl
  exact (by decide : ('e' : Char) ≠ 'o') (List.cons.inj hl).1

private theorem q6d_even_label_ne (tail : String) :
    "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,3]]]" ≠
      "c43-r1-north[north17[base," ++ ("lo[" ++ ("o" ++ tail)) := by
  intro he
  have hprefix :
      "c43-r1-north[north17[base," ++ ("lo[" ++ ("e" ++ ",e:kQ6SER.HEAD,3]]]")) =
      "c43-r1-north[north17[base," ++ ("lo[" ++ ("o" ++ tail)) := he
  have hport := (String.append_right_inj "c43-r1-north[north17[base,").mp hprefix
  have hparity := (String.append_right_inj "lo[").mp hport
  exact even_odd_prefix_ne ",e:kQ6SER.HEAD,3]]]" tail hparity

/-- An even replacement label cannot receive an odd structural LO3 query. -/
theorem q6d_even_rejects_lo3 (s : State) :
    FamiliesSmall.q6dKeys[0] zm ≠
      some (labelSpell (.north (.lo true s 3))) := by
  intro he
  have hstr : "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,3]]]" =
      labelSpell (.north (.lo true s 3)) := Option.some.inj he
  dsimp only [labelSpell, northPortSpell, northBase, paritySpell] at hstr
  exact q6d_even_label_ne
    ("," ++ (stateSpell true s ++ ("," ++ (toString (3 : Nat) ++ ("]" ++ "]]")))))
    (by simpa only [if_true, String.append_assoc] using hstr)

#print axioms q6d_head_duplicate
#print axioms q6d_even_rejects_lo3
end Tile.Section4.U4.R5Q6Lo3Q6DAbsorption
