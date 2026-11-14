/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralOriginBoundary
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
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
import all Mathlib.Data.Finset.Empty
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
import all Init.Data.Fin.Basic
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


/-! BGATE's source ports are closed boundary strings in every physical frame. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralBgateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.R5Inventory
open DelayStructuralCore DelayStructuralSpelling DelayStructuralFrameExclusion
open DelayStructuralCore DelayStructuralSpelling
open DelayStructuralInventoryWrappers DelayStructuralOriginExclusion
open DelayStructuralOriginBoundary

theorem sourceKey_closed (j : Fin 4) (e : Direction 3) (s : String)
    (hs : FrozenBgateFrames.sourceKey j e = some s) : ∃ a, s = a ++ "]" := by
  simp only [FrozenBgateFrames.sourceKey,FamiliesSmall.mk] at hs
  split_ifs at hs <;> cases hs
  · exact ⟨"c43-r1-RET:ret[D,gate",rfl⟩
  · exact ⟨"c43-r1-BF" ++ toString (FrozenBgateFrames.bfIndex j) ++
      ":north[north17[base,lo[e,e:kH.sel,3]]",by
        simp [FrozenBgateFrames.bfLaunch,String.append_assoc]⟩

theorem sourceKey_no_internal_face (j : Fin 4)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    FrozenBgateFrames.sourceKey j e ≠ some (spell g) := by
  intro h
  obtain ⟨a,ha⟩ := sourceKey_closed j e _ h
  exact query_ne_closed_port hq a ha

/-- The actual catalogue selects the plain source at zero and its frozen image
at other frames. Both cases follow source semantics without stock evaluation. -/
theorem bgate_no_internal_member (j : Fin 4)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.bgate j)).fibre e (some (spell g))) : False := by
  by_cases hj : j = 0
  · subst j
    change t ∈ FamiliesSmall.bgateFamily.fibre e (some (spell g)) at ht
    obtain ⟨hs,hf⟩ := Family.mem_fibre.mp ht
    rw [FamiliesSmall.bgateFamily,Family.stock_ofList] at hs
    simp only [List.mem_toFinset,List.mem_singleton] at hs
    subst t
    exact sourceKey_no_internal_face 0 hq hf
  · have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    change t ∈ (if j.val = 0 then FamiliesSmall.bgateFamily else
      FrozenBgateFrames.family j).fibre e (some (spell g)) at ht
    rw [if_neg hn] at ht
    have he := frozenFrame_family_fibre_empty j
      (Family.ofList [FrozenBgateFrames.sourceKey j]) hj hq
    change (FrozenBgateFrames.family j).fibre e (some (spell g)) = ∅ at he
    rw [he] at ht
    exact Finset.notMem_empty t ht

def OutsideBgate : Fam → Prop
  | .bgate _ => False
  | _ => True

#print axioms sourceKey_closed
#print axioms sourceKey_no_internal_face
#print axioms bgate_no_internal_member
end Tile.Section4.U4.DelayStructuralBgateExclusion
