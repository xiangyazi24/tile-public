/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.OriginExclusion
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Init.Data.Repr
import all Init.Core
import all Init.Data.String.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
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
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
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
import all Mathlib.Algebra.GroupWithZero.Defs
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
import all Mathlib.Algebra.Ring.Nat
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
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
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
import all Init.Data.Nat.Basic

@[expose] public section


/-! Source-shaped gate and seal ports finish the origin-family residual.
Internal DELAY labels end in their mode; untagged boundary ports end in a
closing bracket, while tagged ports retain the disjoint origin prefix. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.OriginBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.FrameExclusion
open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.InventoryWrappers Tile.Construction.Passes.Delay.OriginExclusion

/-- An unframed closed boundary port cannot have the DELAY mode suffix. -/
theorem query_ne_closed_port {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (s : String) : spell g ≠ s ++ "]" := by
  obtain ⟨stem,μ,hs⟩ := query_spell_mode_suffix hq
  rw [hs]
  intro h
  have hp := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_suffix_inj
    stem (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) s "]" (by cases μ <;> decide) h
  cases μ <;> simp [Tile.Construction.Passes.Delay.WestSpelling.modeSpell] at hp

/-- The origin rotation uses the same label suffix as Tile.Construction.Frames.Frozen. -/
theorem origin_frame_label_eq (j : Fin 4) (s : String) :
    Tile.Construction.Family.OriginE.frameLabel j s = Tile.Construction.Frames.Frozen.label j
        s := by
  by_cases hj : j.val = 0 <;>
    simp [Tile.Construction.Family.OriginE.frameLabel,Tile.Construction.Frames.Frozen.label,
        Tile.Construction.Frames.Frozen.suffix,hj,String.append_assoc]

/-- The origin gate's BF launch uses the inverse-frame side, as in the source. -/
def gateHead (j : Fin 4) : String :=
  ("c43-r1-BF" ++ toString ((4 - j.val) % 4) ++
    ":north[north17[base,lo[o,o:kH.sel,3]]") ++ "]"

/-- Classify the two source gate ports. The four branches below are exactly
the four physical frame clauses of gateTile; no stock rows are inspected. -/
theorem gate_face_classification (j : Fin 4) (e : Direction 3) (s : String)
    (hs : Tile.Construction.Family.OriginE.gateTile j e = some s) :
    s.toList.take 1 = ['W'] ∨ s = Tile.Construction.Family.OriginE.frameLabel j (gateHead j) := by
  fin_cases j <;>
    simp only [Tile.Construction.Family.OriginE.gateTile,Tile.Construction.Family.OriginE.mk]
        at hs <;>
    split_ifs at hs <;> cases hs <;>
    simp [gateHead,Tile.Construction.Family.OriginE.frameLabel,String.toList_append] <;> rfl

#print axioms gate_face_classification
#print axioms query_ne_closed_port
#print axioms origin_frame_label_eq
end Tile.Construction.Passes.Delay.OriginBoundary
