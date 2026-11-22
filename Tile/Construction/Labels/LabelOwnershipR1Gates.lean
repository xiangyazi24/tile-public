/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.LabelOwnershipCore
public import Tile.Construction.Frames.FrozenBgateSides
public import Tile.Construction.Labels.PartialCatalog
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


/-! Source gate grammars. The two grammar productions are the RET input
and SELECT launch spellings from the gate source, with frame and side parameters.
No stock enumeration or label-type decision procedure is used. -/

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- The ordinary gate has a framed RET input and a framed SELECT launch. -/
def allows (j : Fin 4) (_e : Direction 3) (l : String) : Prop :=
  l = Tile.Construction.Frames.Frozen.label j "c43-r1-RET:ret[D,gate]" ∨
  l = Tile.Construction.Frames.Frozen.label j (Tile.Construction.Frames.FrozenBgate.bfLaunch j)

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- The side gate replaces its input with the side-specific RET wire. Its
unchanged faces retain the ordinary total-frame grammar as an upper bound. -/
def sideAllows (side outer : Fin 4) (e : Direction 3) (l : String) : Prop :=
  (e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer ∧
    l = Tile.Construction.Frames.FrozenBgateSides.inputLabel side outer) ∨
  (e ≠ Tile.Construction.Frames.FrozenBgateSides.inputDir side outer ∧
    allows (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer) e l)

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

#print axioms sound
#print axioms zero_sound
#print axioms side_sound

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

#print axioms installed_sound
#print axioms installed_side_sound

end Tile.Construction.Labels.LabelOwnershipR1Gates
