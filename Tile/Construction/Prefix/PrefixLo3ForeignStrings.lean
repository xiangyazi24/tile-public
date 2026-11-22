/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Lo3ForeignBoundary
public import Tile.Construction.Labels.StringReplaceCertificate
public import Tile.Construction.Labels.ProbeTailStringReplacePrefix
public import Tile.Construction.Return.LabelShape
public import Tile.Construction.Prefix.Lo3ForeignFrames
import all Tile.Construction.Labels.StringReplaceCertificate
import all Tile.Construction.Return.Generated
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
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.String.Lemmas.Splits
import all Init.Data.Order.Factories
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.WF
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Init.Data.Order.PackageFactories
import all Init.Data.String.Lemmas.Pattern.String.Basic
import all Init.Data.Vector.Basic
import all Init.Omega.Constraint
import all Init.Data.Option.Basic
import all Init.Data.String.Lemmas.Pattern.Basic
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Init.Data.Int.Basic
import all Init.Data.UInt.BasicAux
import all Init.Data.Iterators.Consumers.Monadic.Collect
import all Init.Omega.Coeffs
import all Init.Data.Fin.Basic
import all Init.Util
import all Init.GetElem
import all Init.Data.Iterators.Consumers.Collect

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Tile.Construction.Prefix.Q6Lo3ForeignResidual
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Labels.Inventory Tile.Construction.Prefix.Lo3ForeignFrames
open Tile.Construction.Prefix.Lo3ForeignBoundary

/-! RET side maps are justified by byte-level source-label substitution
certificates. The substitution certificate is independent of physical stock. -/

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open Tile.Construction.Labels.StringReplaceCertificate

/-- If the initial search interval is a match, replacement begins with the
replacement text, regardless of subsequent matches. -/
private theorem output_leading_prefix (pat replacement : String) (hp : pat ≠ "")
    (source : String.Slice) (pos q : source.Pos) (steps : List (SearchStep source))
    (hq : IsLongestMatchAt pat pos q) (hv : IsValidSearchFrom pat pos steps) :
    ∃ tail, output replacement steps = replacement ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos => exact False.elim (Std.not_lt_of_ge q.le_endPos hq.lt)
  | @matched steps a b hm hv =>
    exact ⟨output replacement steps, by simp [output, chunk]⟩
  | mismatched hab hn hv =>
    exact False.elim (hn _ (Std.le_refl _) hab hq.matchesAt)

/-- Replacing a nonempty initial token preserves its replacement as a prefix. -/
theorem replace_initial_prefix (pat tail replacement : String) (hp : pat ≠ "") :
    ∃ rest, (pat ++ tail).replace pat replacement = replacement ++ rest := by
  let source := (pat ++ tail).toSlice
  have he : source.copy = pat ++ tail := String.copy_toSlice
  let q := String.Slice.Pos.ofEqAppend he
  have hq : IsLongestMatchAt pat source.startPos q := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    have hc := congrArg String.toByteArray
      (String.Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq
    simpa only [← String.Slice.slice_startPos, String.Slice.toByteArray_copy_slice,
      String.Slice.offset_startPos, String.Pos.Raw.byteIdx_zero] using hc
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList source
  rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
  exact output_leading_prefix pat replacement hp source source.startPos q _ hq hv

/-! A short source prefix is enough for every FAN constructor. Keeping the
suffix abstract avoids reducing the generated state and transition spellings. -/
private def FanPre (p a : String) : Prop := ∃ rest, a = p ++ rest

private theorem FanPre.lit {p a : String} (h : p.toList <+: a.toList) : FanPre p a := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

private theorem FanPre.append {p a : String} (h : FanPre p a) (tail : String) :
    FanPre p (a ++ tail) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ tail, String.append_assoc ..⟩

/-! Each branch below reveals just the outer spelling constructor. Associativity
exposes a closed literal head; the rest, including arbitrary states, stays opaque. -/

#print axioms replace_initial_prefix
end Tile.Construction.Prefix.Q6Lo3ForeignResidual
