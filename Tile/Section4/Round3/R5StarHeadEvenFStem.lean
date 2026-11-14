/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ForeignLabelCensusHard
public import Tile.Section4.Round3.Q6StructuralSpelling
public import Lean.Elab.Tactic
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
import all Init.Data.Option.BasicAux
import all Mathlib.Data.Finset.Insert
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Init.Meta.Defs
import all Std.Data.DTreeMap.Internal.Queries
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.BitVec.BasicAux
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Data.List.Basic
import all Init.Tactics
import all Init.Data.ToString.Name
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Ord.String
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Init.Data.Hashable
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Std.Data.TreeMap.Basic
import all Init.Control.StateRef
import all Init.Data.Format.Basic
import all Mathlib.Algebra.Order.Ring.Nat
import all Init.System.IOError
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.Data.Iterators.PostconditionMonad
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Classical
import all Init.Dynamic
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Iterators.Combinators.Monadic.FilterMap
import all Std.Data.DTreeMap.Internal.Operations
import all Init.Control.Reader
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Std.Data.DTreeMap.Internal.Def
import all Init.Coe
import all Init.System.IO
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Ord.UInt
import all Init.Data.Iterators.Consumers.Monadic.Collect
import all Std.Data.DHashMap.Internal.Defs
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Std.Data.HashMap.Basic
import all Mathlib.Data.Nat.Cast.Defs
import all Init.Data.Format.Instances
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Std.Data.DHashMap.Raw
import all Init.Data.Fin.Basic
import all Std.Data.DHashMap.Basic
import all Init.Data.Nat.Power2.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Std.Data.DTreeMap.Basic
import all Init.System.ST
import all Mathlib.Logic.Equiv.Defs
import all Init.Data.Iterators.Combinators.FilterMap
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic
import all Init.Core
import all Std.Data.DHashMap.RawDef
import all Init.Data.Iterators.Consumers.Collect

@[expose] public section


/-!
# Even ordinary HEAD exclusion: constructor-prefix infrastructure

Source-only draft against xiangyazi24/tile at
8378e6d1f28c0c328a8b194865de5360be54059c. Not elaborated or compiled.

A witness is one differing character in a fixed source spelling prefix.
The literal tactic inspects only the literal at its goal. It emits reflexive
character projections and an arithmetic disequality proof; it does not inspect
any family, inventory, state table, or tile catalog.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadEvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4

/-- The actual even ordinary HEAD reader output, before a physical frame tag. -/
def evenHead : String :=
  Q6StructuralSpelling.labelSpell (.north (.ln false .head 0))

/-- A source spelling projection; the target is not replaced by an unrelated literal. -/
theorem evenHead_literal :
    evenHead = "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]" := by
  change
    ("c43-r1-north[north17[base," ++
      ("ln[" ++ "e" ++ "," ++ ("e" ++ ":k" ++ "Q6SER.HEAD") ++ "," ++
        "0" ++ "]")) ++ "]]" =
      "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"
  rfl

/-- A fixed source character differs from the corresponding target character. -/
def Stem (s : String) : Prop :=
  ∃ n x y : Nat,
    (s.toList[n]?).map Char.toNat = some x ∧
    (evenHead.toList[n]?).map Char.toNat = some y ∧ x ≠ y

abbrev Pre := Stem

theorem Stem.intro {s : String} (n x y : Nat)
    (hs : (s.toList[n]?).map Char.toNat = some x)
    (hq : (evenHead.toList[n]?).map Char.toNat = some y)
    (hne : x ≠ y) : Stem s := ⟨n, x, y, hs, hq, hne⟩

theorem Stem.lit {s : String} (h : Pre s) : Stem s := h

theorem Stem.pre {s : String} (h : Stem s) : Pre s := h

private theorem entry_append (xs ys : List Char) (n x : Nat)
    (h : (xs[n]?).map Char.toNat = some x) :
    ((xs ++ ys)[n]?).map Char.toNat = some x := by
  induction xs generalizing n with
  | nil => simp at h
  | cons c xs ih =>
    cases n with
    | zero => exact h
    | succ n => exact ih n h

/-- A frame suffix, mode suffix, or arbitrary right continuation preserves a witness. -/
theorem Stem.append {s : String} (h : Stem s) (tail : String) : Stem (s ++ tail) := by
  obtain ⟨n, x, y, hs, hq, hne⟩ := h
  refine ⟨n, x, y, ?_, hq, hne⟩
  rw [String.toList_append]
  exact entry_append _ _ n x hs

/-- Separation is independent of both right suffixes. -/
theorem Stem.ne_append {s : String} (h : Stem s) (a b : String) :
    s ++ a ≠ evenHead ++ b := by
  intro he
  obtain ⟨n, x, y, hs, hq, hne⟩ := h
  have hs' := entry_append s.toList a.toList n x hs
  have hq' := entry_append evenHead.toList b.toList n y hq
  rw [← String.toList_append, he, String.toList_append, hq'] at hs'
  exact hne (Option.some.inj hs').symm

/-- The independent output frame is arbitrary, including frame zero. -/
theorem Stem.ne_frozen {s : String} (h : Stem s) (k : Fin 4) :
    s ≠ FrozenFrames.label k evenHead := by
  simpa only [FrozenFrames.label, String.append_empty] using
    h.ne_append "" (FrozenFrames.suffix k)

/-- Rendering the normalized tagged alphabet only appends a suffix. -/
theorem render_stem {g : FamilyF0TaggedCore.FGlue} (h : Stem g.1) :
    Stem (FamilyF0TaggedCore.render g) := by
  unfold FamilyF0TaggedCore.render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- The outer frame changes the tag but preserves the source String. -/
theorem render_rotated_ne (j k : Fin 4) (g : FamilyF0TaggedCore.FGlue)
    (h : Stem g.1) :
    FamilyF0TaggedCore.render ((FrameAction.standard String).rotLabel j g) ≠
      FrozenFrames.label k evenHead := by
  apply Stem.ne_frozen
  apply render_stem
  exact h

open Lean Elab Tactic Meta in
/-- Produce one character witness for a closed literal, with no finite source search. -/
elab "eh_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let arg := t.appArg!
  let .lit (.strVal s) := arg |
    throwError "eh_stem_lit: expected a literal spelling, got {arg}"
  let q := "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"
  let some n := (s.toList.zip q.toList).toArray.findIdx? (fun cd => cd.1 != cd.2) |
    throwError "eh_stem_lit: no differing character in this literal prefix"
  let x := (s.toList[n]!).toNat
  let y := (q.toList[n]!).toNat
  evalTactic (← `(tactic|
    exact Stem.intro $(quote n) $(quote x) $(quote y)
      (by rfl) (by rw [evenHead_literal]; rfl) (by omega)))

macro "eh_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); eh_stem_lit))

macro "eh_np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by eh_stem_lit) | apply Stem.append))

macro "eh_fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); eh_np_stem_tac))

theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc,
    String.append_assoc, String.append_assoc]⟩

end Tile.Section4.Round3.R5StarHeadEvenFExclusion
