/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.WorkingReset
public import Tile.Construction.Prefix.SealLN
public import Tile.Construction.Family.DecimalNames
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
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Mathlib.Algebra.Group.Defs
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic

@[expose] public section


/-!
# Typed wires of the CHAIN families (P5T, step 4, chain part)

The CHAIN stock is the union of three String-labelled source families: the odd working reset
(`Tile.Construction.Prefix.WorkingReset`), the periodic return (`Tile.Construction.Prefix.Return`)
and the retained seal (`Tile.Construction.Prefix.SealLN`).  Their labels are concrete strings, and
some strings are shared on purpose (the seams: reset entry, direct return from the head, direct
return to `q0`).

This module types every label of the union by one wire type `W`, one constructor per distinct
spelling, and proves that the spelling `spellW` is **injective**:

* every spelling is a closed prefix `preT (tag w)` followed by a rest `restW w`;
* the closed prefixes of distinct tags are incomparable (neither is a prefix of the other;
  one closed check over the pairs of the 27 tags, `pre_incomparable`);
* within one tag the rest is a decimal numeral followed by a fixed suffix, or empty
  (`Tile.Construction.Family.DecimalNames.decimal_repr_injective`).

No stock row and no tile is enumerated here.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.Stitch (ResetPhase)

/-- **The typed wires of the CHAIN union**, one constructor per distinct spelling. -/
inductive W where
  /-- Reset serial edge `k` of phase `p`. -/
  | rEdge (p : ResetPhase) (k : ℕ)
  /-- Reset lower entry, first or middle. -/
  | rLower (first : Bool)
  | rWestIn | rUpper | rTailFork | rArrive
  /-- The public reset entry (also the seal's `originalReset`). -/
  | resetEntry
  /-- Reset head to return entrance. -/
  | fromHead
  /-- Return terminal to retained cap (also the seal's `directReturn`). -/
  | toQ0
  | retE (i : ℕ) | retM (i : ℕ) | retT (i : ℕ)
  | retFork | retCont | retStop
  | sEdge (p : Tile.Construction.Prefix.SealLN.Phase) (i : ℕ)
  | sFork | sCont | sStop
  /-- The PROBE6 launch (`lo false head 3`). -/
  | launch
  deriving DecidableEq

/-- The PROBE6 launch spelling. -/
def launchS : String := Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo false .head 3))

/-- **The spelling of a wire.** -/
def spellW : W → String
  | .rEdge p k => Tile.Construction.Prefix.WorkingReset.edge p k
  | .rLower true => Tile.Construction.Prefix.WorkingReset.firstLabel .lowerFirst
  | .rLower false => Tile.Construction.Prefix.WorkingReset.firstLabel .lowerMiddle
  | .rWestIn => Tile.Construction.Prefix.WorkingReset.firstLabel .west
  | .rUpper => Tile.Construction.Prefix.WorkingReset.firstLabel .head
  | .rTailFork => Tile.Construction.Prefix.WorkingReset.finalLabel .tail
  | .rArrive => Tile.Construction.Prefix.WorkingReset.finalLabel .west
  | .resetEntry => Tile.Construction.Prefix.WorkingReset.resetEntry
  | .fromHead => Tile.Construction.Prefix.Return.spell .fromHead
  | .toQ0 => Tile.Construction.Prefix.Return.spell .toQ0
  | .retE i => Tile.Construction.Prefix.Return.spell (.entrance i)
  | .retM i => Tile.Construction.Prefix.Return.spell (.middle i)
  | .retT i => Tile.Construction.Prefix.Return.spell (.terminal i)
  | .retFork => Tile.Construction.Prefix.Return.spell .forkIn
  | .retCont => Tile.Construction.Prefix.Return.spell .continuePort
  | .retStop => Tile.Construction.Prefix.Return.spell .stopPort
  | .sEdge p i => Tile.Construction.Prefix.SealLN.spell (.edge p i)
  | .sFork => Tile.Construction.Prefix.SealLN.spell .forkIn
  | .sCont => Tile.Construction.Prefix.SealLN.spell .continuePort
  | .sStop => Tile.Construction.Prefix.SealLN.spell .stopPort
  | .launch => launchS

/-! ## 1. Tags, prefixes and rests -/

/-- The tag of a wire: its constructor and its closed parameters. -/
inductive Tag where
  | rEdge (p : ResetPhase) | rLower (first : Bool)
  | rWestIn | rUpper | rTailFork | rArrive | resetEntry | fromHead | toQ0
  | retE | retM | retT | retFork | retCont | retStop
  | sEdge (p : Tile.Construction.Prefix.SealLN.Phase) | sFork | sCont | sStop | launch
  deriving DecidableEq, Fintype

/-- The tag of a wire. -/
def tag : W → Tag
  | .rEdge p _ => .rEdge p
  | .rLower b => .rLower b
  | .rWestIn => .rWestIn
  | .rUpper => .rUpper
  | .rTailFork => .rTailFork
  | .rArrive => .rArrive
  | .resetEntry => .resetEntry
  | .fromHead => .fromHead
  | .toQ0 => .toQ0
  | .retE _ => .retE
  | .retM _ => .retM
  | .retT _ => .retT
  | .retFork => .retFork
  | .retCont => .retCont
  | .retStop => .retStop
  | .sEdge p _ => .sEdge p
  | .sFork => .sFork
  | .sCont => .sCont
  | .sStop => .sStop
  | .launch => .launch

/-- The closed prefix of a tag. -/
def preT : Tag → String
  | .rEdge p => "c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++
      Tile.Construction.Prefix.WorkingReset.edgeStem p ++ ","
  | .rLower true => spellW (.rLower true)
  | .rLower false => spellW (.rLower false)
  | .rWestIn => spellW .rWestIn
  | .rUpper => spellW .rUpper
  | .rTailFork => spellW .rTailFork
  | .rArrive => spellW .rArrive
  | .resetEntry => spellW .resetEntry
  | .fromHead => spellW .fromHead
  | .toQ0 => spellW .toQ0
  | .retE => "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ","
  | .retM => "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ","
  | .retT => "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ","
  | .retFork => spellW .retFork
  | .retCont => spellW .retCont
  | .retStop => spellW .retStop
  | .sEdge p => "c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName p ++ ","
  | .sFork => spellW .sFork
  | .sCont => spellW .sCont
  | .sStop => spellW .sStop
  | .launch => launchS

/-- The rest of a spelling after its closed prefix. -/
def restW : W → String
  | .rEdge _ k => toString k ++ "]" ++ "]"
  | .retE i | .retM i | .retT i => toString i ++ "]"
  | .sEdge _ i => toString i ++ "]" ++ "]"
  | _ => ""

/-- **Every spelling is its tag prefix followed by its rest.** -/
theorem spellW_eq (w : W) : spellW w = preT (tag w) ++ restW w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.WorkingReset.edge p k =
          ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++
        Tile.Construction.Prefix.WorkingReset.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.WorkingReset.edge
          Tile.Construction.Prefix.WorkingReset.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show Tile.Construction.Prefix.Return.lab "entrance" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show Tile.Construction.Prefix.Return.lab "middle" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show Tile.Construction.Prefix.Return.lab "terminal" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | sEdge p i =>
      show Tile.Construction.Prefix.SealLN.oddNamespace _ =
          ("c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName p ++ ",") ++ (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.SealLN.oddNamespace
      simp only [String.append_assoc]
  | rLower b => cases b <;> exact (String.append_empty).symm
  | _ => exact (String.append_empty).symm

/-! ## 2. Distinct tags have incomparable prefixes -/

/-- Two character lists are incomparable: neither is a prefix of the other. -/
def Incomparable (a b : List Char) : Prop := ¬ a <+: b ∧ ¬ b <+: a

instance (a b : List Char) : Decidable (Incomparable a b) := by
  unfold Incomparable; infer_instance

/-- **The closed prefixes of distinct tags are incomparable** (closed check over tag pairs). -/
theorem pre_incomparable : ∀ t t' : Tag, t ≠ t' → Incomparable (preT t).toList
    (preT t').toList := by
  decide +kernel

/-- Comparable prefixes of one list. -/
theorem prefix_cases {a b : List Char} (r r' : List Char) (h : a ++ r = b ++ r') :
    a <+: b ∨ b <+: a :=
  List.prefix_or_prefix_of_prefix (List.prefix_append a r) (h ▸ List.prefix_append b r')

/-- Equal spellings have equal tags. -/
theorem tag_eq_of_spell {w w' : W} (h : spellW w = spellW w') : tag w = tag w' := by
  by_contra hne
  rw [spellW_eq, spellW_eq] at h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := pre_incomparable _ _ hne
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- Decimal numerals followed by one suffix. -/
theorem num_inj {k k' : ℕ} (s : String) (h : toString k ++ s = toString k' ++ s) : k = k' :=
  Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ ((String.append_left_inj s).mp h)

/-- The numeric parameter of a wire (`0` if none). -/
def num : W → ℕ
  | .rEdge _ k | .retE k | .retM k | .retT k | .sEdge _ k => k
  | _ => 0

/-- A wire is determined by its tag and its numeric parameter. -/
def ofTag : Tag → ℕ → W
  | .rEdge p, k => .rEdge p k
  | .rLower b, _ => .rLower b
  | .rWestIn, _ => .rWestIn
  | .rUpper, _ => .rUpper
  | .rTailFork, _ => .rTailFork
  | .rArrive, _ => .rArrive
  | .resetEntry, _ => .resetEntry
  | .fromHead, _ => .fromHead
  | .toQ0, _ => .toQ0
  | .retE, k => .retE k
  | .retM, k => .retM k
  | .retT, k => .retT k
  | .retFork, _ => .retFork
  | .retCont, _ => .retCont
  | .retStop, _ => .retStop
  | .sEdge p, k => .sEdge p k
  | .sFork, _ => .sFork
  | .sCont, _ => .sCont
  | .sStop, _ => .sStop
  | .launch, _ => .launch

theorem ofTag_tag (w : W) : ofTag (tag w) (num w) = w := by
  cases w <;> rfl

/-- The rest of a spelling, from the tag and the numeric parameter. -/
def restT : Tag → ℕ → String
  | .rEdge _, k | .sEdge _, k => toString k ++ ("]" ++ "]")
  | .retE, k | .retM, k | .retT, k => toString k ++ "]"
  | _, _ => ""

theorem restW_eq (w : W) : restW w = restT (tag w) (num w) := by
  cases w <;> simp only [restW, restT, tag, num, String.append_assoc]

theorem num_eq_of_rest (t : Tag) (k k' : ℕ) (h : restT t k = restT t k') :
    num (ofTag t k) = num (ofTag t k') := by
  cases t <;> simp only [restT] at h <;> simp only [ofTag, num] <;>
    try exact num_inj _ h

theorem num_ofTag (w : W) : num (ofTag (tag w) (num w)) = num w := by
  rw [ofTag_tag]

/-- **The spelling of wires is injective.** -/
theorem spellW_injective : Function.Injective spellW := by
  intro w w' h
  have ht := tag_eq_of_spell h
  rw [spellW_eq, spellW_eq, ht, String.append_right_inj, restW_eq, restW_eq, ht] at h
  have hn := num_eq_of_rest _ _ _ h
  rw [← ht, num_ofTag] at hn
  rw [ht, num_ofTag] at hn
  rw [← ofTag_tag w, ← ofTag_tag w', ht, hn]

/-- The LN label of the PROBE6 launch LU. -/
def lnS : String := Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.ln false .head 0))

/-- No tag prefix is a prefix of the LN spelling (closed check over the tags). -/
theorem pre_not_ln : ∀ t : Tag, ¬ (preT t).toList <+: lnS.toList := by
  decide +kernel

/-- **The LN label of the launch LU is no wire.** -/
theorem spellW_ne_ln (w : W) : spellW w ≠ lnS := by
  intro h
  rw [spellW_eq] at h
  apply pre_not_ln (tag w)
  rw [← h, String.toList_append]
  exact List.prefix_append _ _

end Tile.Construction.Prefix.ProbeTailRouteChainWire

#print axioms Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW_eq
#print axioms Tile.Construction.Prefix.ProbeTailRouteChainWire.pre_incomparable
#print axioms Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW_injective
#print axioms Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW_ne_ln
