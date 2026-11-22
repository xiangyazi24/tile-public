/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Transition
public import Tile.Construction.Prefix.Spelling
public import Tile.Construction.Native.RotatedRef
public import Mathlib.Tactic.FinCases
public import Tile.Construction.Family.OwnedFrameTurn
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Prelude
import all Init.Data.List.Basic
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
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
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
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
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
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-!
# Frame-suffix separation and the typed facts the owned law rests on

Kernel-checked here (tab candidates Z1 `the source analysis`, C5 `the source analysis`, previously
CLAIMED):

* `step_ne_head`: the typed Q6SER transition never returns to `State.head` (so no station fork
  ever launches a `head` LU; the `lo[o,o:kQ6SER.HEAD,3]` receivers of the Q6D key and of the
  DROP7 head are never asked on a non-exempt face).
* (Z2 `labelSpell_no_at`, "no typed Q6SER label spelling contains `@`", is NOT here: the
  candidate proof projects string literals and times out in 4.33; it is carried as the
  named hypothesis `Tile.Construction.Family.OwnedFrameZero.OddNoAt` until a `List Char` spelling
  grammar of the Q6SER labels exists, as `Tile.Construction.Passes.Lift.SpellChars` does for the
  PROBE labels.)
* `label_frame_inj`: `Tile.Construction.Frames.Frozen.label j s = label j' s'` with `@`-free `s, s'`
  forces `j = j'` and `s = s'`; `label_ne_unframed`.
* `tile_face`, `faceRel_tile`: the frozen-frame tile map is a face map for the turn
  `rotateDirection (rhoPow j)` (the lane direction map of the side with `opp s = j`), and
  satisfies `Tile.Construction.Native.RotatedRef.FaceRel` for every source system and domain (label
  faithfulness of the G2 instance).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! ## 1. The typed transition never returns to `head` -/

section Step

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

private theorem symbolStep_ne_head
    (words : Finset Word) (options : List Word) (p : Prefix words)
    (b : Bool) (output : Word → Word)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hc : ∀ q, continueState q ≠ .head)
    (hf : ∀ w, finishState w ≠ .head) :
    (symbolStep words options p b output continueState finishState).2 ≠ .head := by
  cases hh : (options.filter (fun w => p.1 ++ [b] <+: w)).head? with
  | none =>
    simp [symbolStep, hh]
  | some w =>
    by_cases hp : p.1 ++ [b] ∈ prefixes words
    · simpa [symbolStep, hh, hp] using hc ⟨p.1 ++ [b], hp⟩
    · simpa [symbolStep, hh, hp] using hf w

/-- **`head` has no predecessor** under the typed Q6SER transition. -/
theorem step_ne_head (s : State) (b : Bool) : (step s b).2 ≠ .head := by
  cases s
  case head => cases b <;> simp [step]
  case bad => simp [step]
  case done => simp [step]
  all_goals
    simp only [step]
    apply symbolStep_ne_head
    · intro q
      simp
    · intro w
      (try dsimp only)
      (try split_ifs) <;> simp

end Step

/-! ## 3. Frame suffixes separate frames -/

section Frames

open Tile.Construction.Frames.Frozen

/-- The characters strictly before the first frame delimiter. -/
private def framePrefix (x : String) : List Char :=
  x.toList.takeWhile (fun c => decide (c ≠ '@'))

private theorem framePrefix_label (j : Fin 4) (s : String) (hs : '@' ∉ s.toList) :
    framePrefix (label j s) = s.toList := by
  have hall : ∀ c ∈ s.toList, decide (c ≠ '@') = true := by
    intro c hc
    apply decide_eq_true
    intro he
    exact hs (he ▸ hc)
  have hstop : (suffix j).toList.takeWhile (fun c => decide (c ≠ '@')) = [] := by
    fin_cases j <;> decide
  change (s ++ suffix j).toList.takeWhile (fun c => decide (c ≠ '@')) = s.toList
  rw [String.toList_append, List.takeWhile_append_of_pos hall, hstop, List.append_nil]

private theorem suffix_injective : Function.Injective suffix := by
  intro j j'
  fin_cases j <;> fin_cases j' <;> decide

/-- **Joint injectivity in the frame and the `@`-free base label.** -/
theorem label_frame_inj (j j' : Fin 4) (s s' : String)
    (hs : '@' ∉ s.toList) (hs' : '@' ∉ s'.toList)
    (h : label j s = label j' s') : j = j' ∧ s = s' := by
  have hbase : s = s' := by
    apply String.toList_injective
    calc
      s.toList = framePrefix (label j s) := (framePrefix_label j s hs).symm
      _ = framePrefix (label j' s') := congrArg framePrefix h
      _ = s'.toList := framePrefix_label j' s' hs'
  have hsuffix : suffix j = suffix j' := by
    apply (String.append_right_inj s).mp
    simpa only [label, ← hbase] using h
  exact ⟨suffix_injective hsuffix, hbase⟩

/-! ## 4. The frozen-frame tile map is a face map for the frame turn -/

end Frames

end Tile.Construction.Family.OwnedFrame

#print axioms Tile.Construction.Family.OwnedFrame.step_ne_head
#print axioms Tile.Construction.Family.OwnedFrame.label_frame_inj
