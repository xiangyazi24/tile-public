/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Complete physical and independently framed fibres at the actual Return→Seal seam. -/
module
public import Tile.Construction.Reset.SealDirectReturnSources
public import Tile.Construction.Labels.SourceLabelGrammar
public import Tile.Construction.Probe.SeamRepairPrivateExclusion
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
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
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
import all Init.Data.Cast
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
import all Mathlib.Data.Finset.Empty
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.SealLN
open Tile.Construction.Labels.SourceLabelGrammar
open Tile.Checker.TreeStock (xp)
open Tile.Construction.Prefix.WorkingReset (returnExit)

private theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

private theorem framed_prefix_ne_direct (pre extra : String) (j k : Fin 4)
    (n : Nat) (hp : n < pre.toList.length) (hq : n < returnExit.toList.length)
    (hc : pre.toList[n]? ≠ returnExit.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (pre ++ extra) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((pre ++ extra) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    (returnExit ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, prefix_char _ _ _ hp, prefix_char _ _ _ hq] at he
  exact hc he

private theorem namespace_framed_ne_direct (a : String) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (oddNamespace a) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  have hs : oddNamespace a = "c43-r1-Q6SEAL-odd[" ++ (a ++ "]") :=
    String.append_assoc
  rw [hs]
  exact framed_prefix_ne_direct _ _ j k 11 (by decide) (by decide) (by decide)

private theorem originalReset_framed_ne_direct (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (spell .originalReset) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  simpa only [String.append_empty] using
    framed_prefix_ne_direct (spell .originalReset) "" j k 7
      (by decide) (by decide) (by decide)

private theorem launch_framed_ne_direct (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (spell .launch) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  simpa only [String.append_empty] using
    framed_prefix_ne_direct (spell .launch) "" j k 7
      (by decide) (by decide) (by decide)

/-- Exact semantic port and independent-frame decoder for the patched seam. -/
theorem spell_framed_eq_direct_iff (p : Port) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (spell p) =
        Tile.Construction.Frames.Frozen.label k returnExit ↔
      p = .directReturn ∧ j = k := by
  constructor
  · intro h
    cases p with
    | edge ph n | forkIn | continuePort | stopPort =>
        exact False.elim (namespace_framed_ne_direct _ j k h)
    | originalReset => exact False.elim (originalReset_framed_ne_direct j k h)
    | launch => exact False.elim (launch_framed_ne_direct j k h)
    | directReturn =>
        refine ⟨rfl, ?_⟩
        have hc : Closed returnExit := rfl
        exact (frame_eq_of_unframed (Closed.unframed hc) (Closed.unframed hc) h).1
  · rintro ⟨rfl, rfl⟩
    rfl

/-- All source/query frames and directions, with the whole physical tile retained. -/
theorem mem_frozen_direct_fibre_iff (j k : Fin 4) (d : Direction 3)
    (t : PhysicalTile 3 String) :
    t ∈ (Tile.Construction.Frames.Frozen.family j family).fibre d
      (some (Tile.Construction.Frames.Frozen.label k returnExit)) ↔
      j = k ∧ d = (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow j.val)) xp ∧
        t = Tile.Construction.Frames.Frozen.tile j (faces (.cap capZero)) := by
  constructor
  · intro h
    obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp h
    rw [Tile.Construction.Frames.Frozen.stock_family] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r, rfl⟩ := (mem_stock_iff u).mp hu
    change ((typedFaces r ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm d)).map spell).map
      (Tile.Construction.Frames.Frozen.label j) = some (Tile.Construction.Frames.Frozen.label k
          returnExit) at he
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨p, hp, hpa⟩ := Option.map_eq_some_iff.mp ha
    subst a
    obtain ⟨hpd, hjk⟩ := (spell_framed_eq_direct_iff p j k).mp he
    subst p
    obtain ⟨hr, hd⟩ := typed_directReturn_source r _ hp
    refine ⟨hjk, ?_, congrArg (fun r => Tile.Construction.Frames.Frozen.tile j (faces r)) hr⟩
    calc
      d = (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val))
          ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
              j.val)).symm d) :=
            ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
                j.val)).apply_symm_apply d).symm
      _ = (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val))
          xp := congrArg _ hd
  · rintro ⟨rfl, rfl, rfl⟩
    refine Tile.Construction.Family.Family.mem_fibre.mpr
        ⟨Tile.Construction.Frames.Frozen.mem_stock_image
      ((mem_stock_iff _).mpr ⟨_, rfl⟩), ?_⟩
    rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]
    change ((typedFaces (.cap capZero) xp).map spell).map
        (Tile.Construction.Frames.Frozen.label j) = _
    rw [cap_zero_receives]
    rfl

end Tile.Construction.Reset.SealDirectReturn

#print axioms Tile.Construction.Reset.SealDirectReturn.spell_framed_eq_direct_iff
#print axioms Tile.Construction.Reset.SealDirectReturn.mem_frozen_direct_fibre_iff
