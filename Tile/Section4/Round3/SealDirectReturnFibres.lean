/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Complete physical and independently framed fibres at the actual Return→Seal seam. -/
module
public import Tile.Section4.Round3.SealDirectReturnSources
public import Tile.Section4.U4.SourceLabelGrammar
public import Tile.Section4.U4.SeamRepairPrivateExclusion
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

namespace Tile.Section4.Round3.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Q6StructuralSealLN
open Tile.Section4.U4.SourceLabelGrammar
open Tile.Checker.TreeStock (xp)
open Q6StructuralWorkingReset (returnExit)

private theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

private theorem framed_prefix_ne_direct (pre extra : String) (j k : Fin 4)
    (n : Nat) (hp : n < pre.toList.length) (hq : n < returnExit.toList.length)
    (hc : pre.toList[n]? ≠ returnExit.toList[n]?) :
    FrozenFrames.label j (pre ++ extra) ≠ FrozenFrames.label k returnExit := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((pre ++ extra) ++ FrozenFrames.suffix j).toList[n]? =
    (returnExit ++ FrozenFrames.suffix k).toList[n]? at he
  rw [String.append_assoc, prefix_char _ _ _ hp, prefix_char _ _ _ hq] at he
  exact hc he

private theorem namespace_framed_ne_direct (a : String) (j k : Fin 4) :
    FrozenFrames.label j (oddNamespace a) ≠ FrozenFrames.label k returnExit := by
  have hs : oddNamespace a = "c43-r1-Q6SEAL-odd[" ++ (a ++ "]") :=
    String.append_assoc
  rw [hs]
  exact framed_prefix_ne_direct _ _ j k 11 (by decide) (by decide) (by decide)

private theorem originalReset_framed_ne_direct (j k : Fin 4) :
    FrozenFrames.label j (spell .originalReset) ≠ FrozenFrames.label k returnExit := by
  simpa only [String.append_empty] using
    framed_prefix_ne_direct (spell .originalReset) "" j k 7
      (by decide) (by decide) (by decide)

private theorem launch_framed_ne_direct (j k : Fin 4) :
    FrozenFrames.label j (spell .launch) ≠ FrozenFrames.label k returnExit := by
  simpa only [String.append_empty] using
    framed_prefix_ne_direct (spell .launch) "" j k 7
      (by decide) (by decide) (by decide)

/-- Exact semantic port and independent-frame decoder for the patched seam. -/
theorem spell_framed_eq_direct_iff (p : Port) (j k : Fin 4) :
    FrozenFrames.label j (spell p) = FrozenFrames.label k returnExit ↔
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

theorem spell_eq_direct_iff (p : Port) : spell p = returnExit ↔ p = .directReturn := by
  have h := spell_framed_eq_direct_iff p 0 0
  simpa only [FrozenFrames.label_zero, true_and, and_true] using h

/-- Exact complete-tile singleton in the actual retained seal source family. -/
theorem seal_direct_fibre : family.fibre xp (some returnExit) = {faces (.cap capZero)} := by
  ext t
  simp only [Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, he⟩
    obtain ⟨r, rfl⟩ := (mem_stock_iff t).mp ht
    change (typedFaces r xp).map spell = some returnExit at he
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp he
    have hpd := (spell_eq_direct_iff p).mp he
    subst p
    exact congrArg faces (typed_directReturn_source r xp hp).1
  · intro ht
    subst t
    refine ⟨(mem_stock_iff _).mpr ⟨_, rfl⟩, ?_⟩
    change (typedFaces (.cap capZero) xp).map spell = some returnExit
    rw [cap_zero_receives]
    rfl

/-- All source/query frames and directions, with the whole physical tile retained. -/
theorem mem_frozen_direct_fibre_iff (j k : Fin 4) (d : Direction 3)
    (t : PhysicalTile 3 String) :
    t ∈ (FrozenFrames.family j family).fibre d
      (some (FrozenFrames.label k returnExit)) ↔
      j = k ∧ d = (FrameAction.dirPerm (QT.rhoPow j.val)) xp ∧
        t = FrozenFrames.tile j (faces (.cap capZero)) := by
  constructor
  · intro h
    obtain ⟨ht, he⟩ := Family.mem_fibre.mp h
    rw [FrozenFrames.stock_family] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r, rfl⟩ := (mem_stock_iff u).mp hu
    change ((typedFaces r ((FrameAction.dirPerm (QT.rhoPow j.val)).symm d)).map spell).map
      (FrozenFrames.label j) = some (FrozenFrames.label k returnExit) at he
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨p, hp, hpa⟩ := Option.map_eq_some_iff.mp ha
    subst a
    obtain ⟨hpd, hjk⟩ := (spell_framed_eq_direct_iff p j k).mp he
    subst p
    obtain ⟨hr, hd⟩ := typed_directReturn_source r _ hp
    refine ⟨hjk, ?_, congrArg (fun r => FrozenFrames.tile j (faces r)) hr⟩
    calc
      d = (FrameAction.dirPerm (QT.rhoPow j.val))
          ((FrameAction.dirPerm (QT.rhoPow j.val)).symm d) :=
            ((FrameAction.dirPerm (QT.rhoPow j.val)).apply_symm_apply d).symm
      _ = (FrameAction.dirPerm (QT.rhoPow j.val)) xp := congrArg _ hd
  · rintro ⟨rfl, rfl, rfl⟩
    refine Family.mem_fibre.mpr ⟨FrozenFrames.mem_stock_image
      ((mem_stock_iff _).mpr ⟨_, rfl⟩), ?_⟩
    rw [FrozenFrames.tile_apply, Equiv.symm_apply_apply]
    change ((typedFaces (.cap capZero) xp).map spell).map (FrozenFrames.label j) = _
    rw [cap_zero_receives]
    rfl

theorem frozen_direct_fibre (j : Fin 4) :
    (FrozenFrames.family j family).fibre
      ((FrameAction.dirPerm (QT.rhoPow j.val)) xp)
      (some (FrozenFrames.label j returnExit)) =
      {FrozenFrames.tile j (faces (.cap capZero))} := by
  ext t
  rw [mem_frozen_direct_fibre_iff]
  simp only [true_and, Finset.mem_singleton]

theorem other_frame_direct_fibre_empty (j k : Fin 4) (hjk : j ≠ k)
    (d : Direction 3) :
    (FrozenFrames.family j family).fibre d
      (some (FrozenFrames.label k returnExit)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact hjk ((mem_frozen_direct_fibre_iff j k d t).mp ht).1

/-- The exact physical Q fibre survives all actual aggregate replacements. -/
theorem repaired_direct_fibre_eq (F : Family String) (k : Fin 4) (d : Direction 3) :
    (F.map P5SeamRepair.seamRepairAll).fibre d
      (some (FrozenFrames.label k returnExit)) =
    F.fibre d (some (FrozenFrames.label k returnExit)) :=
  SeamRepairPrivateExclusion.repaired_q_fibre_eq F k d "6SER-direct-return[to-q0]"

theorem cap_zero_frozen_fixed (j : Fin 4) :
    P5SeamRepair.seamRepairAll (FrozenFrames.tile j (faces (.cap capZero))) =
      FrozenFrames.tile j (faces (.cap capZero)) := by
  apply SeamRepairPrivateExclusion.seamRepairAll_fixed_of_q _ j
    ((FrameAction.dirPerm (QT.rhoPow j.val)) xp) "6SER-direct-return[to-q0]"
  rw [FrozenFrames.tile_apply, Equiv.symm_apply_apply]
  change ((typedFaces (.cap capZero) xp).map spell).map (FrozenFrames.label j) = _
  rw [cap_zero_receives]
  rfl

/-- The returned singleton is the actual repaired next tile, not a stand-in. -/
theorem repaired_frozen_direct_fibre (j : Fin 4) :
    ((FrozenFrames.family j family).map P5SeamRepair.seamRepairAll).fibre
      ((FrameAction.dirPerm (QT.rhoPow j.val)) xp)
      (some (FrozenFrames.label j returnExit)) =
      {P5SeamRepair.seamRepairAll (FrozenFrames.tile j (faces (.cap capZero)))} := by
  rw [repaired_direct_fibre_eq, frozen_direct_fibre, cap_zero_frozen_fixed]

end Tile.Section4.Round3.SealDirectReturn

#print axioms Tile.Section4.Round3.SealDirectReturn.spell_framed_eq_direct_iff
#print axioms Tile.Section4.Round3.SealDirectReturn.seal_direct_fibre
#print axioms Tile.Section4.Round3.SealDirectReturn.mem_frozen_direct_fibre_iff
#print axioms Tile.Section4.Round3.SealDirectReturn.frozen_direct_fibre
#print axioms Tile.Section4.Round3.SealDirectReturn.other_frame_direct_fibre_empty
#print axioms Tile.Section4.Round3.SealDirectReturn.repaired_direct_fibre_eq
#print axioms Tile.Section4.Round3.SealDirectReturn.cap_zero_frozen_fixed
#print axioms Tile.Section4.Round3.SealDirectReturn.repaired_frozen_direct_fibre
