/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralOriginExclusion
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
namespace Tile.Section4.U4.DelayStructuralOriginBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.R5Inventory
open DelayStructuralCore DelayStructuralSpelling DelayStructuralFrameExclusion
open DelayStructuralCore DelayStructuralSpelling
open DelayStructuralInventoryWrappers DelayStructuralOriginExclusion

/-- An unframed closed boundary port cannot have the DELAY mode suffix. -/
theorem query_ne_closed_port {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (s : String) : spell g ≠ s ++ "]" := by
  obtain ⟨stem,μ,hs⟩ := query_spell_mode_suffix hq
  rw [hs]
  intro h
  have hp := DelayStructuralSpellingFields.string_fixed_suffix_inj
    stem (DelayStructuralWestSpelling.modeSpell μ) s "]" (by cases μ <;> decide) h
  cases μ <;> simp [DelayStructuralWestSpelling.modeSpell] at hp

/-- The origin rotation uses the same label suffix as FrozenFrames. -/
theorem origin_frame_label_eq (j : Fin 4) (s : String) :
    FamilyOriginE.frameLabel j s = FrozenFrames.label j s := by
  by_cases hj : j.val = 0 <;>
    simp [FamilyOriginE.frameLabel,FrozenFrames.label,FrozenFrames.suffix,hj,String.append_assoc]

/-- The two semantic classes of unframed origin boundary ports. -/
def BoundaryLabel (s : String) : Prop :=
  (∃ a, s = FamilyOriginE.tag a) ∨ ∃ a, s = a ++ "]"

/-- All frames of either boundary-label class remain outside internal DELAY. -/
theorem query_ne_boundary_frame {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (j : Fin 4) (s : String)
    (hs : BoundaryLabel s) : spell g ≠ FamilyOriginE.frameLabel j s := by
  rcases hs with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact query_ne_origin_frame_tag hq j a
  · by_cases hj : j = 0
    · subst j
      simpa only [FamilyOriginE.frameLabel,Fin.val_zero,ite_true] using
        query_ne_closed_port hq a
    · rw [origin_frame_label_eq]
      exact query_spell_ne_frozen_label hq j hj _

/-- Face classification propagates through the physical origin rotation. -/
theorem boundary_rotate_no_internal_face (t : PhysicalTile 3 String)
    (ht : ∀ d s, t d = some s → BoundaryLabel s) (j : Fin 4)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    FamilyOriginE.rotate j t e ≠ some (spell g) := by
  intro hf
  obtain ⟨a,ha,hlabel⟩ := Option.map_eq_some_iff.mp hf
  exact (query_ne_boundary_frame hq j a (ht _ a ha)) hlabel.symm

/-- The source seal has one closed Q6SEAL port and one tagged origin port. -/
theorem seal0_boundary (e : Direction 3) (s : String)
    (hs : FamilyOriginE.seal0 e = some s) : BoundaryLabel s := by
  simp only [FamilyOriginE.seal0,FamilyOriginE.mk] at hs
  split_ifs at hs <;> cases hs
  · exact Or.inr ⟨"c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]",rfl⟩
  · exact Or.inl ⟨"c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]",rfl⟩

/-- The actual installed origin seal contributes no internal DELAY receiver. -/
theorem seal_no_internal_member (j : Fin 4)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.originSeal j)).fibre e (some (spell g))) : False := by
  change t ∈ (FamilyOriginE.sealFamily j).fibre e (some (spell g)) at ht
  obtain ⟨hs,hf⟩ := Family.mem_fibre.mp ht
  rw [FamilyOriginE.sealFamily,Family.stock_ofList] at hs
  simp only [List.mem_toFinset,List.mem_singleton] at hs
  subst t
  exact (boundary_rotate_no_internal_face FamilyOriginE.seal0 seal0_boundary j hq) hf

/-- The origin gate's BF launch uses the inverse-frame side, as in the source. -/
def gateHead (j : Fin 4) : String :=
  ("c43-r1-BF" ++ toString ((4 - j.val) % 4) ++
    ":north[north17[base,lo[o,o:kH.sel,3]]") ++ "]"

theorem gateHead_boundary (j : Fin 4) : BoundaryLabel (gateHead j) :=
  Or.inr ⟨_,rfl⟩

/-- Classify the two source gate ports. The four branches below are exactly
the four physical frame clauses of gateTile; no stock rows are inspected. -/
theorem gate_face_classification (j : Fin 4) (e : Direction 3) (s : String)
    (hs : FamilyOriginE.gateTile j e = some s) :
    s.toList.take 1 = ['W'] ∨ s = FamilyOriginE.frameLabel j (gateHead j) := by
  fin_cases j <;>
    simp only [FamilyOriginE.gateTile,FamilyOriginE.mk] at hs <;>
    split_ifs at hs <;> cases hs <;>
    simp [gateHead,FamilyOriginE.frameLabel,String.toList_append] <;> rfl

/-- The actual installed origin gate contributes no internal DELAY receiver. -/
theorem gate_no_internal_member (j : Fin 4)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.originGate j)).fibre e (some (spell g))) : False := by
  change t ∈ (FamilyOriginE.gate j).fibre e (some (spell g)) at ht
  obtain ⟨hs,hf⟩ := Family.mem_fibre.mp ht
  rw [FamilyOriginE.gate,Family.stock_ofList] at hs
  simp only [List.mem_toFinset,List.mem_singleton] at hs
  subst t
  rcases gate_face_classification j e (spell g) hf with hw | hh
  · rw [query_first_character hq] at hw
    cases hw
  · exact (query_ne_boundary_frame hq j (gateHead j) (gateHead_boundary j)) hh

/-- Keep the residual families other than the two boundary origin sources. -/
def OutsideBoundary : Fam → Prop
  | .originGate _ | .originSeal _ => False
  | _ => True

/-- The two boundary source constructors exhaust this residual class. -/
theorem boundary_no_internal_member (f : Fam) (hf : ¬ OutsideBoundary f)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family f).fibre e (some (spell g))) : False := by
  cases f with
  | originGate j => exact gate_no_internal_member j hq t ht
  | originSeal j => exact seal_no_internal_member j hq t ht
  | _ => exact hf True.intro

#print axioms gate_face_classification
#print axioms gate_no_internal_member
#print axioms boundary_no_internal_member
#print axioms query_ne_closed_port
#print axioms origin_frame_label_eq
#print axioms query_ne_boundary_frame
#print axioms boundary_rotate_no_internal_face
#print axioms seal0_boundary
#print axioms seal_no_internal_member
end Tile.Section4.U4.DelayStructuralOriginBoundary
