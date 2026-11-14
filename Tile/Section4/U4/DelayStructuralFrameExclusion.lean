/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralGateTerminal
public import Tile.Section4.U4.DelayStructuralSpellingFields
public import Tile.Section4.U4.FamilyF0DelayTagged
public import Tile.Section4.U4.FrozenFrames
public import Tile.Section4.U4.TravelTrvR5Family
public import Tile.Section4.U4.FamilyF0Structural
public import Mathlib.Tactic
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
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.SProd
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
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

namespace Tile.Section4.U4.DelayStructuralFrameExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralSpelling
open Tile.Section4.U4.DelayStructuralWestSpelling

inductive InternalReceiverQuery : Direction 3 → Label → Prop where
  | north (e : Direction 3) (μ : Mode) (p : NorthPort) :
      InternalReceiverQuery e (.north μ p)
  | guide (e : Direction 3) (μ : Mode) (p : Parity)
      (s : DState) (port : GuidePort) :
      InternalReceiverQuery e (.guide μ p s port)
  | resetStart (e : Direction 3) (μ : Mode) (p : Parity)
      (token : ResetToken) :
      InternalReceiverQuery e (.resetStart μ p token)
  | west (e : Direction 3)
      (g : Tile.Section4.U4.DelayStructuralWest.WestLabel) :
      InternalReceiverQuery e (.west g)
  | route (e : Direction 3) (μ : Mode) (p : Parity)
      (k : DKey) (port : RoutePort) :
      InternalReceiverQuery e (.route μ p k port)

theorem query_taggedSpell_frame0
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    Tile.Section4.U4.FamilyF0DelayTagged.taggedSpell g =
      (spell g, (0 : Fin 4)) := by
  cases hq <;> rfl

theorem query_tag_ne_nonzero
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    {j : Fin 4} (hj : j ≠ 0) :
    (Tile.Section4.U4.FamilyF0DelayTagged.taggedSpell g).2 ≠ j := by
  rw [query_taggedSpell_frame0 hq]
  exact Ne.symm hj

private theorem guidePortSpell_mode_suffix
    (μ : Mode) (p : Parity) (s : DState) (g : GuidePort) :
    ∃ stem : String,
      Tile.Section4.U4.DelayStructuralNorthSpelling.guidePortSpell μ p s g =
        stem ++ modeSpell μ := by
  cases g with
  | entrance =>
      refine ⟨"c43-r1-guide-in[" ++ paritySpell p ++ "," ++
        Tile.Section4.U4.DelayStructuralStateView.stateName s ++ "]~", ?_⟩
      rfl
  | edge i =>
      refine ⟨"c43-r1-edge[guide," ++ paritySpell p ++ "," ++
        Tile.Section4.U4.DelayStructuralStateView.stateName s ++ "," ++
        toString i.val ++ "]~", ?_⟩
      rfl
  | fork =>
      refine ⟨"c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
        Tile.Section4.U4.DelayStructuralStateView.stateName s ++ "]~", ?_⟩
      rfl

theorem query_spell_mode_suffix
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    ∃ (stem : String) (μ : Mode), spell g = stem ++ modeSpell μ := by
  cases hq with
  | north μ port =>
      refine ⟨Tile.Section4.U4.DelayStructuralNorthSpelling.portSpell port ++ "~",
        μ, ?_⟩
      simp [Tile.Section4.U4.DelayStructuralSpelling.spell, Tile.Section4.U4.DelayStructuralNorthSpelling.spell,
        String.append_assoc]
  | guide μ p s port =>
      obtain ⟨stem, hs⟩ := guidePortSpell_mode_suffix μ p s port
      exact ⟨stem, μ, hs⟩
  | resetStart μ p token =>
      refine ⟨"c43-r1-reset-start[" ++ paritySpell p ++ "," ++
        Tile.Section4.U4.DelayStructuralNorthSpelling.resetTokenSpell token ++
        "]~", μ, ?_⟩
      rfl
  | west g =>
      rcases g with ⟨μ, p, k, port⟩
      refine ⟨Tile.Section4.U4.DelayStructuralWestSpelling.portSpell p port ++
        "#" ++ Tile.Section4.U4.DelayStructuralWestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Section4.U4.DelayStructuralSpelling.spell, Tile.Section4.U4.DelayStructuralWestSpelling.spell,
        String.append_assoc]
  | route μ p k port =>
      refine ⟨routePortSpell p port ++ "#" ++
        Tile.Section4.U4.DelayStructuralWestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Section4.U4.DelayStructuralSpelling.spell, routeSpell, String.append_assoc]

private theorem frozen_suffix_one :
    Tile.Section4.U4.FrozenFrames.suffix (1 : Fin 4) = "@F1" := by decide
private theorem frozen_suffix_two :
    Tile.Section4.U4.FrozenFrames.suffix (2 : Fin 4) = "@F2" := by decide
private theorem frozen_suffix_three :
    Tile.Section4.U4.FrozenFrames.suffix (3 : Fin 4) = "@F3" := by decide

private theorem mode_suffix_ne_frozen_label
    (stem s : String) (μ : Mode) (j : Fin 4) (hj : j ≠ 0) :
    stem ++ modeSpell μ ≠ Tile.Section4.U4.FrozenFrames.label j s := by
  intro h
  fin_cases j
  · exact hj rfl
  · have h' : stem ++ modeSpell μ = s ++ "@F1" := by
      have hs : Tile.Section4.U4.FrozenFrames.suffix (1 : Fin 4) = "@F1" := by decide
      simpa [Tile.Section4.U4.FrozenFrames.label, hs] using h
    have hsuf : "@F1" = "@F" ++ "1" := by decide
    rw [hsuf, ← String.append_assoc] at h'
    have hp :=
      Tile.Section4.U4.DelayStructuralSpellingFields.string_fixed_suffix_inj
        stem (modeSpell μ) (s ++ "@F") "1"
        (by cases μ <;> decide) h'
    have hm := hp.2
    cases μ <;> simp [modeSpell] at hm
  · have h' : stem ++ modeSpell μ = s ++ "@F2" := by
      have hs : Tile.Section4.U4.FrozenFrames.suffix (2 : Fin 4) = "@F2" := by decide
      simpa [Tile.Section4.U4.FrozenFrames.label, hs] using h
    have hsuf : "@F2" = "@F" ++ "2" := by decide
    rw [hsuf, ← String.append_assoc] at h'
    have hp :=
      Tile.Section4.U4.DelayStructuralSpellingFields.string_fixed_suffix_inj
        stem (modeSpell μ) (s ++ "@F") "2"
        (by cases μ <;> decide) h'
    have hm := hp.2
    cases μ <;> simp [modeSpell] at hm
  · have h' : stem ++ modeSpell μ = s ++ "@F3" := by
      have hs : Tile.Section4.U4.FrozenFrames.suffix (3 : Fin 4) = "@F3" := by decide
      simpa [Tile.Section4.U4.FrozenFrames.label, hs] using h
    have hsuf : "@F3" = "@F" ++ "3" := by decide
    rw [hsuf, ← String.append_assoc] at h'
    have hp :=
      Tile.Section4.U4.DelayStructuralSpellingFields.string_fixed_suffix_inj
        stem (modeSpell μ) (s ++ "@F") "3"
        (by cases μ <;> decide) h'
    have hm := hp.2
    cases μ <;> simp [modeSpell] at hm

theorem query_spell_ne_frozen_label
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (j : Fin 4) (hj : j ≠ 0) (s : String) :
    spell g ≠ Tile.Section4.U4.FrozenFrames.label j s := by
  obtain ⟨stem, μ, hs⟩ := query_spell_mode_suffix hq
  rw [hs]
  exact mode_suffix_ne_frozen_label stem s μ j hj

theorem frozenFrame_family_fibre_empty
    (j : Fin 4) (F : Family String) (hj : j ≠ 0)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    (Tile.Section4.U4.FrozenFrames.family j F).fibre
      e (some (spell g)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hstock, hface⟩ := Family.mem_fibre.mp ht
  rw [Tile.Section4.U4.FrozenFrames.stock_family] at hstock
  obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp hstock
  subst t
  rw [Tile.Section4.U4.FrozenFrames.tile_apply] at hface
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp hface
  exact (query_spell_ne_frozen_label hq j hj a) hlabel.symm

#print axioms query_taggedSpell_frame0
#print axioms query_spell_mode_suffix
#print axioms query_spell_ne_frozen_label
#print axioms frozenFrame_family_fibre_empty

end Tile.Section4.U4.DelayStructuralFrameExclusion
