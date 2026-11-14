/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositP5Boundary
public import Tile.Section4.U4.DelayStructuralFupExclusion
public import Tile.Section4.U4.R5LabelOwnershipRace55
public import Tile.Section4.U4.CDprimeString
public import Tile.Section4.U4.R5LabelOwnershipR1Gates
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
import all Init.Data.List.Basic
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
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
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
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
import all Mathlib.Data.Finset.Empty
import all Init.Omega.Constraint
import all Init.Data.List.Perm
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
import all Mathlib.Algebra.Star.Basic
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.SuccPred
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
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic

@[expose] public section


/-! All-frame source grammar separation for CDPRIME, FUP, LEG, RACE55,
BGATE, BGATE_SIDE, and the four origin components. Other catalogue families
are outside this module's contract. Only fixed source-prefix characters and
semantic label constructors are inspected. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositCatalogForeign
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open DelayDepositP5Boundary

attribute [local irreducible] P5SeamRepair.r5InventorySeam
attribute [local irreducible] FamiliesSmall.legKeys

theorem entry_append (xs ys : List Char) (n : Nat) (c : Char)
    (h : xs[n]? = some c) : (xs ++ ys)[n]? = some c := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => exact h
    | succ n => exact ih n h

theorem char_append (s t : String) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (s ++ t).toList[n]? = some c := by
  rw [String.toList_append]
  exact entry_append _ _ n c h

theorem frame_char (s : String) (j : Fin 4) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (SourceSpell.frame s j).toList[n]? = some c :=
  char_append s _ n c h

theorem query_namespace (q : Query) :
    (querySpell q).toList[7]? = some 'r' ∨
      (querySpell q).toList[7]? = some 'e' := by
  cases q with
  | reset μ p t =>
    apply Or.inl
    dsimp only [querySpell,DelayStructuralNorthSpelling.resetStartSpell]
    repeat (apply char_append)
    decide
  | tail μ p k =>
    apply Or.inl
    dsimp only [querySpell,DelayStructuralSpelling.routeSpell,
      DelayStructuralSpelling.routePortSpell]
    repeat (apply char_append)
    decide
  | excursion μ p ph b f z n =>
    apply Or.inr
    dsimp only [querySpell,DelayStructuralSpelling.routeSpell,
      DelayStructuralSpelling.routePortSpell]
    repeat (apply char_append)
    decide

theorem query_char_four (q : Query) : (querySpell q).toList[4]? = some 'r' := by
  cases q <;>
    dsimp only [querySpell,DelayStructuralNorthSpelling.resetStartSpell,
      DelayStructuralSpelling.routeSpell,DelayStructuralSpelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem gate_namespace (μ : Mode) (p : Parity) :
    (FamilyF0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [FamilyF0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem gate_char_four (μ : Mode) (p : Parity) :
    (FamilyF0DelayTagged.gateBase μ p).toList[4]? = some 'r' := by
  dsimp only [FamilyF0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

/-- Both boundary classes remain separated after independently chosen frames. -/
def Separated (s : String) : Prop :=
  (∀ (q : Query) (j k : Fin 4), framedQuery q j ≠ SourceSpell.frame s k) ∧
  (∀ (μ : Mode) (p : Parity) (j k : Fin 4),
    FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,j) ≠
      SourceSpell.frame s k)

theorem separated_namespace (s : String) (c : Char)
    (hs : s.toList[7]? = some c)
    (hr : c ≠ 'r') (he : c ≠ 'e') (hn : c ≠ 'n') : Separated s := by
  constructor
  · intro q j k h
    have hsource := frame_char s k 7 c hs
    have hquery := query_namespace q
    rw [framedQuery,render_eq_frame] at h
    rcases hquery with hq | hq
    · have hq' := frame_char _ j 7 'r' hq
      rw [h,hsource] at hq'
      exact hr (Option.some.inj hq')
    · have hq' := frame_char _ j 7 'e' hq
      rw [h,hsource] at hq'
      exact he (Option.some.inj hq')
  · intro μ p j k h
    rw [render_eq_frame] at h
    have hq := frame_char _ j 7 'n' (gate_namespace μ p)
    rw [h,frame_char s k 7 c hs] at hq
    exact hn (Option.some.inj hq)

theorem separated_word (s : String) (hs : s.toList[4]? = some 'w') : Separated s := by
  constructor
  · intro q j k h
    rw [framedQuery,render_eq_frame] at h
    have hq := frame_char _ j 4 'r' (query_char_four q)
    rw [h,frame_char s k 4 'w' hs] at hq
    contradiction
  · intro μ p j k h
    rw [render_eq_frame] at h
    have hq := frame_char _ j 4 'r' (gate_char_four μ p)
    rw [h,frame_char s k 4 'w' hs] at hq
    contradiction

/-- Generator grammar, with arbitrary occupied faces and physical frame. -/
def Foreign (F : Family String) : Prop :=
  (∀ (q : Query) (j : Fin 4) (e : Direction 3),
    F.fibre e (some (framedQuery q j)) = ∅) ∧
  (∀ (μ : Mode) (p : Parity) (j : Fin 4) (e : Direction 3),
    F.fibre e (some (FamilyF0DelayTagged.render
      (FamilyF0DelayTagged.gateBase μ p,j))) = ∅)

theorem foreign_frozen (F : Family String)
    (hF : F.FaceLabelsIn (fun _ s => Separated s)) (k : Fin 4) :
    Foreign (FrozenFrames.family k F) := by
  have hfaces : (FrozenFrames.family k F).FaceLabelsIn
      (fun _ s => ∃ a, Separated a ∧ SourceSpell.frame a k = s) := by
    intro i e s h
    change (F.gen i _).map (FrozenFrames.label k) = some s at h
    obtain ⟨a,ha,hs⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a,hF i _ a ha,hs⟩
  constructor
  · intro q j e
    apply Family.fibre_eq_empty_of_faceLabelsIn hfaces
    rintro ⟨a,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Family.fibre_eq_empty_of_faceLabelsIn hfaces
    rintro ⟨a,ha,h⟩
    exact ha.2 μ p j k h.symm

theorem foreign_zero (F : Family String)
    (hF : F.FaceLabelsIn (fun _ s => Separated s)) : Foreign F := by
  constructor
  · intro q j e
    apply Family.fibre_eq_empty_of_faceLabelsIn hF
    intro hs
    apply hs.1 q j 0
    simp [SourceSpell.frame,SourceSpell.suffix]
  · intro μ p j e
    apply Family.fibre_eq_empty_of_faceLabelsIn hF
    intro hs
    apply hs.2 μ p j 0
    simp [SourceSpell.frame,SourceSpell.suffix]

theorem foreign_framed (F : Family String)
    (hF : F.FaceLabelsIn (fun _ s => ∃ a k, Separated a ∧ SourceSpell.frame a k = s)) :
    Foreign F := by
  constructor
  · intro q j e
    apply Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.2 μ p j k h.symm

theorem cdprime_source (a : CDprimeStructural.Port) :
    Separated (CDprimeSourceSpell.spell a) := by
  apply separated_namespace _ 'R' _ (by decide) (by decide) (by decide)
  rw [CDprimeSourceSpell.spell_eq_legacy]
  cases a <;> dsimp only [CDprimeStructural.spell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem cdprime_foreign (k : Fin 4) : Foreign (CDprimeString.family k) := by
  apply foreign_frozen CDprimeString.base _ k
  intro i e s h
  obtain ⟨a,_,ha⟩ := CDprimeSourceSpell.stringFamily_faceLabelsIn i e s h
  rw [← ha]
  exact cdprime_source a

theorem fup_source (side : Fin 4) :
    (FupString.sourceFamily side).FaceLabelsIn (fun _ s => Separated s) := by
  intro i e s h
  change (FupRestrict.fupFamily.gen i e).map (FupString.labelName side) = some s at h
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact separated_namespace _ 'F' (DelayStructuralFupExclusion.labelName_namespace side a)
    (by decide) (by decide) (by decide)

theorem fup_foreign (side : Fin 4) : Foreign (FupString.family side) :=
  foreign_frozen _ (fup_source side) _

theorem leg_spell (l : LegStructuralSource.Label) :
    Separated (LegStructuralSource.spell l) := by
  apply separated_word
  cases l with
  | support => decide
  | predecessor => decide
  | flow b => cases b <;> decide
  | branch b => cases b <;> decide
  | arm b => cases b <;> decide
  | join b => cases b <;> decide
  | done b => cases b <;> decide

theorem leg_source : FamiliesSmall.legFamily.FaceLabelsIn
    (fun _ s => Separated s) := by
  intro i e s h
  have hi := i.property
  change i.val ∈ FamiliesSmall.legKeys.toFinset at hi
  have hi' : i.val ∈ LegStructuralSource.keys.toFinset :=
    Eq.mpr (congrArg (fun ks : List (PhysicalTile 3 String) => i.val ∈ ks.toFinset)
      LegStructuralSource.keys_eq) hi
  simp only [List.mem_toFinset,LegStructuralSource.keys,List.mem_map] at hi'
  obtain ⟨r,_,hr⟩ := hi'
  change i.val e = some s at h
  rw [← hr] at h
  obtain ⟨l,rfl⟩ := LegStructuralSource.tile_face r e s h
  exact leg_spell l

theorem leg_foreign (k : Fin 4) :
    Foreign (R5Inventory.r5Inventory.family (.leg k)) := by
  change Foreign (if k.val = 0 then FamiliesSmall.legFamily else
    FrozenFrameFamilies.frame .leg k)
  split_ifs
  · exact foreign_zero _ leg_source
  · exact foreign_frozen _ leg_source k

theorem gate_ne_namespace (s : String) (c : Char)
    (hs : s.toList[7]? = some c) (hn : c ≠ 'n')
    (μ : Mode) (p : Parity) (j k : Fin 4) :
    FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,j) ≠
      SourceSpell.frame s k := by
  intro h
  rw [render_eq_frame] at h
  have hq := frame_char _ j 7 'n' (gate_namespace μ p)
  rw [h,frame_char s k 7 c hs] at hq
  exact hn (Option.some.inj hq)

theorem race_launch_side (b : Bool) (side : Fin 4)
    (μ : Mode) (p : Parity) (j k : Fin 4) :
    FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,j) ≠
      SourceSpell.frame (SourceSpell.side (Race55Source.baseSpell (.launchNorth b)) side) k := by
  rw [render_eq_frame]
  have hb : 35 ≤ (Race55Source.baseSpell (.launchNorth b)).toList.length := by
    cases b <;> decide
  apply frame_ne_of_take _ _ 35
  · cases μ <;> cases p <;> decide
  · simp only [SourceSpell.side,SourceSpell.suffix,String.toList_append,List.length_append]
    omega
  · simp only [SourceSpell.side,SourceSpell.suffix,String.toList_append]
    rw [List.take_append_of_le_length hb]
    cases μ <;> cases p <;> cases b <;> decide

theorem race_base_namespace (l : Race55Source.BaseLabel) :
    (∃ b, l = .launchNorth b) ∨ ∃ c, c ≠ 'n' ∧
      (Race55Source.baseSpell l).toList[7]? = some c := by
  cases l with
  | launchNorth b => exact Or.inl ⟨b,rfl⟩
  | guideFork b =>
    exact Or.inr ⟨'g',by decide,by cases b <;> decide⟩
  | resetTerminal b =>
    exact Or.inr ⟨'r',by decide,by cases b <;> decide⟩
  | apexEdge b n =>
    refine Or.inr ⟨'e',by decide,?_⟩
    simp [Race55Source.baseSpell,SourceSpell.rlab,SourceSpell.lab,String.toList_append]
  | centre => exact Or.inr ⟨'R',by decide,by decide⟩
  | climb => exact Or.inr ⟨'w',by decide,by decide⟩
  | startEdge n =>
    refine Or.inr ⟨'r',by decide,?_⟩
    simp [Race55Source.baseSpell,SourceSpell.chain,SourceSpell.rlab,SourceSpell.lab,
      String.toList_append]
  | aEntry => exact Or.inr ⟨'r',by decide,by decide⟩
  | ainEdge0 => exact Or.inr ⟨'r',by decide,by decide⟩

theorem race_spell (l : Race55Source.Label) : Separated (Race55Source.spell l) := by
  constructor
  · intro q j k
    obtain ⟨stem,μ,hm⟩ := query_mode q
    simpa only [framedQuery,hm,Race55Source.spell] using mode_ne_side stem μ _ j k l.1
  · intro μ p j k
    rcases race_base_namespace l.2 with ⟨b,hb⟩ | ⟨c,hn,hc⟩
    · simpa only [Race55Source.spell,hb] using race_launch_side b l.1 μ p j k
    · exact gate_ne_namespace _ c
        (char_append _ _ 7 c hc) hn μ p j k

theorem race_foreign (k : Fin 4) :
    Foreign (R5Inventory.r5Inventory.family (.race55 k)) := by
  apply foreign_framed
  intro i e s h
  obtain ⟨g,_,hs⟩ := R5LabelOwnershipRace55.installed_sound k i e s h
  exact ⟨Race55Source.spell g,k,race_spell g,hs⟩

theorem bgate_input : Separated "c43-r1-RET:ret[D,gate]" :=
  separated_namespace _ 'R' (by decide) (by decide) (by decide) (by decide)

theorem bgate_launch (k : Fin 4) : Separated (FrozenBgateFrames.bfLaunch k) := by
  apply separated_namespace _ 'B' _ (by decide) (by decide) (by decide)
  simp [FrozenBgateFrames.bfLaunch,String.toList_append]

theorem bgate_foreign (k : Fin 4) :
    Foreign (R5Inventory.r5Inventory.family (.bgate k)) := by
  apply foreign_framed
  intro i e s h
  rcases R5LabelOwnershipR1Gates.installed_sound k i e s h with hs | hs
  · exact ⟨_,k,bgate_input,hs.symm⟩
  · exact ⟨_,k,bgate_launch k,hs.symm⟩

theorem bgate_side_input (side : Fin 4) :
    Separated ("c43-r1-ret[D,gate]#side" ++ toString side.val) := by
  constructor
  · intro q j k
    obtain ⟨stem,μ,hm⟩ := query_mode q
    rw [show "c43-r1-ret[D,gate]#side" = "c43-r1-ret[D,gate]" ++ "#side" from rfl]
    simpa only [framedQuery,hm,SourceSpell.side,SourceSpell.suffix,
      String.append_assoc] using mode_ne_side stem μ "c43-r1-ret[D,gate]" j k side
  · intro μ p j k
    exact gate_ne_namespace _ 'r'
      (char_append _ _ 7 'r' (by decide)) (by decide) μ p j k

theorem bgate_side_foreign (side outer : Fin 4) :
    Foreign (R5Inventory.r5Inventory.family (.bgateSide side outer)) := by
  apply foreign_framed
  intro i e s h
  rcases R5LabelOwnershipR1Gates.installed_side_sound side outer i e s h with
    ⟨_,hs⟩ | ⟨_,hs | hs⟩
  · exact ⟨_,outer,bgate_side_input side,hs.symm⟩
  · exact ⟨_,_,bgate_input,hs.symm⟩
  · exact ⟨_,_,bgate_launch _,hs.symm⟩

theorem query_char_zero (q : Query) : (querySpell q).toList[0]? = some 'c' := by
  cases q <;>
    dsimp only [querySpell,DelayStructuralNorthSpelling.resetStartSpell,
      DelayStructuralSpelling.routeSpell,DelayStructuralSpelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem gate_char_zero (μ : Mode) (p : Parity) :
    (FamilyF0DelayTagged.gateBase μ p).toList[0]? = some 'c' := by
  dsimp only [FamilyF0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem separated_first (s : String) (c : Char)
    (hs : s.toList[0]? = some c) (hc : c ≠ 'c') : Separated s := by
  constructor
  · intro q j k h
    rw [framedQuery,render_eq_frame] at h
    have hq := frame_char _ j 0 'c' (query_char_zero q)
    rw [h,frame_char s k 0 c hs] at hq
    exact hc (Option.some.inj hq)
  · intro μ p j k h
    rw [render_eq_frame] at h
    have hq := frame_char _ j 0 'c' (gate_char_zero μ p)
    rw [h,frame_char s k 0 c hs] at hq
    exact hc (Option.some.inj hq)

theorem origin_tag (s : String) : Separated (FamilyOriginE.tag s) := by
  apply separated_first _ 'W' _ (by decide)
  simp [FamilyOriginE.tag,String.toList_append]

theorem origin_bulk_foreign (b : DelayStructuralOriginExclusion.Bulk) (k : Fin 4) :
    Foreign (R5Inventory.r5Inventory.family
      (DelayStructuralOriginExclusion.bulkId b k)) := by
  rw [DelayStructuralOriginExclusion.bulk_family_eq]
  apply foreign_framed
  intro i e s h
  change (((DelayStructuralOriginExclusion.bulkSource b).gen i _).map
    FamilyOriginE.tag).map (FamilyOriginE.frameLabel k) = some s at h
  rw [Option.map_map] at h
  obtain ⟨a,_,hs⟩ := Option.map_eq_some_iff.mp h
  refine ⟨FamilyOriginE.tag a,k,origin_tag a,?_⟩
  simpa only [Function.comp_apply,DelayStructuralOriginBoundary.origin_frame_label_eq,
    frozen_eq_frame] using hs

theorem origin_seal_source (e : Direction 3) (s : String)
    (h : FamilyOriginE.seal0 e = some s) : Separated s := by
  simp only [FamilyOriginE.seal0,FamilyOriginE.mk] at h
  split_ifs at h <;> cases h
  · exact separated_namespace _ 'Q' (by decide) (by decide) (by decide) (by decide)
  · exact separated_first _ 'W' (by decide) (by decide)

theorem origin_seal_foreign (k : Fin 4) :
    Foreign (R5Inventory.r5Inventory.family (.originSeal k)) := by
  change Foreign (FamilyOriginE.sealFamily k)
  apply foreign_framed
  intro i e s h
  have hi : i.val = FamilyOriginE.rotate k FamilyOriginE.seal0 := by
    simpa only [List.mem_toFinset,List.mem_singleton] using i.property
  change i.val e = some s at h
  rw [hi] at h
  obtain ⟨a,ha,hs⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,k,origin_seal_source _ a ha,?_⟩
  simpa only [DelayStructuralOriginBoundary.origin_frame_label_eq,frozen_eq_frame] using hs

theorem char_zero_of_take (s : String) (c : Char)
    (h : s.toList.take 1 = [c]) : s.toList[0]? = some c := by
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons a as =>
    simp only [hs,List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at h
    simpa only [hs,List.getElem?_cons_zero] using congrArg some h

theorem origin_gate_head (k : Fin 4) :
    Separated (DelayStructuralOriginBoundary.gateHead k) := by
  apply separated_namespace _ 'B' _ (by decide) (by decide) (by decide)
  simp [DelayStructuralOriginBoundary.gateHead,String.toList_append]

theorem origin_gate_foreign (k : Fin 4) :
    Foreign (R5Inventory.r5Inventory.family (.originGate k)) := by
  change Foreign (FamilyOriginE.gate k)
  apply foreign_framed
  intro i e s h
  have hi : i.val = FamilyOriginE.gateTile k := by
    simpa only [List.mem_toFinset,List.mem_singleton] using i.property
  change i.val e = some s at h
  rw [hi] at h
  rcases DelayStructuralOriginBoundary.gate_face_classification k e s h with hw | hs
  · refine ⟨s,0,separated_first s 'W' (char_zero_of_take s 'W' hw) (by decide),?_⟩
    simp [SourceSpell.frame,SourceSpell.suffix]
  · exact ⟨_,k,origin_gate_head k,
      by simpa only [DelayStructuralOriginBoundary.origin_frame_label_eq,frozen_eq_frame]
        using hs.symm⟩

/-- The constructor groups proved here use direct prefixes, source semantic
labels, or origin wrappers. Replacement-based grammars are separate consumers. -/
def ConstructorForeign : R5Inventory.Fam → Prop
  | .bgate _ | .bgateSide _ _ | .cdprime _ | .fup _ | .leg _ | .race55 _
  | .originGate _ | .originProbeRace _ | .originRetCd _ | .originSeal _ => True
  | _ => False

theorem constructor_foreign (f : R5Inventory.Fam) (hf : ConstructorForeign f) :
    Foreign (R5Inventory.r5Inventory.family f) := by
  cases f with
  | bgate k => exact bgate_foreign k
  | bgateSide side outer => exact bgate_side_foreign side outer
  | cdprime k => exact cdprime_foreign k
  | fup side => exact fup_foreign side
  | leg k => exact leg_foreign k
  | race55 k => exact race_foreign k
  | originGate k => exact origin_gate_foreign k
  | originProbeRace k => exact origin_bulk_foreign .probeRace k
  | originRetCd k => exact origin_bulk_foreign .retCd k
  | originSeal k => exact origin_seal_foreign k
  | _ => exact False.elim hf

#print axioms entry_append
#print axioms char_append
#print axioms frame_char
#print axioms query_namespace
#print axioms query_char_four
#print axioms gate_namespace
#print axioms gate_char_four
#print axioms Separated
#print axioms separated_namespace
#print axioms separated_word
#print axioms Foreign
#print axioms foreign_frozen
#print axioms foreign_zero
#print axioms foreign_framed
#print axioms cdprime_source
#print axioms cdprime_foreign
#print axioms fup_source
#print axioms fup_foreign
#print axioms leg_spell
#print axioms leg_source
#print axioms leg_foreign
#print axioms gate_ne_namespace
#print axioms race_launch_side
#print axioms race_base_namespace
#print axioms race_spell
#print axioms race_foreign
#print axioms bgate_input
#print axioms bgate_launch
#print axioms bgate_foreign
#print axioms bgate_side_input
#print axioms bgate_side_foreign
#print axioms query_char_zero
#print axioms gate_char_zero
#print axioms separated_first
#print axioms origin_tag
#print axioms origin_bulk_foreign
#print axioms origin_seal_source
#print axioms origin_seal_foreign
#print axioms char_zero_of_take
#print axioms origin_gate_head
#print axioms origin_gate_foreign
#print axioms ConstructorForeign
#print axioms constructor_foreign
#check constructor_foreign
#check @foreign_framed
end Tile.Section4.U4.DelayDepositCatalogForeign
