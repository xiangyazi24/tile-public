/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositBoundaryEncoding
public import Tile.Construction.FrameZero.ApexSeamCatalogProduction
public import Tile.Construction.Labels.SourceLabelGrammar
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
import all Init.Data.Bool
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
import all Init.Omega.IntList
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
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.SizeOf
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
import all Init.Omega.Constraint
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
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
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


/-! The actual P5 fork replacement has no DELAY reset/tail/dlyx boundary
or TRAVEL header label. These face-level facts transfer the corresponding
whole-stock fibres from U0 to U5, independently of the old catalogue ledger. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

inductive Query where
  | reset (mode : Mode) (parity : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
  | tail (mode : Mode) (parity : Parity) (key : DKey)
  | excursion (mode : Mode) (parity : Parity) (phase : Nat)
      (bit first final : Bool) (index : Nat)

def querySpell : Query → String
  | .reset μ p t => Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t
  | .tail μ p k => Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork
  | .excursion μ p ph b f z n =>
      Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph b f z) (.excursionEdge n)

def framedQuery (q : Query) (j : Fin 4) : String :=
  Tile.Construction.Family.F0DelayTagged.render (querySpell q,j)

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem render_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (s,j) =
        Tile.Construction.Labels.SourceSpell.frame s j := by
  unfold Tile.Construction.Family.F0DelayTagged.render Tile.Construction.Labels.SourceSpell.frame
      Tile.Construction.Labels.SourceSpell.suffix
  split_ifs <;> simp [String.append_assoc]

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem side_zero (s : String) : Tile.Construction.Labels.SourceSpell.side s 0 = s ++ "#side0" := by
  unfold Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  rw [show "#side" ++ toString (0 : Fin 4).val = "#side0" from by decide]

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

/-- The side-zero edit changes a label on yp and preserves its three
source constructor alternatives. -/
theorem sideZeroFork_faces (p : Bool) (e : Direction 3) (g : String)
    (h : Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) e = some g) :
    g = Tile.Construction.Race.Race55Source.baseSpell (.guideFork p) ∨
      g = Tile.Construction.Labels.SourceSpell.side (Tile.Construction.Race.Race55Source.baseSpell
          (.resetTerminal p)) 0 ∨
      g = Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p) := by
  by_cases he : e = yp
  · subst e
    apply Or.inr ∘ Or.inl
    rw [side_zero]
    simpa [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork,
      GlueLift.liftTile_apply,Tile.Construction.Race.Race55Source.nativeTile,
          Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,xm,yp,zp] using h.symm
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,if_neg he] at h
    change (Tile.Construction.Race.Race55Source.nativeTile (.fork p) e).map
        Tile.Construction.Race.Race55Source.baseSpell = some g at h
    obtain ⟨b,hb,hg⟩ := Option.map_eq_some_iff.mp h
    have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb
    cases hp with
    | forkGuide => exact Or.inl hg.symm
    | forkReset => exact False.elim (he rfl)
    | forkLaunch => exact Or.inr (Or.inr hg.symm)

theorem oldFork_faces (k : Fin 4) (p : Bool) (e : Direction 3) (g : String)
    (h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e = some g) :
    g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
        (.guideFork p)) k ∨
      g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) 0) k ∨
      g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth p)) k := by
  simp only [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s,hs,hg⟩ := Option.map_eq_some_iff.mp h
  rcases sideZeroFork_faces p _ s hs with rfl | rfl | rfl
  · exact Or.inl (by simpa only [frozen_eq_frame] using hg.symm)
  · exact Or.inr (Or.inl (by simpa only [frozen_eq_frame] using hg.symm))
  · exact Or.inr (Or.inr (by simpa only [frozen_eq_frame] using hg.symm))

theorem query_ne_oldFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e ≠
        some (framedQuery q j) := by
  intro h
  obtain ⟨stem,μ,hm⟩ := query_mode q
  rcases oldFork_faces k p e _ h with hg | hr | hn
  · exact mode_ne_closed stem μ _ (guide_closed p) j k
      (by simpa only [framedQuery,hm] using hg)
  · exact mode_ne_side stem μ _ j k 0 (by simpa only [framedQuery,hm] using hr)
  · exact mode_ne_closed stem μ _ (launch_closed p) j k
      (by simpa only [framedQuery,hm] using hn)

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

theorem query_ne_seamFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k p e ≠ some (framedQuery q j) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    obtain ⟨stem,μ,hm⟩ := query_mode q
    exact mode_ne_side stem μ _ j 2 (k+2)
      (by simpa only [framedQuery,hm,seamLabel_eq] using (Option.some.inj h).symm)
  · exact query_ne_oldFork q j k p e

theorem U5_fibre_query (q : Query) (j : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some (framedQuery q j)) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e (some (framedQuery q j)) :=
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq e _
    (fun k p _ => query_ne_oldFork q j k p e)
    (fun k p _ => query_ne_seamFork q j k p e)

/-- A finite source-head discrepancy survives both arbitrary frame suffixes. -/
theorem frame_ne_of_take (a b : String) (n : Nat)
    (ha : n ≤ a.toList.length) (hb : n ≤ b.toList.length)
    (hne : a.toList.take n ≠ b.toList.take n) (j k : Fin 4) :
    Tile.Construction.Labels.SourceSpell.frame a j ≠ Tile.Construction.Labels.SourceSpell.frame b
        k := by
  intro h
  have ht := congrArg (fun s : String => s.toList.take n) h
  simp only [Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix,
      String.toList_append] at ht
  rw [List.take_append_of_le_length ha,List.take_append_of_le_length hb] at ht
  exact hne ht

theorem gate_ne_guide (μ : Mode) (p : Parity) (b : Bool) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
          (.guideFork b)) k := by
  rw [render_eq_frame]
  apply frame_ne_of_take _ _ 8
  all_goals cases μ <;> cases p <;> cases b <;> decide

theorem gate_ne_launch (μ : Mode) (p : Parity) (b : Bool) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth b)) k := by
  rw [render_eq_frame]
  apply frame_ne_of_take _ _ 35
  all_goals cases μ <;> cases p <;> cases b <;> decide

theorem gate_ne_resetSide (μ : Mode) (p : Parity) (b : Bool) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal b)) side) k := by
  rw [render_eq_frame]
  have hb : 8 ≤ (Tile.Construction.Race.Race55Source.baseSpell
      (.resetTerminal b)).toList.length := by
    cases b <;> decide
  apply frame_ne_of_take _ _ 8
  · cases μ <;> cases p <;> decide
  · simp only [Tile.Construction.Labels.SourceSpell.side,
      Tile.Construction.Labels.SourceSpell.suffix,String.toList_append,List.length_append]
    omega
  · simp only [Tile.Construction.Labels.SourceSpell.side,
      Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    rw [List.take_append_of_le_length hb]
    cases μ <;> cases p <;> cases b <;> decide

theorem gate_ne_oldFork (μ : Mode) (p : Parity) (j k : Fin 4) (b : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k b e ≠
      some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  intro h
  rcases oldFork_faces k b e _ h with hg | hr | hn
  · exact gate_ne_guide μ p b j k hg
  · exact gate_ne_resetSide μ p b j k 0 hr
  · exact gate_ne_launch μ p b j k hn

theorem gate_ne_seamFork (μ : Mode) (p : Parity) (j k : Fin 4) (b : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k b e ≠
      some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    exact gate_ne_resetSide μ p b j 2 (k+2)
      (by simpa only [seamLabel_eq] using (Option.some.inj h).symm)
  · exact gate_ne_oldFork μ p j k b e

theorem U5_fibre_gate (μ : Mode) (p : Parity) (j : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
        (some (Tile.Construction.Family.F0DelayTagged.render
            (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j))) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e
        (some (Tile.Construction.Family.F0DelayTagged.render
            (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j))) :=
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq e _
    (fun k b _ => gate_ne_oldFork μ p j k b e)
    (fun k b _ => gate_ne_seamFork μ p j k b e)

#check @U5_fibre_query
#print axioms Query
#print axioms querySpell
#print axioms framedQuery
#print axioms query_mode
#print axioms render_eq_frame
#print axioms frozen_eq_frame
#print axioms mode_ne_closed
#print axioms mode_ne_side
#print axioms append_closed
#print axioms rlab_closed
#print axioms side_zero
#print axioms guide_closed
#print axioms launch_closed
#print axioms sideZeroFork_faces
#print axioms oldFork_faces
#print axioms query_ne_oldFork
#print axioms seamLabel_eq
#print axioms query_ne_seamFork
#print axioms U5_fibre_query
#print axioms frame_ne_of_take
#print axioms gate_ne_guide
#print axioms gate_ne_launch
#print axioms gate_ne_resetSide
#print axioms gate_ne_oldFork
#print axioms gate_ne_seamFork
#print axioms U5_fibre_gate
end Tile.Construction.Passes.Delay.DepositProbeTailBoundary
