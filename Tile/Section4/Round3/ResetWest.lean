/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbeResetData
public import Tile.Section4.Round3.R5Q6NativeSpell
public import Tile.Section4.U4.Z10BStructuralBase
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
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Z10BLabelData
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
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
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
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


set_option autoImplicit false

namespace Tile.Section4.Round3.ResetWest

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

noncomputable section
attribute [local irreducible] R5Platform.platform

/-- Only the actual generation-parity conversion. -/
def parityBit : Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetWest_length (p : Q6serGen.Parity) :
    (Q6serGen.resetWest p).length = 30 := by
  cases p <;> rfl

/-- An occurrence in the ORIGINAL numeric piece; no new row table. -/
def westEntry (p : Q6serGen.Parity) (i : Fin 30) :
    PassDriverChain.Entry :=
  (Q6serGen.resetWest p)[i.val]'(by
    rw [resetWest_length]
    exact i.isLt)

/-- The same occurrence index in the existing source path. -/
def westIndex (i : Fin 30) :
    Fin (Q6StructuralProbeResetLN.points .west).length :=
  ⟨i.val, by
    simpa only [Q6StructuralProbeResetLN.points,
      Q6StructuralStitch.points, List.length_map, List.length_range]
      using i.isLt⟩

def westRole (p : Q6serGen.Parity) (i : Fin 30) :
    Q6StructuralProbeResetLN.Role :=
  .serial (parityBit p) .west (westIndex i)

/-- Decode and spell using the original numeric renderer. -/
def renderEntry (e : PassDriverChain.Entry) : PhysicalMove 3 String :=
  ((PassDriverChain.dec e).1,
    GlueLift.liftTile Z10BString.labelName (PassDriverChain.dec e).2)

abbrev rawWest (p : Q6serGen.Parity) (i : Fin 30) :
    PhysicalTile 3 String :=
  (renderEntry (westEntry p i)).2

/-- Source geometry in the actual numeric column frame, translated by +31. -/
def sourceMove (p : Q6serGen.Parity) (i : Fin 30) :
    PhysicalMove 3 String :=
  let q := (Q6StructuralProbeResetLN.points .west)[(westIndex i).val]'
    (westIndex i).isLt
  (Position.translate (pos 31 0 0) (PassDriverChain.cellPos q),
    Q6StructuralProbeResetLN.faces (westRole p i))

/-- Ordered enumeration of THIS thirty-entry piece only. -/
theorem resetWest_entries (p : Q6serGen.Parity) :
    Q6serGen.resetWest p = (List.finRange 30).map (westEntry p) := by
  cases p <;> rfl

theorem west_position (p : Q6serGen.Parity) (i : Fin 30) :
    (renderEntry (westEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

/--
Exact six-face numeric-to-source identity. Only the fixed resetWest piece
is split: 30 occurrences, 2 parities, 6 faces. Neither stock membership
nor an automaton's state space is enumerated.
-/
theorem numeric_spell (p : Q6serGen.Parity) (i : Fin 30) :
    rawWest p i = Q6StructuralProbeResetLN.faces (westRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Whole-piece ordered correspondence, positions AND full physical tiles. -/
theorem numeric_source_list (p : Q6serGen.Parity) :
    (Q6serGen.resetWest p).map renderEntry =
      (List.finRange 30).map (sourceMove p) := by
  rw [resetWest_entries, List.map_map]
  apply congrArg (fun f : Fin 30 → PhysicalMove 3 String =>
    (List.finRange 30).map f)
  funext i
  exact Prod.ext (west_position p i) (numeric_spell p i)

/-- The complete west source piece is blank upward, independently of parity. -/
theorem source_zp (p : Q6serGen.Parity) (i : Fin 30) :
    Q6StructuralProbeResetLN.faces (westRole p i) zp = none := by
  fin_cases i <;> rfl

/-- Membership uses the RETAINED semantic role, not a fixture index. -/
theorem source_mem_base (p : Q6serGen.Parity) (i : Fin 30) :
    Q6StructuralProbeResetLN.faces (westRole p i) ∈
      Z10BStructural.base.stock := by
  have hr : Q6StructuralProbeResetLN.faces (westRole p i) ∈
      Z10BStructuralProbe.resetFamily.stock :=
    (Z10BStructuralProbe.mem_reset_stock _).2
      ⟨westRole p i, rfl, rfl⟩
  have hc : Q6StructuralProbeResetLN.faces (westRole p i) ∈
      Z10BStructuralCore.coreFamily.stock :=
    (Z10BStructuralCore.mem_core_stock _).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))
  exact (Z10BStructural.mem_base_stock _).2 (Or.inr (Or.inr hc))

/-- The actual catalog z10b row, in any physical frame. -/
theorem framed_source_mem_old_stock (j : Fin 4)
    (p : Q6serGen.Parity) (i : Fin 30) :
    FrozenFrames.tile j (Q6StructuralProbeResetLN.faces (westRole p i)) ∈
      R5Inventory.r5Inventory.stock := by
  rw [Inventory.mem_stock]
  refine ⟨R5Inventory.Fam.z10b j, ?_⟩
  change FrozenFrames.tile j
    (Q6StructuralProbeResetLN.faces (westRole p i)) ∈
      (FrozenFrames.family j Z10BStructural.base).stock
  exact FrozenFrames.mem_stock_image (source_mem_base p i)

theorem framed_source_zp (j : Fin 4)
    (p : Q6serGen.Parity) (i : Fin 30) :
    FrozenFrames.tile j
      (Q6StructuralProbeResetLN.faces (westRole p i)) zp = none := by
  have hz : (FrameAction.dirPerm (QT.rhoPow j.val)).symm zp = zp := by
    fin_cases j <;> rfl
  rw [FrozenFrames.tile_apply, hz, source_zp]
  rfl

/-- Literal terminal key geometry, not a stock census. -/
private theorem sourceFork_zp_ne_none (b : Bool) :
    P5ForkReplacementDesign.sourceFork b zp ≠ none := by
  cases b <;> intro h <;> cases h

private theorem oldFork_zp_ne_none (j : Fin 4) (b : Bool) :
    P5ForkReplacementDesign.oldFork j b zp ≠ none := by
  fin_cases j <;> cases b <;> intro h <;> cases h

/-- Every framed source west tile survives the actual physical Delete6 test. -/
theorem framed_source_not_Delete6 (j : Fin 4)
    (p : Q6serGen.Parity) (i : Fin 30) :
    ¬ P5ForkReplacementDesign.Delete6
      (FrozenFrames.tile j
        (Q6StructuralProbeResetLN.faces (westRole p i))) := by
  rintro ⟨s, b, _, he⟩
  have hh : P5ForkReplacementDesign.oldFork (s + 2) b zp = none := by
    change P5ForkReplacementDesign.oldKey s b zp = none
    rw [← he]
    exact framed_source_zp j p i
  exact oldFork_zp_ne_none (s + 2) b hh

/-! The requested Q6SER WorkingReset target is a different physical family. -/

def westInName (p : Q6serGen.Parity) : String :=
  Q6StructuralProbeResetLN.spell (.westIn (parityBit p))

theorem first_entries :
    westEntry .even 0 = (29, 8, 5, 93402) ∧
    westEntry .odd 0 = (29, 8, 5, 93431) := ⟨rfl, rfl⟩

/-- Explicit six-face values of the actual first numeric occurrence. -/
theorem first_six_faces (p : Q6serGen.Parity) :
    rawWest p 0 xm = some
        (Q6StructuralProbeResetLN.spell (.edge (parityBit p) .west 0)) ∧
    rawWest p 0 xp = some (westInName p) ∧
    rawWest p 0 ym = none ∧ rawWest p 0 yp = none ∧
    rawWest p 0 zm = none ∧ rawWest p 0 zp = none := by
  simp only [numeric_spell]
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

private theorem prefix_char_three (k : Nat) (pre mid tail : String)
    (hk : k < pre.toList.length) :
    ((pre ++ mid) ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.append_assoc]
  exact prefix_char k pre (mid ++ tail) hk

private theorem working_namespace_ne (p : Q6serGen.Parity) (s : String) :
    Q6StructuralWorkingReset.namespaceReset s ≠ westInName p := by
  intro he
  have hc := congrArg (fun t : String => t.toList[7]?) he
  have hn : (Q6StructuralWorkingReset.namespaceReset s).toList[7]? =
      some 'Q' := by
    change (("c43-r1-Q6SER-working-reset[" ++ s) ++ "]").toList[7]? = _
    have hp : ("c43-r1-Q6SER-working-reset[" : String).toList[7]? = some 'Q' := by
      decide
    with_reducible exact ((prefix_char_three 7 "c43-r1-Q6SER-working-reset["
      s "]" (by decide)).trans hp)
  have hw : (westInName p).toList[7]? = some 'r' := by
    cases p <;> rfl
  rw [hn, hw] at hc
  cases hc

private theorem working_entry_ne (p : Q6serGen.Parity) :
    Q6StructuralWorkingReset.resetEntry ≠ westInName p := by
  cases p <;> decide

private theorem working_return_ne (p : Q6serGen.Parity) :
    Q6StructuralWorkingReset.returnEntry ≠ westInName p := by
  cases p <;> decide

private theorem working_first_ne (p : Q6serGen.Parity)
    (ph : Q6StructuralStitch.ResetPhase) :
    Q6StructuralWorkingReset.firstLabel ph ≠ westInName p := by
  cases ph with
  | tail => exact working_entry_ne p
  | lowerFirst => exact working_namespace_ne p _
  | lowerMiddle => exact working_namespace_ne p _
  | west => exact working_namespace_ne p _
  | head => exact working_namespace_ne p _

private theorem working_final_ne (p : Q6serGen.Parity)
    (ph : Q6StructuralStitch.ResetPhase) :
    Q6StructuralWorkingReset.finalLabel ph ≠ westInName p := by
  cases ph with
  | tail => exact working_namespace_ne p _
  | lowerFirst => exact working_namespace_ne p _
  | lowerMiddle => exact working_namespace_ne p _
  | west => exact working_namespace_ne p _
  | head => exact working_return_ne p

private theorem working_edge_ne (p : Q6serGen.Parity)
    (ph : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Q6StructuralWorkingReset.edge ph k ≠ westInName p :=
  working_namespace_ne p _

/-- Constructor analysis only: no working-reset path positions are enumerated. -/
theorem working_faces_exclude_westIn (p : Q6serGen.Parity)
    (r : Q6StructuralWorkingReset.ResetRole) (d : Direction 3) :
    Q6StructuralWorkingReset.faces r d ≠ some (westInName p) := by
  intro h
  rcases r with ⟨ph, i⟩ | first
  · change Q6StructuralWorkingReset.resetTile ph i d = _ at h
    unfold Q6StructuralWorkingReset.resetTile at h
    split_ifs at h <;>
      first
      | exact working_first_ne p _ (Option.some.inj h)
      | exact working_edge_ne p _ _ (Option.some.inj h)
      | exact working_final_ne p _ (Option.some.inj h)
      | cases h
  · change Q6StructuralWorkingReset.resetFork first d = _ at h
    unfold Q6StructuralWorkingReset.resetFork at h
    split_ifs at h <;>
      first
      | exact working_namespace_ne p _ (Option.some.inj h)
      | exact working_first_ne p _ (Option.some.inj h)
      | cases h

/-- Literal obstruction: not even a different WorkingReset role can fit. -/
theorem firstWest_ne_workingReset (p : Q6serGen.Parity)
    (r : Q6StructuralWorkingReset.ResetRole) :
    rawWest p 0 ≠ Q6StructuralWorkingReset.faces r := by
  intro he
  apply working_faces_exclude_westIn p r xp
  exact (congrFun he xp).symm.trans (first_six_faces p).2.1

/-- Thus no occurrence-to-WorkingReset assignment exists for this piece. -/
theorem no_workingReset_correspondence (p : Q6serGen.Parity) :
    ¬ ∃ roles : Fin 30 → Q6StructuralWorkingReset.ResetRole,
      ∀ i, rawWest p i = Q6StructuralWorkingReset.faces (roles i) := by
  rintro ⟨roles, hroles⟩
  exact firstWest_ne_workingReset p (roles 0) (hroles 0)

#print axioms numeric_spell
#print axioms numeric_source_list
#print axioms source_mem_base
#print axioms framed_source_not_Delete6
#print axioms first_six_faces
#print axioms working_faces_exclude_westIn
#print axioms firstWest_ne_workingReset
#print axioms no_workingReset_correspondence

end
end Tile.Section4.Round3.ResetWest
