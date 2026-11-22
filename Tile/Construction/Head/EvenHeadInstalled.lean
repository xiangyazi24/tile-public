/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Head.EvenHeadPrefixEven
public import Tile.Construction.Probe.TailOwnPlatform
public import Tile.Construction.Orientation.Retention
public import Tile.Construction.Orientation.Seed
public import Tile.Construction.Head.NewExclusion
import all Init.Data.Repr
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
import all Init.Core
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Option.NAry
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Mathlib.Data.Nat.Bits
import all Init.WFExtrinsicFix
import all Init.Data.Int.DivMod.Basic
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Data.Bool
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Tactics
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Data.Finset.Sort
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Ord.String
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Logic.Function.Iterate
import all Mathlib.Logic.Nonempty
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Finset.Lattice.Fold
import all Mathlib.Order.Lattice.Nat
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Multiset.Fold
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Order.BoundedOrder.Basic
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Data.Fintype.Inv
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Data.Fintype.EquivFin
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.Data.List.Sort.Basic
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Finset.Basic
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Logic.Basic
import all Init.Classical
import all Mathlib.Order.TypeTags
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Fin.Basic
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Multiset.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Order.RelClasses
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Data.Finset.Fold
import all Init.Data.Nat.Log2
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Data.String.Basic
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Order.Notation
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Order.Lex
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Order.PiLex
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.ExistsUnique
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Order.WithBot
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Order.Nat
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# Installed even HEAD LN receiver, exact Q6E frame fibre, and initial base

Source-only draft at 8378e6d1f28c0c328a8b194865de5360be54059c. Not CHECKed.
The full source-primary Q6E fibre is carried through the real P5 installation
using recv_frame with class True. The frame-zero LN receiver has exactly two
nonblank faces, so it survives P5. Its closed source labels also exclude E.

All membership statements use the actual U0/U5/U* objects. The seed statement
quantifies every initialized physical alias. Foreign U5 rows are deliberately
outside this local family theorem; no all-stock contact closure is asserted.

Imported computational dependency audit: recv_frame/classShaped_q6e and their
source modules retain existing finite literal/frame proofs and Q6E source
grammar proofs. Those source interfaces were not rechecked here. This module
adds no decision tactic, stock evaluation, resource override or certificate
premise.
-/
set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadInstalled

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

abbrev receiverBase : PhysicalTile 3 String := Tile.Construction.Head.EvenHeadStation.receiver

def receiver (turn : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn receiverBase

def receiverPred (turn : Fin 4) : Direction 3 :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn xm

theorem receiverBase_input : receiverBase xm = some (outputLabel false) :=
  Tile.Construction.Head.EvenHeadStation.receiver_input

theorem receiverBase_output :
    receiverBase xp = some (labelSpell (.north (.ln false .head 1))) := rfl

theorem receiverBase_support (e : Direction 3) (h : receiverBase e ≠ none) :
    e = xm ∨ e = xp := by
  by_cases hi : e = xm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  simp [receiverBase, Tile.Construction.Head.EvenHeadStation.receiver,
    Tile.Construction.Prefix.EvenStation.spellTile, Tile.Construction.Prefix.EvenStation.reader,
    Tile.Construction.Prefix.EvenStation.evenSpell, readerTile, rawTile,
    Tile.Construction.Prefix.Transition.hasTail, hi, ho]

theorem receiverBase_closed (e : Direction 3) (label : String)
    (h : receiverBase e = some label) : Tile.Construction.Labels.SourceLabelGrammar.Closed
        label := by
  have hn : receiverBase e ≠ none := by
    rw [h]
    exact Option.some_ne_none label
  rcases receiverBase_support e hn with hi | ho
  · subst e
    have hl : label = outputLabel false :=
      Option.some.inj (h.symm.trans receiverBase_input)
    rw [hl] <;> rfl
  · subst e
    have hl : label = labelSpell (.north (.ln false .head 1)) :=
      Option.some.inj (h.symm.trans receiverBase_output)
    rw [hl] <;> rfl

theorem headLabel_closed : Tile.Construction.Prefix.EvenSourceLabels.Closed (outputLabel false) :=
    (rfl)

theorem receiver_support (turn : Fin 4) (e : Direction 3)
    (h : receiver turn e ≠ none) : e = receiverPred turn ∨ e = output turn := by
  have hb : receiverBase ((Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn).symm e) ≠
      none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases receiverBase_support _ hb with hi | ho
  · left
    have he := congrArg (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn) hi
    simpa only [Equiv.apply_symm_apply, receiverPred] using he
  · right
    have he := congrArg (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn) ho
    simpa only [Equiv.apply_symm_apply, output] using he

theorem receiverPred_eq_opposite (turn : Fin 4) :
    receiverPred turn = (output turn).opposite :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.turn_opp turn xp

theorem receiver_not_delete6 (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (receiver turn) := by
  intro hd
  obtain ⟨j,p,_,he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have hc : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover (receiver turn) :=
    ⟨receiverPred turn, output turn, receiver_support turn⟩
  rw [he] at hc
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hc

theorem receiver_seam_identity (turn : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (receiver turn) = receiver turn :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (receiver_not_delete6 turn)

/-- The generic frame theorem is instantiated with True, never with an
unproved P5 label-class membership assertion. -/
theorem q6e_installed_fibre (turn frame : Fin 4) :
    (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e frame)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
        if frame = turn then {receiver turn} else ∅ := by
  have hbase : Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre xm
      (some (outputLabel false)) = {receiverBase} :=
    Tile.Construction.Head.EvenHeadPrefixEven.sourceBase_fibre
  have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e frame))
    frame (Tile.Construction.Probe.TailOwnPlatform.q6e_stock frame)
    (fun _ => True) (fun _ _ _ => True.intro)
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.classShaped_q6e (fun _ => True))
        (fun _ => True.intro)
    turn (outputLabel false) headLabel_closed True.intro xm
  rw [hbase, Finset.image_singleton] at h
  change (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e frame)).fibre
    (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
      (if frame = turn then {Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
                              (receiver turn)} else ∅) at h
  simpa only [receiver_seam_identity] using h

theorem q6e_same_frame_fibre (turn : Fin 4) :
    (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e turn)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
        {receiver turn} := by
  rw [q6e_installed_fibre, if_pos rfl]

theorem q6e_receiver_frame (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6e frame)).stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :
    frame = turn ∧ tile = receiver turn := by
  have hm : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
      (.q6e frame)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, by simpa only [receiverPred_eq_opposite]
                                                            using hf⟩
  rw [q6e_installed_fibre] at hm
  by_cases hframe : frame = turn
  · rw [if_pos hframe] at hm
    exact ⟨hframe, Finset.mem_singleton.mp hm⟩
  · rw [if_neg hframe] at hm
    exact False.elim (Finset.notMem_empty _ hm)

/-- Actual U5 row membership and the real opposite HEAD face suffice. -/
theorem q6e_receiver_unique (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6e frame)).stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) : tile =
          receiver turn :=
  (q6e_receiver_frame turn frame tile ht hf).2

theorem receiver_member_q6e_U5 (turn : Fin 4) :
    receiver turn ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6e turn)).stock := by
  have hm : receiver turn ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
      (.q6e turn)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn
          (outputLabel false))) := by
    rw [q6e_same_frame_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Family.mem_fibre.mp hm).1

theorem receiver_member_U5 (turn : Fin 4) :
    receiver turn ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.q6e turn, receiver_member_q6e_U5 turn⟩

theorem receiver_not_E (turn : Fin 4) : receiver turn ∉
    Tile.Construction.Passes.Delay.DepositRepairStock.E :=
  Tile.Construction.Orientation.Retention.frozen_closed_not_E receiverBase receiverBase_closed turn

theorem receiver_member_star (turn : Fin 4) :
    receiver turn ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (receiver_member_U5 turn)
      (receiver_not_E turn)

end Tile.Construction.Head.EvenHeadInstalled

#check Tile.Construction.Head.EvenHeadInstalled.q6e_installed_fibre
#check Tile.Construction.Head.EvenHeadInstalled.q6e_receiver_unique
#check Tile.Construction.Head.EvenHeadInstalled.receiver_member_star
#print axioms Tile.Construction.Head.EvenHeadInstalled.q6e_receiver_unique
#print axioms Tile.Construction.Head.EvenHeadInstalled.receiver_member_star
