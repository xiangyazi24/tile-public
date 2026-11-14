/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarEvenHeadQ6E
public import Tile.Section4.Round3.P5TOwnPlatform
public import Tile.Section4.Round3.R5StarOrientationRetention
public import Tile.Section4.Round3.R5StarOrientationSeed
public import Tile.Section4.Round3.R5StarHeadNewExclusion
import all Init.Data.Repr
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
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
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData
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

namespace Tile.Section4.Round3.R5StarEvenHeadInstalled

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralReader Q6StructuralSpelling
open R5StarOutgoingSource.PaperStatic R5StarOrientationHeads

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N R5StarConstruction.simulator

abbrev receiverBase : PhysicalTile 3 String := R5StarEvenHeadStation.receiver

def receiver (turn : Fin 4) : PhysicalTile 3 String :=
  FrozenFrames.tile turn receiverBase

def receiverPred (turn : Fin 4) : Direction 3 :=
  P5TOwnFibre.turn turn xm

theorem receiverBase_input : receiverBase xm = some (outputLabel false) :=
  R5StarEvenHeadStation.receiver_input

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
  simp [receiverBase, R5StarEvenHeadStation.receiver,
    Q6StructuralEvenStation.spellTile, Q6StructuralEvenStation.reader,
    Q6StructuralEvenStation.evenSpell, readerTile, rawTile,
    Q6StructuralTransition.hasTail, hi, ho]

theorem receiverBase_closed (e : Direction 3) (label : String)
    (h : receiverBase e = some label) : SourceLabelGrammar.Closed label := by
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

theorem headLabel_closed : Q6ESourceLabels.Closed (outputLabel false) := (rfl)

theorem receiver_support (turn : Fin 4) (e : Direction 3)
    (h : receiver turn e ≠ none) : e = receiverPred turn ∨ e = output turn := by
  have hb : receiverBase ((P5TOwnFibre.turn turn).symm e) ≠ none :=
    (DelayDepositRepairStock.map_ne_none (FrozenFrames.label turn) _).mp h
  rcases receiverBase_support _ hb with hi | ho
  · left
    have he := congrArg (P5TOwnFibre.turn turn) hi
    simpa only [Equiv.apply_symm_apply, receiverPred] using he
  · right
    have he := congrArg (P5TOwnFibre.turn turn) ho
    simpa only [Equiv.apply_symm_apply, output] using he

theorem receiver_input (turn : Fin 4) :
    receiver turn (receiverPred turn) =
      some (FrozenFrames.label turn (outputLabel false)) := by
  change FrozenFrames.tile turn receiverBase (P5TOwnFibre.turn turn xm) = _
  rw [P5TOwnFibre.tile_turn, receiverBase_input] <;> rfl

theorem receiver_output (turn : Fin 4) :
    receiver turn (output turn) =
      some (FrozenFrames.label turn (labelSpell (.north (.ln false .head 1)))) := by
  change FrozenFrames.tile turn receiverBase (P5TOwnFibre.turn turn xp) = _
  rw [P5TOwnFibre.tile_turn, receiverBase_output] <;> rfl

theorem receiverPred_eq_opposite (turn : Fin 4) :
    receiverPred turn = (output turn).opposite :=
  P5TOwnFibre.turn_opp turn xp

theorem receiverBase_member : receiverBase ∈ R5Q6Lo3Q6EStructural.sourceBase.stock :=
  R5StarEvenHeadQ6E.receiver_member_sourceBase

theorem receiver_member_U0 (turn : Fin 4) :
    receiver turn ∈ R5Inventory.r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.q6e turn, ?_⟩
  rw [P5TOwnPlatform.q6e_stock]
  exact Finset.mem_image.mpr ⟨receiverBase, receiverBase_member, rfl⟩

theorem receiver_not_delete6 (turn : Fin 4) :
    ¬ P5ForkReplacementDesign.Delete6 (receiver turn) := by
  intro hd
  obtain ⟨j,p,_,he⟩ := (P5SeamRepair.delete6_iff _).mp hd
  have hc : DelayDepositRepairStock.PortCover (receiver turn) :=
    ⟨receiverPred turn, output turn, receiver_support turn⟩
  rw [he] at hc
  exact DelayDepositRepairStock.not_cover_of_three _
    (DelayDepositRepairStock.oldFork_three j p) hc

theorem receiver_seam_identity (turn : Fin 4) :
    P5SeamRepair.seamRepairAll (receiver turn) = receiver turn :=
  P5SeamRepair.seamRepairAll_of_not_delete6 _ (receiver_not_delete6 turn)

/-- The generic frame theorem is instantiated with True, never with an
unproved P5 label-class membership assertion. -/
theorem q6e_installed_fibre (turn frame : Fin 4) :
    (P5SeamRepair.r5InventorySeam.family (.q6e frame)).fibre
      (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) =
        if frame = turn then {receiver turn} else ∅ := by
  have hbase : R5Q6Lo3Q6EStructural.sourceBase.fibre xm
      (some (outputLabel false)) = {receiverBase} :=
    R5StarEvenHeadQ6E.sourceBase_fibre
  have h := P5TOwnFibre.recv_frame
    R5Q6Lo3Q6EStructural.sourceBase (R5Inventory.r5Inventory.family (.q6e frame))
    frame (P5TOwnPlatform.q6e_stock frame)
    (fun _ => True) (fun _ _ _ => True.intro)
    (P5TOwnFibre.classShaped_q6e (fun _ => True)) (fun _ => True.intro)
    turn (outputLabel false) headLabel_closed True.intro xm
  rw [hbase, Finset.image_singleton] at h
  change (P5SeamRepair.r5InventorySeam.family (.q6e frame)).fibre
    (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) =
      (if frame = turn then {P5SeamRepair.seamRepairAll (receiver turn)} else ∅) at h
  simpa only [receiver_seam_identity] using h

theorem q6e_same_frame_fibre (turn : Fin 4) :
    (P5SeamRepair.r5InventorySeam.family (.q6e turn)).fibre
      (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) =
        {receiver turn} := by
  rw [q6e_installed_fibre, if_pos rfl]

theorem q6e_other_frame_fibre (turn frame : Fin 4) (h : frame ≠ turn) :
    (P5SeamRepair.r5InventorySeam.family (.q6e frame)).fibre
      (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) = ∅ := by
  rw [q6e_installed_fibre, if_neg h]

theorem q6e_receiver_frame (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (P5SeamRepair.r5InventorySeam.family (.q6e frame)).stock)
    (hf : tile (output turn).opposite =
      some (FrozenFrames.label turn (outputLabel false))) :
    frame = turn ∧ tile = receiver turn := by
  have hm : tile ∈ (P5SeamRepair.r5InventorySeam.family (.q6e frame)).fibre
      (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) :=
    Family.mem_fibre.mpr ⟨ht, by simpa only [receiverPred_eq_opposite] using hf⟩
  rw [q6e_installed_fibre] at hm
  by_cases hframe : frame = turn
  · rw [if_pos hframe] at hm
    exact ⟨hframe, Finset.mem_singleton.mp hm⟩
  · rw [if_neg hframe] at hm
    exact False.elim (Finset.notMem_empty _ hm)

/-- Actual U5 row membership and the real opposite HEAD face suffice. -/
theorem q6e_receiver_unique (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (P5SeamRepair.r5InventorySeam.family (.q6e frame)).stock)
    (hf : tile (output turn).opposite =
      some (FrozenFrames.label turn (outputLabel false))) : tile = receiver turn :=
  (q6e_receiver_frame turn frame tile ht hf).2

theorem receiver_member_q6e_U5 (turn : Fin 4) :
    receiver turn ∈ (P5SeamRepair.r5InventorySeam.family (.q6e turn)).stock := by
  have hm : receiver turn ∈ (P5SeamRepair.r5InventorySeam.family (.q6e turn)).fibre
      (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) := by
    rw [q6e_same_frame_fibre]
    exact Finset.mem_singleton_self _
  exact (Family.mem_fibre.mp hm).1

theorem receiver_member_U5 (turn : Fin 4) :
    receiver turn ∈ P5SeamRepair.r5InventorySeam.stock :=
  Inventory.mem_stock.mpr ⟨.q6e turn, receiver_member_q6e_U5 turn⟩

theorem receiver_not_E (turn : Fin 4) : receiver turn ∉ DelayDepositRepairStock.E :=
  R5StarOrientationRetention.frozen_closed_not_E receiverBase receiverBase_closed turn

theorem receiver_member_retained (turn : Fin 4) :
    receiver turn ∈ (DelayDepositRepairStock.retainedFamily (.q6e turn)).stock := by
  obtain ⟨i,hi⟩ := Family.mem_stock.mp (receiver_member_q6e_U5 turn)
  apply Family.mem_stock_restrict.mpr
  refine ⟨i, ?_, hi⟩
  rw [hi]
  exact receiver_not_E turn

theorem receiver_member_star (turn : Fin 4) :
    receiver turn ∈ DelayDepositRepairStock.starInventory.stock :=
  DelayDepositRepairStock.old_mem_star _ (receiver_member_U5 turn) (receiver_not_E turn)

/-- E subtraction keeps this exact fibre and adds no row-local aliases. -/
theorem q6e_retained_fibre (turn frame : Fin 4) :
    (DelayDepositRepairStock.retainedFamily (.q6e frame)).fibre
      (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) =
        if frame = turn then {receiver turn} else ∅ := by
  ext tile
  constructor
  · intro hm
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp hm
    obtain ⟨i,_,hi⟩ := Family.mem_stock_restrict.mp ht
    have hs : tile ∈ (P5SeamRepair.r5InventorySeam.family (.q6e frame)).stock :=
      Family.mem_stock.mpr ⟨i,hi⟩
    have hm' : tile ∈ (P5SeamRepair.r5InventorySeam.family (.q6e frame)).fibre
        (receiverPred turn) (some (FrozenFrames.label turn (outputLabel false))) :=
      Family.mem_fibre.mpr ⟨hs,hf⟩
    rwa [q6e_installed_fibre] at hm'
  · intro hm
    by_cases hframe : frame = turn
    · subst frame
      rw [if_pos rfl] at hm
      have ht := Finset.mem_singleton.mp hm
      subst tile
      exact Family.mem_fibre.mpr ⟨receiver_member_retained turn, receiver_input turn⟩
    · rw [if_neg hframe] at hm
      exact False.elim (Finset.notMem_empty _ hm)

theorem receiver_nonblank (turn : Fin 4) :
    R5StarOutgoingSource.PaperStatic.nonblank (receiver turn) = true :=
  R5StarOrientationProjection.nonblank_of_face _ _ _ (receiver_input turn)

theorem receiverPred_ne_zp (turn : Fin 4) : receiverPred turn ≠ zp := by
  intro h
  have he : P5TOwnFibre.turn turn xm = P5TOwnFibre.turn turn zp :=
    h.trans (R5StarOrientationGates.rotation_zp turn).symm
  have hbad : (xm : Direction 3) = zp := (P5TOwnFibre.turn turn).injective he
  cases hbad

/-- The universal exposure theorem covers every initialized receiver alias. -/
theorem receiver_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (receiver turn)) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (receiverPred turn)) = some tile :=
  R5StarOrientationSeed.occupied_of_input_ne_zp code hcode hseed position _ _ _
    hvalue (receiver_input turn) (receiverPred_ne_zp turn)

noncomputable def childRole (turn : Fin 4) : R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨receiver turn, (R5StarOrientationProjection.mem_nonblankStock_iff _).mpr
    ⟨receiver_member_star turn, receiver_nonblank turn⟩⟩

def childPred (turn : Fin 4) : Direction 3 := receiverPred turn

theorem child_input (turn : Fin 4) :
    ∃ label : String, (childRole turn).val (childPred turn) = some label :=
  ⟨FrozenFrames.label turn (outputLabel false), receiver_input turn⟩

theorem child_seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3) (turn : Fin 4)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (childRole turn).val) :
    ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (childPred turn)) = some tile :=
  receiver_seed_occupied code hcode hseed position turn hvalue

/-- Existing new-DELAY exclusion is reusable at this exact child input. -/
theorem new_no_receiver (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ DelayDepositRepairStock.N) :
    tile (receiverPred turn) ≠ some (FrozenFrames.label turn (outputLabel false)) :=
  R5StarHeadNewExclusion.N_no_head false turn tile ht (receiverPred turn)

end Tile.Section4.Round3.R5StarEvenHeadInstalled

#check Tile.Section4.Round3.R5StarEvenHeadInstalled.q6e_installed_fibre
#check Tile.Section4.Round3.R5StarEvenHeadInstalled.q6e_receiver_unique
#check Tile.Section4.Round3.R5StarEvenHeadInstalled.q6e_retained_fibre
#check Tile.Section4.Round3.R5StarEvenHeadInstalled.receiver_member_star
#check Tile.Section4.Round3.R5StarEvenHeadInstalled.child_seed_occupied
#print axioms Tile.Section4.Round3.R5StarEvenHeadInstalled.q6e_receiver_unique
#print axioms Tile.Section4.Round3.R5StarEvenHeadInstalled.receiver_member_star
#print axioms Tile.Section4.Round3.R5StarEvenHeadInstalled.child_seed_occupied
