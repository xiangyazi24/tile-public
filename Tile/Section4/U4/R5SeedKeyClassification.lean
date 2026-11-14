/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedInput
public import Tile.Section4.U4.R5SeedInventory
public import Tile.Simulation.CanonicalSeedSerialization
public import Tile.Section4.U4.FamilySeedTdn12Runtime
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
import all Init.Prelude
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.List.Defs
import all Init.Data.List.Basic
import all Mathlib.Data.List.Basic
import all Mathlib.Data.Multiset.Defs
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
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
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


/-!
# Source-family classification of the concrete R5 macroseed keys

This module classifies the concrete active-frame seed keys in source families.
Private tree keys use the SEED node/root constructors; runtime keys use the
positioned TDN station, guide, fork, and keyed-route constructors. The eight
committed templates are checked against those formulaic source producers.
-/

set_option autoImplicit false
-- Definitional reduction traverses the committed 440-entry source templates.
-- The default depth fails in the structural List/Finset membership proofs.

namespace Tile.Section4.U4.R5SeedKeyClassification

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed
open Tile.Section4.Round3
open MacroSeedR5Valid MacroSeedR5Glue
open R5SeedInventory
open FamilySeedTdn12Runtime (SourceRole sourceTile stationCount)

/-! ## A source SEED node decoder -/

/-- The five non-parent face slots, in the bit order of `FamilySeed.node`. -/
private def childSlot (parent : Fin 6) (i : Fin 5) : Fin 6 :=
  if h : i.val < parent.val then ⟨i.val, by omega⟩
  else ⟨i.val + 1, by omega⟩

private def childIndex (parent j : Fin 6) (_h : j ≠ parent) : Fin 5 :=
  if hj : j.val < parent.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by omega⟩

private theorem childSlot_index (parent j : Fin 6) (h : j ≠ parent) :
    childSlot parent (childIndex parent j h) = j := by
  by_cases hj : j.val < parent.val
  · apply Fin.ext
    simp [childSlot, childIndex, hj]
  · have hpv : parent.val < j.val := by
      have : j.val ≠ parent.val := by
        intro he
        exact h (Fin.ext he)
      omega
    have hnot : ¬j.val - 1 < parent.val := by omega
    apply Fin.ext
    simp [childSlot, childIndex, hj, hnot]
    omega

/-- Read the source node mask directly from the five child faces. -/
private def nodeMask (parent : Fin 6) (t : PhysicalTile 3 String) : Fin 32 :=
  Fin.ofBits (fun i : Fin 5 =>
    decide (t (FamilySeed.direction (childSlot parent i)) =
      FamilySeed.bond (childSlot parent i).val))

/-- A tile has one source parent bond and only blank or correctly named
source child bonds on its other five faces. -/
private def NodeFaces (parent : Fin 6) (t : PhysicalTile 3 String) : Prop :=
  ∀ j : Fin 6,
    if j = parent then
      t (FamilySeed.direction j) = FamilySeed.bond (FamilySeed.oppositeCode parent.val)
    else
      t (FamilySeed.direction j) = none ∨
        t (FamilySeed.direction j) = FamilySeed.bond j.val

private theorem direction_surjective : Function.Surjective FamilySeed.direction := by
  rintro ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- Face conditions construct a source node with the decoded five-bit mask. -/
private theorem tile_direction (f : Fin 6 → GluePort String) (j : Fin 6) :
    FamilySeed.tile f (FamilySeed.direction j) = f j := by
  fin_cases j <;> simp [FamilySeed.tile, FamilySeed.direction,
    Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
    Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
    Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]

private theorem node_decode (parent : Fin 6) (t : PhysicalTile 3 String)
    (h : NodeFaces parent t) : FamilySeed.node parent (nodeMask parent t) = t := by
  funext d
  obtain ⟨j, rfl⟩ := direction_surjective d
  change FamilySeed.tile (fun side =>
    if side = parent then FamilySeed.bond (FamilySeed.oppositeCode parent.val)
    else if Nat.testBit (nodeMask parent t).val
      (if side.val < parent.val then side.val else side.val - 1)
    then FamilySeed.bond side.val else none) (FamilySeed.direction j) = _
  rw [tile_direction]
  by_cases hp : j = parent
  · subst j
    have hh : t (FamilySeed.direction parent) =
        FamilySeed.bond (FamilySeed.oppositeCode parent.val) := by
      simpa [NodeFaces] using h parent
    simpa using hh.symm
  · have hj : t (FamilySeed.direction j) = none ∨
        t (FamilySeed.direction j) = FamilySeed.bond j.val := by
      simpa [NodeFaces, hp] using h j
    let i := childIndex parent j hp
    have hslot : childSlot parent i = j := childSlot_index parent j hp
    have hidx : (if j.val < parent.val then j.val else j.val - 1) = i.val := by
      simp only [i, childIndex]
      by_cases hlt : j.val < parent.val <;> simp [hlt]
    rw [if_neg hp, hidx]
    have hbit : Nat.testBit (nodeMask parent t).val i.val =
        decide (t (FamilySeed.direction (childSlot parent i)) =
          FamilySeed.bond (childSlot parent i).val) := by
      simp [nodeMask, Fin.val_ofBits, Nat.testBit_ofBits_lt]
    rw [hbit, hslot]
    rcases hj with he | he
    · simp [he, FamilySeed.bond]
    · simp [he]

private theorem normalize_bond (k : Nat) :
    (FamilySeed.bond k).map FamilySeed.normalize = FamilySeed.bond k := by
  simp only [FamilySeed.bond, Option.map_some]
  unfold FamilySeed.directionName
  split <;> decide

/-- The source normalization leaves every decoded private node unchanged. -/
private theorem node_faces_normalized (parent : Fin 6) (t : PhysicalTile 3 String)
    (h : NodeFaces parent t) :
    Tile.ATAM.GlueLift.liftTile FamilySeed.normalize t = t := by
  funext d
  obtain ⟨j, rfl⟩ := direction_surjective d
  change (t (FamilySeed.direction j)).map FamilySeed.normalize =
    t (FamilySeed.direction j)
  by_cases hp : j = parent
  · have hj : t (FamilySeed.direction j) =
        FamilySeed.bond (FamilySeed.oppositeCode parent.val) := by
      simpa [NodeFaces, hp] using h j
    rw [hj]
    exact normalize_bond _
  · have hj : t (FamilySeed.direction j) = none ∨
        t (FamilySeed.direction j) = FamilySeed.bond j.val := by
      simpa [NodeFaces, hp] using h j
    rcases hj with hj | hj
    · rw [hj]
      rfl
    · rw [hj]
      exact normalize_bond _

/-- The decoded node is a source SEED stock member. -/
private theorem node_faces_mem (parent : Fin 6) (t : PhysicalTile 3 String)
    (h : NodeFaces parent t) :
    t ∈ FamilySeedV7g.seedFamily.stock := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union]
  apply Finset.mem_union_left
  rw [FamilySeed.seedFamily_eq]
  apply Family.mem_stock.mpr
  refine ⟨.inl (parent, nodeMask parent t), ?_⟩
  change Tile.ATAM.GlueLift.liftTile FamilySeed.normalize
    (FamilySeed.node parent (nodeMask parent t)) = t
  rw [node_decode parent t h, node_faces_normalized parent t h]

/-- A numeric key has at least one source-private SEED glue. -/
private def PrivateFace (t : SeedColumns.PTile) : Prop :=
  ∃ j : Fin 6, ∃ a : Fin 6, t (FamilySeed.direction j) = some a.val

private instance (t : SeedColumns.PTile) : Decidable (PrivateFace t) := by
  unfold PrivateFace
  infer_instance

private instance (parent : Fin 6) (t : PhysicalTile 3 String) :
    Decidable (NodeFaces parent t) := by
  unfold NodeFaces
  infer_instance

private theorem runtime_of_no_private (t : SeedColumns.PTile)
    (h : ¬PrivateFace t) : RuntimeOnly t := by
  intro d a ha
  obtain ⟨j, rfl⟩ := direction_surjective d
  by_contra hlt
  exact h ⟨j, ⟨a, Nat.lt_of_not_ge hlt⟩, ha⟩

private def moved (k : Fin 4) (t : SeedColumns.PTile) : PhysicalTile 3 String :=
  mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)

private def SameFaces (u v : PhysicalTile 3 String) : Prop :=
  ∀ j : Fin 6, u (FamilySeed.direction j) = v (FamilySeed.direction j)

private instance (u v : PhysicalTile 3 String) : Decidable (SameFaces u v) := by
  unfold SameFaces
  infer_instance

private theorem sameFaces_eq {u v : PhysicalTile 3 String}
    (h : SameFaces u v) : u = v := by
  funext d
  obtain ⟨j, rfl⟩ := direction_surjective d
  exact h j

private def PrivateShape (k : Fin 4) (e : SeedColumns.Entry) : Prop :=
  (∃ p : Fin 6, NodeFaces p (moved k e.tile)) ∨
    SameFaces (moved k e.tile) (FamilySeedV7g.tdnRoot 0) ∨
    SameFaces (moved k e.tile) (FamilySeedV7g.tdnRoot 1)

private instance (k : Fin 4) (e : SeedColumns.Entry) :
    Decidable (PrivateShape k e) := by
  unfold PrivateShape
  infer_instance

private theorem private_shapes_zero : ∀ b f l : Bool,
    ((MacroSeedR5Branch.branchTemplates b f l).filter
      (fun e => decide (PrivateFace e.tile))).Forall (PrivateShape 0) := by
  intro b f l
  cases b <;> cases f <;> cases l <;> decide +kernel

private theorem private_shapes_two : ∀ b f l : Bool,
    ((MacroSeedR5Branch.branchTemplates b f l).filter
      (fun e => decide (PrivateFace e.tile))).Forall (PrivateShape 2) := by
  intro b f l
  cases b <;> cases f <;> cases l <;> decide +kernel

/-- The source template entries with private faces decode as tree nodes, apart
from the two source TDN launch roots. This checks the eight committed source
templates through a structural face predicate, not against an inventory. -/
private theorem private_template_shapes :
    ∀ b f l : Bool, ∀ k : Fin 4, k = 0 ∨ k = 2 →
      (MacroSeedR5Branch.branchTemplates b f l).Forall (fun e =>
        PrivateFace e.tile →
          (∃ p : Fin 6, NodeFaces p (moved k e.tile)) ∨
          SameFaces (moved k e.tile) (FamilySeedV7g.tdnRoot 0) ∨
          SameFaces (moved k e.tile) (FamilySeedV7g.tdnRoot 1)) := by
  intro b f l k hk
  have hfiltered :
      ((MacroSeedR5Branch.branchTemplates b f l).filter
        (fun e => decide (PrivateFace e.tile))).Forall (PrivateShape k) := by
    rcases hk with rfl | rfl
    · exact private_shapes_zero b f l
    · exact private_shapes_two b f l
  apply List.forall_iff_forall_mem.mpr
  intro e he hp
  exact (List.forall_iff_forall_mem.mp hfiltered) e
    (List.mem_filter.mpr ⟨he, by simpa using hp⟩)

private theorem tdn_root_mem (i : Fin 2) :
    FamilySeedV7g.tdnRoot i ∈ FamilySeedV7g.seedFamily.stock := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union]
  apply Finset.mem_union_right
  rw [FamilySeedV7g.tdnRoots, Family.stock_ofList]
  fin_cases i <;> simp

/-- Every branch-template key with a private SEED face is supplied by the
source SEED family on either active frame. -/
theorem private_branch_classified (k : Fin 4) (hk : k = 0 ∨ k = 2)
    (t : SeedColumns.PTile)
    (ht : t ∈ SeedColumns.tileSet MacroSeedR5Branch.branchTemplates)
    (hp : ¬RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  have hprivate : PrivateFace t := by
    by_contra hnone
    exact hp (runtime_of_no_private t hnone)
  unfold SeedColumns.tileSet at ht
  rw [List.mem_toFinset] at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  rcases v with ⟨b, f, l⟩
  have hs := (List.forall_iff_forall_mem.mp (private_template_shapes b f l k hk))
    e he hprivate
  rcases hs with ⟨p, hfaces⟩ | hroot0 | hroot1
  · exact node_faces_mem p _ hfaces
  · change moved k e.tile ∈ FamilySeedV7g.seedFamily.stock
    rw [sameFaces_eq hroot0]
    exact tdn_root_mem 0
  · change moved k e.tile ∈ FamilySeedV7g.seedFamily.stock
    rw [sameFaces_eq hroot1]
    exact tdn_root_mem 1

/-! Odd private keys use the same source node predicate and the two newly
installed mixed roots. These bounded template face checks do not enumerate
installed stock; membership follows from explicit SEED constructors below. -/

private def OddPrivateShape (k : Fin 4) (e : SeedColumns.Entry) : Prop :=
  (∃ p : Fin 6, NodeFaces p (moved k e.tile)) ∨
    SameFaces (moved k e.tile) (FamilySeedV7g.oddRoot 0) ∨
    SameFaces (moved k e.tile) (FamilySeedV7g.oddRoot 1)

private instance (k : Fin 4) (e : SeedColumns.Entry) :
    Decidable (OddPrivateShape k e) := by
  unfold OddPrivateShape
  infer_instance

private theorem private_shapes_one : ∀ b f l : Bool,
    ((MacroSeedR5Branch.branchTemplates b f l).filter
      (fun e => decide (PrivateFace e.tile))).Forall (OddPrivateShape 1) := by
  intro b f l
  cases b <;> cases f <;> cases l <;> decide +kernel

private theorem private_shapes_three : ∀ b f l : Bool,
    ((MacroSeedR5Branch.branchTemplates b f l).filter
      (fun e => decide (PrivateFace e.tile))).Forall (OddPrivateShape 3) := by
  intro b f l
  cases b <;> cases f <;> cases l <;> decide +kernel

private theorem odd_root_mem (i : Fin 2) :
    FamilySeedV7g.oddRoot i ∈ FamilySeedV7g.seedFamily.stock := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union]
  apply Finset.mem_union_right
  rw [FamilySeedV7g.tdnRoots, Family.stock_ofList]
  fin_cases i <;> simp

/-- Every private branch key in an odd frame is a source SEED node or one
of the two mixed odd roots. The finite certificate checks source face roles;
the final inclusion uses their exact SEED constructor indices. -/
theorem private_branch_classified_odd (k : Fin 4) (hk : k = 1 ∨ k = 3)
    (t : SeedColumns.PTile)
    (ht : t ∈ SeedColumns.tileSet MacroSeedR5Branch.branchTemplates)
    (hp : ¬RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  have hprivate : PrivateFace t := by
    by_contra hnone
    exact hp (runtime_of_no_private t hnone)
  unfold SeedColumns.tileSet at ht
  rw [List.mem_toFinset] at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  rcases v with ⟨b, f, l⟩
  have hfiltered :
      ((MacroSeedR5Branch.branchTemplates b f l).filter
        (fun e => decide (PrivateFace e.tile))).Forall (OddPrivateShape k) := by
    rcases hk with rfl | rfl
    · exact private_shapes_one b f l
    · exact private_shapes_three b f l
  have hs := (List.forall_iff_forall_mem.mp hfiltered) e
    (List.mem_filter.mpr ⟨he, by simpa using hprivate⟩)
  rcases hs with ⟨p, hfaces⟩ | hroot1 | hroot3
  · exact node_faces_mem p _ hfaces
  · change moved k e.tile ∈ FamilySeedV7g.seedFamily.stock
    rw [sameFaces_eq hroot1]
    exact odd_root_mem 0
  · change moved k e.tile ∈ FamilySeedV7g.seedFamily.stock
    rw [sameFaces_eq hroot3]
    exact odd_root_mem 1

/-- Source node/root classification for private branch keys on every side. -/
theorem private_branch_classified_all (k : Fin 4) (t : SeedColumns.PTile)
    (ht : t ∈ SeedColumns.tileSet MacroSeedR5Branch.branchTemplates)
    (hp : ¬RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  fin_cases k
  · exact private_branch_classified 0 (Or.inl rfl) t ht hp
  · exact private_branch_classified_odd 1 (Or.inl rfl) t ht hp
  · exact private_branch_classified 2 (Or.inr rfl) t ht hp
  · exact private_branch_classified_odd 3 (Or.inr rfl) t ht hp

/-! ## Positioned source TDN.12 station, guide, and fork -/

private abbrev PRow := (Int × Int × Int) × (Fin 6 → Option String)

private def faceRow (t : PhysicalTile 3 String) : Fin 6 → Option String :=
  fun j => t (FamilySeed.direction j)

private def atRow (q : Position 3) (t : PhysicalTile 3 String) : PRow :=
  ((q 0, q 1, q 2 + 7), faceRow t)

private def stationBaseRows (b : Bool) : List PRow :=
  (TdnStructuralStation.outerBaseMoves ⟨11, by decide⟩ false b).map
    (fun m => atRow m.1 m.2)

private def stationNorthBridgeRows (b : Bool) : List PRow :=
  let j : TdnStructuralCore.Pass := ⟨11, by decide⟩
  let p : TdnStructuralCore.Parity := false
  (List.finRange 7).map fun k : Fin 7 =>
    (((TdmStructuralNorth.storeX p), 13, 9 - (k.val : Int)),
      faceRow (TdnStructuralStation.bridgeTile j p b .north k))

private def stationReturnBridgeRows (b : Bool) : List PRow :=
  let j : TdnStructuralCore.Pass := ⟨11, by decide⟩
  let p : TdnStructuralCore.Parity := false
  (List.finRange 7).map fun k : Fin 7 =>
    (((TdnStructuralStation.returnX p), 12, 3 + (k.val : Int)),
      faceRow (TdnStructuralStation.bridgeTile j p b .returning k))

private def stationBridgeRows (b : Bool) : List PRow :=
  stationNorthBridgeRows b ++ stationReturnBridgeRows b

private def stationShearedRows (b : Bool) : List PRow :=
  let j : TdnStructuralCore.Pass := ⟨11, by decide⟩
  let p : TdnStructuralCore.Parity := false
  (TdnStructuralStation.outerBaseMoves j p b).flatMap fun m =>
    (if m.1 = TdnStructuralStation.outerShift (TdnStructuralStation.northAfter p) then
      stationNorthBridgeRows b
    else if m.1 = TdnStructuralStation.outerShift (TdnStructuralStation.returnAfter p) then
      stationReturnBridgeRows b
    else []) ++ [atRow m.1 m.2]

private def guideRows : List PRow :=
  ((List.finRange 63).map fun i : Fin 63 =>
    let q := FanStructuralGuide.thisPoint i
    ((q.1, q.2.1, q.2.2 + 7),
      faceRow (Tile.ATAM.GlueLift.liftTile
        (TdnStructuralGuideFork.guideRelabel (⟨11, by decide⟩, false))
        (TdmStructuralGuideFamily.baseTile i))))

private def forkRows : List PRow :=
  [((31, 1, 7), faceRow
    (TdnStructuralGuideFork.forkTile ⟨11, by decide⟩ false))]

private def classASourceRows (b : Bool) : List PRow :=
  stationShearedRows b ++ guideRows ++ forkRows

private def classASource (b : Bool) : Finset PRow :=
  (classASourceRows b).toFinset

private def classAGeneratedRows (b f l : Bool) : List PRow :=
  ((MacroSeedR5Branch.branchTemplates b f l).filter (fun e =>
    !e.route && !(decide (PrivateFace e.tile)))).map (fun e =>
      ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)))

private def classAGenerated (b f l : Bool) : Finset PRow :=
  (classAGeneratedRows b f l).toFinset

/-- The runtime class-A entries of each committed branch template are exactly
the positioned source TDN.12 station, guide, and fork rows. -/
private theorem classA_base_false :
    classAGeneratedRows false false false = classASourceRows false := by
  decide +kernel

private theorem classA_base_true :
    classAGeneratedRows true false false = classASourceRows true := by
  decide +kernel

private theorem classA_flags_false : ∀ f l : Bool,
    classAGeneratedRows false f l = classAGeneratedRows false false false := by
  intro f l
  cases f <;> cases l <;> decide +kernel

private theorem classA_flags_true : ∀ f l : Bool,
    classAGeneratedRows true f l = classAGeneratedRows true false false := by
  intro f l
  cases f <;> cases l <;> decide +kernel

private theorem classA_source_eq_generated :
    ∀ b f l : Bool, classAGenerated b f l = classASource b := by
  intro b f l
  change (classAGeneratedRows b f l).toFinset = (classASourceRows b).toFinset
  cases b
  · rw [classA_flags_false f l, classA_base_false]
  · rw [classA_flags_true f l, classA_base_true]

private theorem station_base_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationBaseRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hpass : (11 : TdnStructuralCore.Pass) = ⟨11, by decide⟩ := by decide
  refine ⟨.station b ⟨i, ?_⟩, ?_⟩
  · simpa only [stationCount, hpass] using hi
  · simp only [sourceTile, hpass]
    rfl

private theorem station_bridge_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationBridgeRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  simp only [stationBridgeRows, List.mem_append] at hr
  rcases hr with hn | hr
  · unfold stationNorthBridgeRows at hn
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hn
    exact ⟨.stationBridge b .north k, rfl⟩
  · unfold stationReturnBridgeRows at hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨.stationBridge b .returning k, rfl⟩

private theorem station_sheared_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationShearedRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  unfold stationShearedRows at hr
  obtain ⟨m, hm, hrow⟩ := List.mem_flatMap.mp hr
  have hbase : atRow m.1 m.2 ∈ stationBaseRows b :=
    List.mem_map.mpr ⟨m, hm, rfl⟩
  let p : TdnStructuralCore.Parity := false
  by_cases hn : m.1 = TdnStructuralStation.outerShift (TdnStructuralStation.northAfter p)
  · have hn' : m.1 =
        TdnStructuralStation.outerShift (TdnStructuralStation.northAfter false) := hn
    simp only [if_pos hn', List.mem_append] at hrow
    rcases hrow with hb | hs
    · apply station_bridge_row_mem b r
      change r ∈ stationNorthBridgeRows b ++ stationReturnBridgeRows b
      exact List.mem_append.mpr (Or.inl hb)
    · simp only [List.mem_singleton] at hs
      subst r
      exact station_base_row_mem b _ hbase
  · by_cases hret : m.1 =
        TdnStructuralStation.outerShift (TdnStructuralStation.returnAfter p)
    · have hn' : m.1 ≠
          TdnStructuralStation.outerShift (TdnStructuralStation.northAfter false) := hn
      have hret' : m.1 =
          TdnStructuralStation.outerShift (TdnStructuralStation.returnAfter false) := hret
      simp only [if_neg hn', if_pos hret', List.mem_append] at hrow
      rcases hrow with hb | hs
      · apply station_bridge_row_mem b r
        change r ∈ stationNorthBridgeRows b ++ stationReturnBridgeRows b
        exact List.mem_append.mpr (Or.inr hb)
      · simp only [List.mem_singleton] at hs
        subst r
        exact station_base_row_mem b _ hbase
    · have hn' : m.1 ≠
          TdnStructuralStation.outerShift (TdnStructuralStation.northAfter false) := hn
      have hret' : m.1 ≠
          TdnStructuralStation.outerShift (TdnStructuralStation.returnAfter false) := hret
      simp only [if_neg hn', if_neg hret', List.nil_append,
        List.mem_singleton] at hrow
      subst r
      exact station_base_row_mem b _ hbase

private theorem guide_row_mem (r : PRow) (hr : r ∈ guideRows) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨.guide i, rfl⟩

private theorem fork_row_mem (r : PRow) (hr : r ∈ forkRows) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  simp only [forkRows, List.mem_singleton] at hr
  subst r
  exact ⟨.fork, rfl⟩

private theorem classA_source_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ classASource b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  change r ∈ (stationShearedRows b ++ guideRows ++ forkRows).toFinset at hr
  rw [List.mem_toFinset] at hr
  simp only [List.mem_append] at hr
  rcases hr with ((hstation | hguide) | hfork)
  · exact station_sheared_row_mem b r hstation
  · exact guide_row_mem r hguide
  · exact fork_row_mem r hfork

private theorem faceRow_injective {u v : PhysicalTile 3 String}
    (h : faceRow u = faceRow v) : u = v := by
  apply sameFaces_eq
  intro j
  exact congrFun h j

/-- Retain the exact TDN.12/e constructor of every runtime class-A entry.
This importer explicitly depends on the existing generated-row certificate
`classA_source_eq_generated`; it is not a new source-only reconstruction. -/
theorem classA_sourceRole (b f l : Bool) (e : SeedColumns.Entry)
    (he : e ∈ MacroSeedR5Branch.branchTemplates b f l)
    (hroute : e.route = false) (hr : RuntimeOnly e.tile) :
    ∃ role : SourceRole, mapTile labelName e.tile = sourceTile role := by
  have hp : ¬PrivateFace e.tile := by
    rintro ⟨j, a, ha⟩
    have hbound := hr (FamilySeed.direction j) a.val ha
    exact (Nat.not_lt.mpr hbound) a.isLt
  have hfilter : e ∈ (MacroSeedR5Branch.branchTemplates b f l).filter
      (fun x => !x.route && !(decide (PrivateFace x.tile))) := by
    simpa [hroute, hp] using he
  have hrow : ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)) ∈
      classAGenerated b f l := by
    unfold classAGenerated
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨e, hfilter, rfl⟩
  rw [classA_source_eq_generated] at hrow
  obtain ⟨role, hfaces⟩ := classA_source_row_mem b _ hrow
  exact ⟨role, faceRow_injective hfaces.symm⟩

/-- Preserve the broad component API through the precise source witness. -/
theorem classA_classified (b f l : Bool) (e : SeedColumns.Entry)
    (he : e ∈ MacroSeedR5Branch.branchTemplates b f l)
    (hroute : e.route = false) (hr : RuntimeOnly e.tile) :
    mapTile labelName e.tile ∈ FamilyF0TdnStructural.componentFamily.stock := by
  obtain ⟨role, hrole⟩ := classA_sourceRole b f l e he hroute hr
  rw [hrole]
  exact FamilySeedTdn12Runtime.sourceTile_mem_component role

/-! ## Positioned source TDN.12 keyed return route -/

private abbrev RoutePt := Tile.Section4.U4.DelayStructuralRouteGeometry.Pt
private abbrev RouteRole := TdnStructuralRoute.ShearedRole

private def routeRow (q : RoutePt) (r : RouteRole) : PRow :=
  let z := if 13 ≤ q.2.1 then q.2.2 else q.2.2 + 7
  ((q.1, q.2.1, z),
    faceRow (TdnStructuralRoute.shearedRoleTile ⟨11, by decide⟩ false r))

private def routePathRows (pts : List RoutePt)
    (mk : Fin pts.length → RouteRole) : List PRow :=
  (List.finRange pts.length).map fun i => routeRow pts[i] (mk i)

private def routeBridgeRows (c : TdnStructuralRoute.Crossing)
    (before after : RoutePt) : List PRow :=
  let z0 := if 13 ≤ before.2.1 then before.2.2 else before.2.2 + 7
  let z1 := if 13 ≤ after.2.1 then after.2.2 else after.2.2 + 7
  (List.finRange 7).map fun k : Fin 7 =>
    ((after.1, after.2.1,
      z0 + (if z0 < z1 then (k.val : Int) else -(k.val : Int))),
      faceRow (TdnStructuralRoute.shearedRoleTile ⟨11, by decide⟩ false
        (.bridge c k)))

private def routeHeadBridgeRows : List PRow :=
  let pts := Tile.Section4.U4.DelayStructuralRouteGeometry.headPoints (-1) 0
  routeBridgeRows .headUp (pts.get ⟨11, by decide⟩) (pts.get ⟨12, by decide⟩)

private def routeLowerShearedRows : Bool → List PRow
  | true =>
      let pts := Tile.Section4.U4.DelayStructuralRouteGeometry.lowerPoints 31 0 true
      (List.finRange pts.length).flatMap fun i =>
        (if i.val = 11 then
            routeBridgeRows .lowerFirstUp (pts.get ⟨10, by decide⟩) (pts.get ⟨11, by decide⟩)
          else if i.val = 36 then
            routeBridgeRows .lowerFirstDown (pts.get ⟨35, by decide⟩) (pts.get ⟨36, by decide⟩)
          else []) ++ [routeRow (pts.get i) (.base (.lowerFirst i))]
  | false =>
      let pts := Tile.Section4.U4.DelayStructuralRouteGeometry.lowerPoints 31 0 false
      (List.finRange pts.length).flatMap fun i =>
        (if i.val = 11 then
            routeBridgeRows .lowerMiddleUp (pts.get ⟨10, by decide⟩) (pts.get ⟨11, by decide⟩)
          else if i.val = 36 then
            routeBridgeRows .lowerMiddleDown (pts.get ⟨35, by decide⟩) (pts.get ⟨36, by decide⟩)
          else []) ++ [routeRow (pts.get i) (.base (.lowerMiddle i))]

private def routeHeadShearedRows : List PRow :=
  let pts := Tile.Section4.U4.DelayStructuralRouteGeometry.headPoints (-1) 0
  (List.finRange pts.length).flatMap fun i =>
    (if i.val = 12 then routeHeadBridgeRows else []) ++
      [routeRow (pts.get i) (.base (.head i))]

/-- Formulaic positioned route rows from the source tail, lower reset, west
chain, middle fork, head, and the three applicable shear crossings. -/
private def classBSourceRows (first last : Bool) : List PRow :=
  let tail : List PRow :=
    if last then
      routePathRows
        (Tile.Section4.U4.DelayStructuralRouteGeometry.tailPoints 31 0 false)
        (fun i => .base (.tail i)) ++
      [routeRow (31, 8, 5) (.base .tailFork)]
    else []
  let west : List PRow :=
    (List.finRange 30).map fun i : Fin 30 =>
      routeRow (29 - (i.val : Int), 8, 5) (.base (.west i))
  let head : List PRow := if first then routeHeadShearedRows else []
  (tail ++ routeLowerShearedRows last ++ west ++
    [routeRow (-1, 8, 5) (.base .middleFork)] ++ head).reverse

private def classBSource (first last : Bool) : Finset PRow :=
  (classBSourceRows first last).toFinset

private def classBGeneratedRows (b first last : Bool) : List PRow :=
  ((MacroSeedR5Branch.branchTemplates b first last).filter (fun e => e.route)).map
    (fun e => ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)))

private def classBGenerated (b first last : Bool) : Finset PRow :=
  (classBGeneratedRows b first last).toFinset

/-- The source copy bit changes station tiles but leaves keyed route entries
identical, including their generated order and parent certificates. -/
private theorem classB_route_entries_bit_independent :
    ∀ first last : Bool,
      (MacroSeedR5Branch.branchTemplates true first last).filter
          (fun e => e.route) =
        (MacroSeedR5Branch.branchTemplates false first last).filter
          (fun e => e.route) := by
  intro first last
  cases first <;> cases last <;> decide +kernel

/-- The class-B entries in the eight committed templates are exactly the
positioned keyed return-route roles emitted by the source path and shear. -/
private theorem classB_source_eq_generated :
    ∀ b first last : Bool,
      classBGenerated b first last = classBSource first last := by
  have hfalse : ∀ first last : Bool,
      classBGeneratedRows false first last = classBSourceRows first last := by
    intro first last
    cases first <;> cases last <;> decide +kernel
  intro b first last
  cases b
  · exact congrArg List.toFinset (hfalse first last)
  · have hbit : classBGenerated true first last =
        classBGenerated false first last := by
      unfold classBGenerated classBGeneratedRows
      rw [classB_route_entries_bit_independent first last]
    rw [hbit]
    exact congrArg List.toFinset (hfalse first last)

private def RouteWitness (r : PRow) : Prop :=
  ∃ role : RouteRole,
    faceRow (TdnStructuralRoute.shearedRoleTile ⟨11, by decide⟩ false role) = r.2

private theorem routeRow_witness (q : RoutePt) (role : RouteRole) :
    RouteWitness (routeRow q role) := by
  exact ⟨role, rfl⟩

private theorem routePathRows_witness (pts : List RoutePt)
    (mk : Fin pts.length → RouteRole) (r : PRow)
    (hr : r ∈ routePathRows pts mk) : RouteWitness r := by
  unfold routePathRows at hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact routeRow_witness pts[i] (mk i)

private theorem routeBridgeRows_witness (c : TdnStructuralRoute.Crossing)
    (before after : RoutePt) (r : PRow)
    (hr : r ∈ routeBridgeRows c before after) : RouteWitness r := by
  unfold routeBridgeRows at hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨.bridge c k, rfl⟩

private theorem routeHeadBridgeRows_witness (r : PRow)
    (hr : r ∈ routeHeadBridgeRows) : RouteWitness r := by
  let pts := Tile.Section4.U4.DelayStructuralRouteGeometry.headPoints (-1) 0
  have h : r ∈ routeBridgeRows .headUp (pts.get ⟨11, by decide⟩)
      (pts.get ⟨12, by decide⟩) := hr
  exact routeBridgeRows_witness .headUp _ _ r h

private theorem routeLowerShearedRows_witness (last : Bool) (r : PRow)
    (hr : r ∈ routeLowerShearedRows last) : RouteWitness r := by
  cases last
  · unfold routeLowerShearedRows at hr
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
    rcases List.mem_append.mp hi with hb | hbase
    · by_cases h11 : i.val = 11
      · simp only [if_pos h11] at hb
        exact routeBridgeRows_witness _ _ _ r hb
      · by_cases h36 : i.val = 36
        · simp only [if_neg h11, if_pos h36] at hb
          exact routeBridgeRows_witness _ _ _ r hb
        · simp only [if_neg h11, if_neg h36, List.not_mem_nil] at hb
    · simp only [List.mem_singleton] at hbase
      subst r
      exact routeRow_witness _ _
  · unfold routeLowerShearedRows at hr
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
    rcases List.mem_append.mp hi with hb | hbase
    · by_cases h11 : i.val = 11
      · simp only [if_pos h11] at hb
        exact routeBridgeRows_witness _ _ _ r hb
      · by_cases h36 : i.val = 36
        · simp only [if_neg h11, if_pos h36] at hb
          exact routeBridgeRows_witness _ _ _ r hb
        · simp only [if_neg h11, if_neg h36, List.not_mem_nil] at hb
    · simp only [List.mem_singleton] at hbase
      subst r
      exact routeRow_witness _ _

private theorem routeHeadShearedRows_witness (r : PRow)
    (hr : r ∈ routeHeadShearedRows) : RouteWitness r := by
  unfold routeHeadShearedRows at hr
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp hi with hb | hbase
  · by_cases h12 : i.val = 12
    · simp only [if_pos h12] at hb
      exact routeHeadBridgeRows_witness r hb
    · simp only [if_neg h12, List.not_mem_nil] at hb
  · simp only [List.mem_singleton] at hbase
    subst r
    exact routeRow_witness _ _

private theorem classB_source_row_witness (first last : Bool) (r : PRow)
    (hr : r ∈ classBSource first last) : RouteWitness r := by
  simp only [classBSource, List.mem_toFinset, classBSourceRows,
    List.mem_reverse, List.mem_append] at hr
  rcases hr with ((((ht | hl) | hw) | hm) | hh)
  · cases last
    · simp at ht
    · simp only [if_true, List.mem_append] at ht
      rcases ht with ht | hf
      · exact routePathRows_witness _ _ r ht
      · simp only [List.mem_singleton] at hf
        subst r
        exact routeRow_witness _ _
  · exact routeLowerShearedRows_witness last r hl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact routeRow_witness _ _
  · simp only [List.mem_singleton] at hm
    subst r
    exact routeRow_witness _ _
  · cases first
    · simp at hh
    · simp only [if_true] at hh
      exact routeHeadShearedRows_witness r hh

/-- Retain the exact keyed-route source role. This importer explicitly uses
the existing `classB_source_eq_generated` certificate, followed by the
constructor-level `classB_source_row_witness`; no new census is introduced. -/
theorem classB_sourceRole (b first last : Bool) (e : SeedColumns.Entry)
    (he : e ∈ MacroSeedR5Branch.branchTemplates b first last)
    (hroute : e.route = true) :
    ∃ role : SourceRole, mapTile labelName e.tile = sourceTile role := by
  have hfilter : e ∈ (MacroSeedR5Branch.branchTemplates b first last).filter
      (fun x => x.route) := by
    simpa [hroute] using he
  have hrow : ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)) ∈
      classBGenerated b first last := by
    unfold classBGenerated
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨e, hfilter, rfl⟩
  rw [classB_source_eq_generated] at hrow
  obtain ⟨role, hfaces⟩ := classB_source_row_witness first last _ hrow
  have heq : mapTile labelName e.tile =
      TdnStructuralRoute.shearedRoleTile ⟨11, by decide⟩ false role :=
    faceRow_injective hfaces.symm
  exact ⟨.route role, heq⟩

/-- Preserve the broad route component API through its precise source role. -/
theorem classB_classified (b first last : Bool) (e : SeedColumns.Entry)
    (he : e ∈ MacroSeedR5Branch.branchTemplates b first last)
    (hroute : e.route = true) :
    mapTile labelName e.tile ∈ FamilyF0TdnStructural.componentFamily.stock := by
  obtain ⟨role, hrole⟩ := classB_sourceRole b first last e he hroute
  rw [hrole]
  exact FamilySeedTdn12Runtime.sourceTile_mem_component role

/-- A source SEED index witnesses membership without enumerating its stock. -/
private theorem seed_index_mem
    (i : FamilySeed.rawFamily.Index) (k : Fin 4) (t : SeedColumns.PTile)
    (h : ((FamilySeed.rawFamily.map
      (Tile.ATAM.GlueLift.liftTile FamilySeed.normalize)).gen i) =
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union]
  apply Finset.mem_union_left
  rw [FamilySeed.seedFamily_eq]
  exact Family.mem_stock.mpr ⟨i, h⟩

/-- The central SEEDC is the source centre with only its downward child. -/
private theorem seedc_mem :
    mapTile (runtimeLabel ∘ sideLabel 0) seedcE.tile ∈
      FamilySeedV7g.seedFamily.stock := by
  simpa [qt, rotateTile] using
    (seed_index_mem (.inr (.inr ⟨15, by decide⟩)) 0 seedcE.tile (by decide))

/-- The trunk has an upward parent and a downward child with the same bond. -/
private theorem trunk_mem :
    mapTile (runtimeLabel ∘ sideLabel 0) trunkE.tile ∈
      FamilySeedV7g.seedFamily.stock := by
  simpa [qt, rotateTile] using
    (seed_index_mem (.inl (⟨5, by decide⟩, ⟨16, by decide⟩)) 0 trunkE.tile (by decide))

/-- Each of the five lane keys has an explicit SEED node index on frame zero.
The indices record parent face and optional child-face mask. -/
private theorem lane_zero (t : SeedColumns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 0) (rotateTile (qt 0) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨4, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨1, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨1, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨16, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 0
    decide

/-- The same five lane keys after the source's half turn and private-label
rotation. -/
private theorem lane_two (t : SeedColumns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 2) (rotateTile (qt 2) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨4, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨2, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨1, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨16, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 2
    decide

/-- The five odd-frame lane keys are explicit normalized source nodes. -/
private theorem lane_one (t : SeedColumns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 1) (rotateTile (qt 1) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨1, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨2, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨4, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨16, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 1
    decide +kernel

/-- The five odd-frame lane keys are explicit normalized source nodes. -/
private theorem lane_three (t : SeedColumns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 3) (rotateTile (qt 3) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨1, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨4, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨4, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨16, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 3
    decide +kernel

/-- Every lane key is a source SEED node in every frame, with explicit
parent/child-mask witnesses for the five geometric source roles. -/
theorem lane_all_sides (k : Fin 4) (t : SeedColumns.PTile)
    (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      FamilySeedV7g.seedFamily.stock := by
  fin_cases k
  · exact lane_zero t ht
  · exact lane_one t ht
  · exact lane_two t ht
  · exact lane_three t ht

#print axioms lane_all_sides

/-- The only remaining bridge after source-private template classification is
membership of runtime-only keys in the structural TDN component. -/
def RuntimeTemplateClassification : Prop :=
  ∀ t ∈ SeedColumns.tileSet MacroSeedR5Branch.branchTemplates,
    RuntimeOnly t → mapTile labelName t ∈ FamilyF0TdnStructural.componentFamily.stock

/-- The remaining runtime source bridge concerns precisely the keyed
return-route entries of the TDN.12 branch templates. -/
def RuntimeClassBClassification : Prop :=
  ∀ b f l : Bool, ∀ e ∈ MacroSeedR5Branch.branchTemplates b f l,
    e.route = true → RuntimeOnly e.tile →
      mapTile labelName e.tile ∈ FamilyF0TdnStructural.componentFamily.stock

/-- Every runtime template tile has an exact TDN.12/e source-role witness.
The two entry branches retain the existing class-A/class-B generated-row
equality dependencies; no installed stock membership is assumed. -/
theorem runtime_template_sourceRole (t : SeedColumns.PTile)
    (ht : t ∈ SeedColumns.tileSet MacroSeedR5Branch.branchTemplates)
    (hr : RuntimeOnly t) :
    ∃ role : SourceRole, mapTile labelName t = sourceTile role := by
  unfold SeedColumns.tileSet at ht
  rw [List.mem_toFinset] at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  rcases v with ⟨b, f, l⟩
  cases hroute : e.route with
  | false => exact classA_sourceRole b f l e he hroute hr
  | true => exact classB_sourceRole b f l e he hroute

/-- The numeric importer lands in the fixed source family, rather than losing
its pass/parity restrictions in the all-pass component family. -/
theorem runtime_template_nativeFamily (t : SeedColumns.PTile)
    (ht : t ∈ SeedColumns.tileSet MacroSeedR5Branch.branchTemplates)
    (hr : RuntimeOnly t) :
    mapTile labelName t ∈ FamilySeedTdn12Runtime.nativeFamily.stock := by
  obtain ⟨role, hrole⟩ := runtime_template_sourceRole t ht hr
  exact Family.mem_stock.mpr ⟨role, hrole.symm⟩

/-- Every side key has either its all-frame SEED constructor or its exact
native TDN.12/e runtime role. This is independent of any mask or target code;
installed odd runtime stock inclusion is a separate catalog obligation. -/
theorem side_source_roles_all (k : Fin 4) (t : SeedColumns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        FamilySeedV7g.seedFamily.stock ∨
      (RuntimeOnly t ∧ ∃ role : SourceRole, mapTile labelName t = sourceTile role) := by
  rcases ht with hlane | hbranch
  · exact Or.inl (lane_all_sides k t hlane)
  · by_cases hr : RuntimeOnly t
    · exact Or.inr ⟨hr, runtime_template_sourceRole t hbranch hr⟩
    · exact Or.inl (private_branch_classified_all k t hbranch hr)

theorem runtime_of_classB (h : RuntimeClassBClassification) :
    RuntimeTemplateClassification := by
  intro t ht hr
  unfold SeedColumns.tileSet at ht
  rw [List.mem_toFinset] at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  rcases v with ⟨b, f, l⟩
  cases hroute : e.route with
  | false => exact classA_classified b f l e he hroute hr
  | true => exact h b f l e he hroute hr

/-- Constructor-level route classification, with no generated witness table. -/
theorem runtime_classB : RuntimeClassBClassification := by
  intro b first last e he hroute _hr
  exact classB_classified b first last e he hroute

#print axioms private_branch_classified_odd
#print axioms private_branch_classified_all
#print axioms side_source_roles_all
#print axioms classA_sourceRole
#print axioms classB_sourceRole
#print axioms runtime_template_sourceRole
#print axioms runtime_template_nativeFamily
#print axioms classA_classified
#print axioms private_branch_classified
#print axioms node_decode
#print axioms node_faces_normalized
#print axioms node_faces_mem

end Tile.Section4.U4.R5SeedKeyClassification
