/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedInputsNative
public import Tile.Section4.U4.R5SeedInventory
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
import all Init.Data.List.Basic
import all Init.Data.Option.Basic
import all Init.Data.Repr
import all Init.Prelude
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
import all Mathlib.Data.Fintype.Pi
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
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
import all Init.Omega.IntList
import all Init.Data.Bool
import all Mathlib.Data.Nat.BinaryRec
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Tactics
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Data.Finset.Sort
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Ord.String
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Finset.Pi
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Data.Fintype.Inv
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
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
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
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
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Order.RelClasses
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Star.Basic
import all Mathlib.Data.String.Basic
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Order.Notation
import all Mathlib.Data.Multiset.Pi
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Order.Lex
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Order.PiLex
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedReceiptNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed
open Tile.ATAM.R5Service (Macro Side Edge Tile3)
open Tile.Section4.Round3.MacroSeedR5Glue
  (mapTile move moveCell movedM move_injective raw_eq_some_mem)
open Tile.Section4.Round3.MacroSeedR5Valid
open Tile.Section4.Round3.MacroSeedR5Branch (branchTemplates)
open Tile.Section4.Round3.MacroSeedR5Lane (resOrigin sideIdx)
open Tile.Section4.Round3.SeedColumns (Entry cellPos colCell colTemplate)
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload gateCell slice Port)
open Tile.Section4.Round3.R5ServiceModel
  (WordKeys wordReceipt markedWord pubReceipt bit)
open Tile.Section4.Round3.R5ServiceGate (Receipt)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5NativeKeyData (tdnGate nativeKeyData)
open Tile.Section4.Round3.R5NativeKeyParams (nativeKP)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)
open Tile.Section4.U4.R5SeedInventory (runtimeLabel)

/-! Fixed source data. No size parameter occurs in these checks. -/

def up : Direction 3 := ⟨2, .positive⟩

def framedEntry (k : Fin 4) (a : Entry) : Tile3 String :=
  mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) a.tile)

def zFace (k : Fin 4) (c : ℕ) : Option String :=
  (SeedColumns.decodePort c).map (runtimeLabel ∘ sideLabel k)

theorem framedEntry_up (k : Fin 4) (a : Entry) :
    framedEntry k a up = zFace k a.c5 := by
  fin_cases k <;> rfl

def gateE : Entry :=
  ⟨-1, 18, 0, 0, 0, 0, 0, 111, 269, true, 6, false⟩

def markerE : Entry :=
  ⟨-1, 25, 4, 93, 94, 0, 0, 0, 0, true, 1, false⟩

def keyE (b : Bool) : Entry :=
  ⟨2, if b then 17 else 19, 0, 0, if b then 323 else 300,
    0, 0, 0, if b then 258 else 256, false, 5, false⟩

theorem gateE_mem (b l : Bool) : gateE ∈ branchTemplates b true l := by
  cases b <;> cases l <;> decide +kernel

theorem markerE_mem (b l : Bool) : markerE ∈ branchTemplates b true l := by
  cases b <;> cases l <;> decide +kernel

theorem keyE_mem (b f l : Bool) : keyE b ∈ branchTemplates b f l := by
  cases b <;> cases f <;> cases l <;> decide +kernel

theorem framed_gate (k : Fin 4) :
    framedEntry k gateE = tdnGate (sideIdx k) false := by
  funext d
  rcases d with ⟨a, sg⟩
  fin_cases k <;> fin_cases a <;> cases sg <;> decide +kernel

theorem framed_marker (k : Fin 4) :
    framedEntry k markerE =
      R5NativeKeyParams.markerTile (sideIdx k) false := by
  funext d
  rcases d with ⟨a, sg⟩
  fin_cases k <;> fin_cases a <;> cases sg <;> decide +kernel

theorem framed_key (k : Fin 4) (b : Bool) :
    framedEntry k (keyE b) =
      R5NativeKeyParams.keyTile (sideIdx k) false 0 b := by
  funext d
  rcases d with ⟨a, sg⟩
  fin_cases k <;> cases b <;> fin_cases a <;> cases sg <;> decide +kernel

private theorem column_check (b f l : Bool) :
    (branchTemplates b f l).all (fun a => decide
      (a.c5 ≤ 440 ∧
        (a.c5 = 269 → f = true ∧ a.x = -1 ∧ a.y = 18 ∧ a.z = 0) ∧
        (a.c5 = 256 → b = false ∧ a.x = 2) ∧
        (a.c5 = 258 → b = true ∧ a.x = 2))) = true := by
  cases b <;> cases f <;> cases l <;> decide +kernel

theorem column_spec (b f l : Bool) (a : Entry)
    (ha : a ∈ branchTemplates b f l) :
    a.c5 ≤ 440 ∧
      (a.c5 = 269 → f = true ∧ a.x = -1 ∧ a.y = 18 ∧ a.z = 0) ∧
      (a.c5 = 256 → b = false ∧ a.x = 2) ∧
      (a.c5 = 258 → b = true ∧ a.x = 2) :=
  of_decide_eq_true (List.all_eq_true.mp (column_check b f l) a ha)

private theorem centre_small (mask : Fin 4 → Bool) (c : SeedCell 3 ℕ)
    (hc : c ∈ centreM mask) : ∃ a : Entry, c.tile = a.tile ∧ a.c5 ≤ 6 := by
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨seedcE, rfl, by norm_num [seedcE, cE]⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    refine ⟨trunkT mask j, rfl, ?_⟩
    unfold trunkT
    split <;> norm_num [hubE, trunkE, cE]

private theorem lane_small (n : ℕ) (c : SeedCell 3 ℕ)
    (hc : c ∈ laneM n) : ∃ a : Entry, c.tile = a.tile ∧ a.c5 ≤ 6 := by
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      refine ⟨northT n j, rfl, ?_⟩
      unfold northT
      split <;> norm_num [turnE, northE, cE]
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      refine ⟨westT n j, rfl, ?_⟩
      unfold westT
      split <;> norm_num [cornerE, westE, cE]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨riserE, rfl, by norm_num [riserE, cE]⟩

theorem fullM_cell_cases {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool} {q : Position 3} {t : Tile3 String}
    (h : (fullM runtimeLabel n y0 mask words).raw q = some t) :
    (∃ (k : Fin 4) (a : Entry), a.c5 ≤ 6 ∧ t = framedEntry k a) ∨
    ∃ (k : Fin 4) (i : ℕ) (a : Entry),
      mask k = true ∧ i < (words k).length ∧
      a ∈ colTemplate branchTemplates (words k) i ∧
      q = move (qt k) (vOff n y0) (cellPos (resOrigin n) i a) ∧
      t = framedEntry k a := by
  obtain ⟨c, hc, rfl, rfl⟩ := raw_eq_some_mem h
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨a, ha, hb⟩ := centre_small mask c0 hc0
    refine Or.inl ⟨0, a, hb, ?_⟩
    change mapTile (runtimeLabel ∘ sideLabel 0)
      (rotateTile .zero c0.tile) = framedEntry 0 a
    rw [ha]
    rfl
  · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      rcases List.mem_append.mp hc0 with hl | hr
      · obtain ⟨a, ha, hb⟩ := lane_small n c0 hl
        refine Or.inl ⟨k, a, hb, ?_⟩
        change mapTile (runtimeLabel ∘ sideLabel k)
          (rotateTile (qt k) c0.tile) = framedEntry k a
        rw [ha]
        rfl
      · obtain ⟨i, hi, a, ha, rfl⟩ := SeedColumns.mem_seedManifest.mp hr
        exact Or.inr ⟨k, i, a, hm, hi, ha, rfl, rfl⟩
    · rw [if_neg hm] at hk
      simp at hk

/-! Uniform geometry: derive the offsets from the committed gate equality. -/

def keyPos (n : ℕ) (y0 : Macro) (s : Side) (j : ℕ) (b : Bool) : Position 3 :=
  RetentionR5Home.place n (slice.embed y0) s.val
    (R5NativeKeyParams.keyCell n j b)

def markerPos (n : ℕ) (y0 : Macro) (s : Side) : Position 3 :=
  R5ServiceSeam.recvCell n (y0, s) (SeedColumns.pos (-1) 8 4)

theorem gate_pos (n : ℕ) (a : Entry)
    (hx : a.x = -1) (hy : a.y = 18) (hz : a.z = 0) :
    cellPos (resOrigin n) 0 a = SeedColumns.gateCell (resOrigin n) := by
  funext d
  fin_cases d <;>
    simp [cellPos, SeedColumns.gateCell, SeedColumns.pos,
      Position.translate, hx, hy, hz] <;> ring

theorem key_pos (n : ℕ) (y0 : Macro) (k : Fin 4) (j : ℕ) (b : Bool) :
    move (qt k) (vOff n y0) (cellPos (resOrigin n) j (keyE b)) =
      keyPos n y0 (sideIdx k) j b := by
  have hg := R5SeedInputsNative.gate_move n y0 k
  rw [R5ServiceInstallLayout.gateCell, RetentionR5Commit.place_eq_at,
    R5ServiceInstallLayout.rot_eq_rotSide] at hg
  unfold keyPos
  rw [RetentionR5Commit.place_eq_at, R5ServiceInstallLayout.rot_eq_rotSide]
  funext d
  have hd := congrFun hg d
  fin_cases k <;> fin_cases d <;> cases b <;>
    simp [move, qt, QuarterTurn.rotatePosition, Position.translate,
      cellPos, keyE, SeedColumns.gateCell, SeedColumns.pos,
      R5NativeKeyParams.keyCell, RetentionR5Commit.at_,
      R5ServiceInstallLayout.rotSide, sideIdx, RetentionR5Home.vec] at hd ⊢ <;>
    linarith

theorem marker_pos (n : ℕ) (y0 : Macro) (k : Fin 4) :
    move (qt k) (vOff n y0) (cellPos (resOrigin n) 0 markerE) =
      markerPos n y0 (sideIdx k) := by
  have hg := R5SeedInputsNative.gate_move n y0 k
  rw [R5ServiceInstallLayout.gateCell_eq_at] at hg
  funext d
  have hd := congrFun hg d
  fin_cases k <;> fin_cases d <;>
    simp [markerPos, R5ServiceSeam.recvCell, move, qt,
      QuarterTurn.rotatePosition, Position.translate, cellPos, markerE,
      SeedColumns.gateCell, SeedColumns.pos, RetentionR5Commit.at_,
      R5ServiceInstallLayout.rotSide, sideIdx, RetentionR5Home.vec] at hd ⊢ <;>
    linarith

/-! Global gate census and per-column key readback. -/

theorem fullM_column {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    {k : Fin 4} (hm : mask k = true) {i : ℕ} (hi : i < (words k).length)
    {a : Entry} (ha : a ∈ colTemplate branchTemplates (words k) i) :
    (fullM runtimeLabel n y0 mask words).raw
        (move (qt k) (vOff n y0) (cellPos (resOrigin n) i a)) =
      some (framedEntry k a) := by
  apply raw_fullM_moved (c := colCell (resOrigin n) i a) hlen
  apply mem_fullM_side hm
  exact List.mem_append_right _
    (SeedColumns.mem_seedManifest.mpr ⟨i, hi, a, ha, rfl⟩)

private theorem word_nonempty {n : ℕ} {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) (k : Fin 4) :
    0 < (words k).length := by
  rw [hlen]
  have h := R5PayloadScale.r5C_add_two n
  omega

theorem fullM_gate_present {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    {s : Side} (hm : mask (sideIdx s) = true) :
    (fullM runtimeLabel n y0 mask words).raw (gateCell n y0 s) =
      some (tdnGate s false) := by
  have ha : gateE ∈ colTemplate branchTemplates (words (sideIdx s)) 0 :=
    gateE_mem _ _
  have h := fullM_column (y0 := y0) hlen hm (word_nonempty hlen _) ha
  rw [gate_pos n gateE rfl rfl rfl, R5SeedInputsNative.gate_move,
    framed_gate, R5SeedInput.sideIdx_sideIdx] at h
  exact h

theorem fullM_marker_present {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    {s : Side} (hm : mask (sideIdx s) = true) :
    (fullM runtimeLabel n y0 mask words).raw (markerPos n y0 s) =
      some (R5NativeKeyParams.markerTile s false) := by
  have ha : markerE ∈ colTemplate branchTemplates (words (sideIdx s)) 0 :=
    markerE_mem _ _
  have h := fullM_column (y0 := y0) hlen hm (word_nonempty hlen _) ha
  rw [marker_pos, framed_marker, R5SeedInput.sideIdx_sideIdx] at h
  exact h

theorem fullM_key_present {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    {s : Side} (hm : mask (sideIdx s) = true) {j : ℕ}
    (hj : j < (words (sideIdx s)).length) :
    (fullM runtimeLabel n y0 mask words).raw
      (keyPos n y0 s j ((words (sideIdx s)).getD j false)) =
      some (R5NativeKeyParams.keyTile s false j
        ((words (sideIdx s)).getD j false)) := by
  have ha : keyE ((words (sideIdx s)).getD j false) ∈
      colTemplate branchTemplates (words (sideIdx s)) j := keyE_mem _ _ _
  have h := fullM_column (y0 := y0) hlen hm hj ha
  rw [key_pos, framed_key, R5SeedInput.sideIdx_sideIdx] at h
  exact h

/-! Receipt expansion. -/

theorem pub_cells_iff {SL : Type} [DecidableEq SL]
    (n C M : ℕ) (K : WordKeys SL) (p : Bool) (e : Edge) (v : Payload C M)
    (X : RawAssembly 3 (GluePort SL)) :
    (pubReceipt n C M K p e v).Holds X ↔
      X (gateCell n e.1 e.2) = some (K.gateTile e.2 p) ∧
      X (K.markerCell e) = some (K.markerTile e.2 p) ∧
      ∀ j, j < C + 2 →
        X (RetentionR5Home.place n (slice.embed e.1) e.2.val
          (K.keyCell j (bit v.1 j))) = some (K.keyTile e.2 p j (bit v.1 j)) := by
  rw [pubReceipt, Receipt.withGate_holds_iff,
    markedWord, Receipt.withGate_holds_iff]
  constructor
  · rintro ⟨hg, hm, hw⟩
    exact ⟨hg, hm, fun j hj =>
      hw _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩
  · rintro ⟨hg, hm, hw⟩
    refine ⟨hg, hm, ?_⟩
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact hw j (Finset.mem_range.mp hj)

/-! Native specialization. Ordinary abbreviations, never local notation. -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

noncomputable abbrev NP : Type :=
  Payload (r5C (nD code hcode hseed scalePred decoder).n)
    (r5M (nD code hcode hseed scalePred decoder).n)

noncomputable abbrev NK : WordKeys String :=
  R5SeedInputsNative.nK code hcode hseed scalePred decoder

noncomputable abbrev NRaw : RawAssembly 3 (GluePort String) :=
  (nD code hcode hseed scalePred decoder).simulator.seedState.1

def Active (s : Side) : Prop :=
  (R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode (sideIdx s) = true

def ReceiptSource : Prop :=
  ∀ (p : Bool) (e : Edge) (v : NP code hcode hseed scalePred decoder),
    (pubReceipt (nD code hcode hseed scalePred decoder).n
      (r5C (nD code hcode hseed scalePred decoder).n)
      (r5M (nD code hcode hseed scalePred decoder).n)
      (NK code hcode hseed scalePred decoder) p e v).Holds
        (NRaw code hcode hseed scalePred decoder) →
      e.1 = R5SeedInputsNative.y₀ code hseed

end Native

end Tile.Section4.Round3.R5SeedReceiptNative
