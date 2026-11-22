/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.InputsNative
public import Tile.Construction.Seed.Inventory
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

namespace Tile.Construction.Seed.ReceiptNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed
open Tile.ATAM.R5Service (Macro Side Edge Tile3)
open Tile.Construction.Seed.MacroSeedGlue
  (mapTile move moveCell movedM move_injective raw_eq_some_mem)
open Tile.Construction.Seed.MacroSeedValid
open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)
open Tile.Construction.Seed.MacroSeedLane (resOrigin sideIdx)
open Tile.Construction.Seed.Columns (Entry cellPos colCell colTemplate)
open Tile.Construction.Model.ServiceInstallLayout (Payload gateCell slice Port)
open Tile.Construction.Model.ServiceModel
  (WordKeys bit)
open Tile.Construction.Model.ServiceGate (Receipt)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Native.KeyData (tdnGate)
open Tile.Construction.Native.KeysClaims (nD)
open Tile.Construction.Seed.Inventory (runtimeLabel)

/-! Fixed source data. No size parameter occurs in these checks. -/

def framedEntry (k : Fin 4) (a : Entry) : Tile3 String :=
  mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) a.tile)

def gateE : Entry :=
  ⟨-1, 18, 0, 0, 0, 0, 0, 111, 269, true, 6, false⟩

/-! Each entry sits at a fixed template position (`Tile.Construction.Seed.MacroSeedBranch.gateIdx`,
`markerIdx`, `keyIdx`); the check reads that one position. -/

theorem gateE_at : ∀ b l : Bool,
    (branchTemplates b true l)[Tile.Construction.Seed.MacroSeedBranch.gateIdx b l]? =
        some gateE := by decide +kernel

theorem gateE_mem (b l : Bool) : gateE ∈ branchTemplates b true l :=
  List.mem_of_getElem? (gateE_at b l)

theorem framed_gate (k : Fin 4) :
    framedEntry k gateE = tdnGate (sideIdx k) false := by
  funext d
  rcases d with ⟨a, sg⟩
  fin_cases k <;> fin_cases a <;> cases sg <;> decide +kernel

/-! Uniform geometry: derive the offsets from the committed gate equality. -/

theorem gate_pos (n : ℕ) (a : Entry)
    (hx : a.x = -1) (hy : a.y = 18) (hz : a.z = 0) :
    cellPos (resOrigin n) 0 a = Tile.Construction.Seed.Columns.gateCell (resOrigin n) := by
  funext d
  fin_cases d <;>
    simp [cellPos, Tile.Construction.Seed.Columns.gateCell, Tile.Construction.Seed.Columns.pos,
      Position.translate, hx, hy, hz] <;> ring

/-! Global gate census and per-column key readback. -/

theorem fullM_column {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
    {k : Fin 4} (hm : mask k = true) {i : ℕ} (hi : i < (words k).length)
    {a : Entry} (ha : a ∈ colTemplate branchTemplates (words k) i) :
    (fullM runtimeLabel n y0 mask words).raw
        (move (qt k) (vOff n y0) (cellPos (resOrigin n) i a)) =
      some (framedEntry k a) := by
  apply raw_fullM_moved (c := colCell (resOrigin n) i a) hlen
  apply mem_fullM_side hm
  exact List.mem_append_right _
    (Tile.Construction.Seed.Columns.mem_seedManifest.mpr ⟨i, hi, a, ha, rfl⟩)

private theorem word_nonempty {n : ℕ} {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) (k : Fin 4) :
    0 < (words k).length := by
  rw [hlen]
  have h := Tile.Construction.Model.PayloadScale.r5C_add_two n
  omega

theorem fullM_gate_present {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
    {s : Side} (hm : mask (sideIdx s) = true) :
    (fullM runtimeLabel n y0 mask words).raw (gateCell n y0 s) =
      some (tdnGate s false) := by
  have ha : gateE ∈ colTemplate branchTemplates (words (sideIdx s)) 0 :=
    gateE_mem _ _
  have h := fullM_column (y0 := y0) hlen hm (word_nonempty hlen _) ha
  rw [gate_pos n gateE rfl rfl rfl, Tile.Construction.Seed.InputsNative.gate_move,
    framed_gate, Tile.Construction.Seed.Input.sideIdx_sideIdx] at h
  exact h

/-! Receipt expansion. -/

/-! Native specialization. Ordinary abbreviations, never local notation. -/

end Tile.Construction.Seed.ReceiptNative
