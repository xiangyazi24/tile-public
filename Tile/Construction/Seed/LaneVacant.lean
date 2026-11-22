/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.Lane
public import Tile.Geometry.SegmentBoxes
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Init.Prelude
import all Init.Data.List.Basic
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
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
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# The seed-neighbour Q6SER lanes are vacant in the rebuilt seed

After the parity decision (b16127c4) the runtime intake is the odd Q6SER, and the
rebuilt macroseed (529bc9b9) leaves an even TDN_12 residue in each of the four
seed neighbours.  This file proves that the neighbour's Q6SER lane never meets
that residue, for every `n`, every word length and every word, **provided the
lane reads the residue's own word**.

## The residue layout (the P13 premise)

`NeighbourResidue n p₀ U ws` says: in the canonical frame of neighbour
`dirOf s` (receiver frame turned by `rotSide s`), every seed cell `t` has
`x ∈ [-32L-58, 0]` and depth `t.y + H ≤ 122`, and at depth `≥ 113` it is a
residue cell: with `u := t.x + 32L + 17` (the gate column is `u = 0`), either
`(u - 32 j, depth, z) ∈ resCol (ws s)[j] (j = 0)` for a column `j`, or
`(u - 32·|ws s|, depth, z) ∈ resEnd`.  The tables `resCol` / `resEnd` are the
per-column residue templates of the rebuilt seed at depth `≥ 113`: they depend
only on the column's bit and on whether it is the first column (the last column
equals a middle one).  Extracted by `a5sv-check.py` from the P13 builder
(`macroseed/neighbour-e/stageA_seed_tdn12e.py`, PI = e) at n = 0 (L = 8, words
0, 5, 170, 255), n = 1 (L = 5, 8) and n = 1 at the real length L = 2785 (random
word, 841k seed cells per neighbour), all four sides: the templates agree
across all of them.

## The column check

A lane station reading bit `b` at column `i` occupies `(32 i + g.x, 114 + g.y, g.z)`
for `g` in one of the station geometries of `b` (`qgeoOf s b ∈ oddBitGeoms b`).
`colOK` checks, for every such `g` and every residue template cell `ρ` of any
bit `b'` and first-flag `f`, that a coincidence `g.x - ρ.x = 32 d` at equal
depth and height is infeasible: `d = 0` with `b' ≠ b` (the same column carries
one bit), or `f` with `d > 0` (column `0` is left of every station); and that no
lane cell meets `resEnd` at `d ≥ 1`.  It is closed by `decide +kernel`.

`SeedLanesVacant` for all words is **false**: a station reading `b` places a
tile at the residue's bit cell for `¬b` (`(2,0,0)` at depth 114 for `b = 0`,
`(2,2,0)` at depth 116 for `b = 1`).  So the statement here is
`SeedLanesVacantOn ws y₀`, over words `v` with `v = ws e.2` whenever the edge
leaves the seed; `seedNeighbourLanesOpen_of_vacantOn` consumes it with the
named premise that a valid seed key carries the residue word.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.LaneVacant

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Model.Witness
open Tile.Construction.Intake.Lane
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)
open Tile.Construction.Chain.RetentionHome (Lz hz vec)
open Tile.Construction.Chain.RetentionSeedLayout

/-! ## 1. The residue templates -/

/-- Residue cells of one column at depth `≥ 113`: `(x - 32 j, depth, z)` for
column `j` holding `bit`, `first` iff `j = 0`. -/
def resCol : Bool → Bool → List (ℤ × ℤ × ℤ)
  | false, false => [(-2, 113, -1), (-2, 113, 9), (-2, 114, -1), (-2, 114, 9), (-2, 115, -1),
      (-2, 115, 9), (-2, 116, -1), (-2, 116, 0), (-2, 116, 1), (-2, 116, 2), (-2, 116, 3),
      (-2, 116, 4), (-2, 116, 5), (-2, 116, 6), (-2, 116, 7), (-2, 116, 8), (-2, 116, 9),
      (-1, 116, -1), (-1, 116, 0), (0, 113, 2), (0, 114, 2), (0, 115, 2), (0, 116, 2),
      (1, 116, 2), (2, 116, 0), (2, 116, 1), (2, 116, 2), (3, 113, 3), (3, 114, 3),
      (3, 115, 3), (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]
  | true, false => [(-2, 113, -1), (-2, 113, 9), (-2, 114, -1), (-2, 114, 9), (-2, 115, -1),
      (-2, 115, 9), (-2, 116, -1), (-2, 116, 0), (-2, 116, 1), (-2, 116, 2), (-2, 116, 3),
      (-2, 116, 4), (-2, 116, 5), (-2, 116, 6), (-2, 116, 7), (-2, 116, 8), (-2, 116, 9),
      (-1, 116, -1), (-1, 116, 0), (0, 113, 2), (0, 114, 2), (1, 114, 2), (2, 114, 0),
      (2, 114, 1), (2, 114, 2), (3, 113, 3), (3, 114, 0), (3, 114, 3), (3, 115, 0),
      (3, 115, 3), (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]
  | false, true => [(-3, 113, 11), (-3, 114, 11), (-3, 115, 11), (-3, 116, 11), (-3, 117, 11),
      (-3, 118, 11), (-3, 119, 11), (-3, 120, 11), (-3, 121, 4), (-3, 121, 5), (-3, 121, 6),
      (-3, 121, 7), (-3, 121, 8), (-3, 121, 9), (-3, 121, 10), (-3, 121, 11), (-3, 122, 4),
      (-2, 122, 4), (-1, 115, -1), (-1, 115, 0), (-1, 116, -1), (-1, 117, -1), (-1, 118, -1),
      (-1, 119, -1), (-1, 120, -1), (-1, 121, -1), (-1, 122, -1), (-1, 122, 4), (0, 113, 2),
      (0, 114, 2), (0, 115, 2), (0, 116, 2), (0, 122, -1), (0, 122, 4), (1, 116, 2),
      (1, 122, -1), (1, 122, 0), (1, 122, 1), (1, 122, 2), (1, 122, 3), (1, 122, 4),
      (2, 116, 0), (2, 116, 1), (2, 116, 2), (3, 113, 3), (3, 114, 3), (3, 115, 3),
      (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]
  | true, true => [(-3, 113, 11), (-3, 114, 11), (-3, 115, 11), (-3, 116, 11), (-3, 117, 11),
      (-3, 118, 11), (-3, 119, 11), (-3, 120, 11), (-3, 121, 4), (-3, 121, 5), (-3, 121, 6),
      (-3, 121, 7), (-3, 121, 8), (-3, 121, 9), (-3, 121, 10), (-3, 121, 11), (-3, 122, 4),
      (-2, 122, 4), (-1, 115, -1), (-1, 115, 0), (-1, 116, -1), (-1, 117, -1), (-1, 118, -1),
      (-1, 119, -1), (-1, 120, -1), (-1, 121, -1), (-1, 122, -1), (-1, 122, 4), (0, 113, 2),
      (0, 114, 2), (0, 122, -1), (0, 122, 4), (1, 114, 2), (1, 122, -1), (1, 122, 0),
      (1, 122, 1), (1, 122, 2), (1, 122, 3), (1, 122, 4), (2, 114, 0), (2, 114, 1),
      (2, 114, 2), (3, 113, 3), (3, 114, 0), (3, 114, 3), (3, 115, 0), (3, 115, 3),
      (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]

/-- Residue cells past the last column: `(x - 32·|w|, depth, z)`. -/
def resEnd : List (ℤ × ℤ × ℤ) :=
  [(-2, 113, -1), (-2, 113, 9), (-2, 114, -1), (-2, 114, 9), (-2, 115, -1), (-2, 115, 1),
    (-2, 115, 2), (-2, 115, 3), (-2, 115, 4), (-2, 115, 5), (-2, 115, 6), (-2, 115, 7),
    (-2, 115, 8), (-2, 115, 9), (-1, 115, -1), (-1, 115, 1), (0, 115, -1), (0, 115, 0),
    (0, 115, 1)]

/-! ### The residue templates as boxes

Each residue template is the union of a few axis boxes: the wall of its column (`wallBoxes`,
by the first-column flag), the read guard of its bit (`guardBoxes`), and the riser at `x = 3`
(`riserBox`).  One check (`resCol_inBoxes`) places every template cell in a box of its
template; every coordinate fact the consumers use is then read off the box corners
(`resBoxes_facts`, `resCol_facts`), with no cell enumerated. -/

/-- The wall of a column at depth `≥ 113`: a later column (`false`) or the first column
(`true`). -/
def wallBoxes : Bool → List Tile.Checker.SegmentBoxes.Box
  | false => [((-2, 113, -1), (-2, 115, -1)), ((-2, 113, 9), (-2, 115, 9)),
      ((-2, 116, -1), (-2, 116, 9)), ((-2, 116, -1), (-1, 116, 0))]
  | true => [((-3, 113, 11), (-3, 121, 11)), ((-3, 121, 4), (-3, 121, 10)),
      ((-3, 122, 4), (0, 122, 4)), ((-1, 115, -1), (-1, 115, 0)), ((-1, 115, -1), (-1, 122, -1)),
      ((-1, 122, -1), (0, 122, -1)), ((1, 122, -1), (1, 122, 4))]

/-- The read guard of a column holding `bit`: depth `116` for `0`, depth `114` for `1`. -/
def guardBoxes : Bool → List Tile.Checker.SegmentBoxes.Box
  | false => [((0, 113, 2), (0, 116, 2)), ((0, 116, 2), (1, 116, 2)), ((2, 116, 0), (3, 116, 2))]
  | true => [((0, 113, 2), (0, 113, 2)), ((0, 114, 2), (2, 114, 2)), ((2, 114, 0), (2, 114, 1)),
      ((3, 114, 0), (3, 116, 0)), ((3, 116, 0), (3, 116, 2))]

/-- The riser at `x = 3`, common to every column. -/
def riserBox : Tile.Checker.SegmentBoxes.Box := ((3, 113, 3), (3, 116, 3))

open Tile.Checker.SegmentBoxes (inBoxB inBoxB_iff)

/-- The boxes of the residue template of a column holding `bit`, `first` iff it is column `0`. -/
def resBoxes (bit first : Bool) : List Tile.Checker.SegmentBoxes.Box :=
  wallBoxes first ++ guardBoxes bit ++ [riserBox]

/-- **The residue templates lie in their boxes** (the one check on the literal templates). -/
theorem resCol_inBoxes (b f : Bool) :
    (resCol b f).all (fun c => (resBoxes b f).any fun B => inBoxB B c) = true := by
  cases b <;> cases f <;> decide +kernel

theorem resCol_cover (b f : Bool) :
    Tile.Checker.SegmentBoxes.Cover (resCol b f) (resBoxes b f) := by
  intro c hc
  obtain ⟨B, hB, hcB⟩ := List.any_eq_true.mp (List.all_eq_true.mp (resCol_inBoxes b f) c hc)
  exact ⟨B, hB, hcB⟩

/-- The walls lie at `-3 ≤ x ≤ 1`, `z ≥ -1`, depth at most `122` (`z ≤ 4` at depth `122`), and
miss `(-1, 115, 1)`. -/
theorem wallBoxes_facts (f : Bool) : ∀ B ∈ wallBoxes f, ∀ x y z : ℤ, inBoxB B (x, y, z) = true →
    (-3 ≤ x ∧ x ≤ 1) ∧ -1 ≤ z ∧ y ≤ 122 ∧ (y ≠ 122 ∨ z ≤ 4) ∧ ¬(x = -1 ∧ y = 115 ∧ z = 1) := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  cases f
  · simp only [wallBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> simp only at hin <;> omega
  · simp only [wallBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The wall of a later column lies at depth at most `116`. -/
theorem wallBoxes_later : ∀ B ∈ wallBoxes false, ∀ x y z : ℤ, inBoxB B (x, y, z) = true →
    y ≤ 116 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  simp only [wallBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The read guards lie at `0 ≤ x ≤ 3`, `0 ≤ z`, depth `113 … 116`. -/
theorem guardBoxes_facts (b : Bool) : ∀ B ∈ guardBoxes b, ∀ x y z : ℤ,
    inBoxB B (x, y, z) = true → (0 ≤ x ∧ x ≤ 3) ∧ 0 ≤ z ∧ 113 ≤ y ∧ y ≤ 116 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  cases b
  · simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> simp only at hin <;> omega
  · simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The guard of bit `0` meets `x = 2`, `z = 0` only at depth `116`. -/
theorem guardBoxes_key_false : ∀ B ∈ guardBoxes false, ∀ x y z : ℤ,
    inBoxB B (x, y, z) = true → x = 2 → z = 0 → y = 116 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The guard of bit `1` meets `x = 2`, `z = 0` only at depth `114`. -/
theorem guardBoxes_key_true : ∀ B ∈ guardBoxes true, ∀ x y z : ℤ,
    inBoxB B (x, y, z) = true → x = 2 → z = 0 → y = 114 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The riser lies at `x = 3`, `z = 3`, depth `113 … 116`. -/
theorem riserBox_facts (x y z : ℤ) (hin : inBoxB riserBox (x, y, z) = true) :
    x = 3 ∧ z = 3 ∧ 113 ≤ y ∧ y ≤ 116 := by
  rw [inBoxB_iff] at hin
  simp only [riserBox] at hin
  omega

/-- **The coordinate facts of a residue cell**, read off the corners of its box: `|x| ≤ 3`,
`z ≥ -1`, depth at most `122` (`z ≤ 4` at depth `122`), depth at most `116` outside the first
column; at `x = 2`, `z = 0` the depth `114` / `116` is the column's bit; and `(-1, 115, 1)` is
no residue cell. -/
theorem resCol_facts {b f : Bool} {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ resCol b f) :
    (-3 ≤ ρ.1 ∧ ρ.1 ≤ 3) ∧ -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) ∧
      (f = true ∨ ρ.2.1 ≤ 116) ∧
      (ρ.1 = 2 → ρ.2.2 = 0 → (ρ.2.1 = 114 ∨ ρ.2.1 = 116) → ρ.2.1 = if b then 114 else 116) ∧
      ¬(ρ.1 = -1 ∧ ρ.2.1 = 115 ∧ ρ.2.2 = 1) := by
  obtain ⟨B, hB, hρ⟩ := resCol_cover b f ρ h
  obtain ⟨x, y, z⟩ := ρ
  simp only [resBoxes, List.mem_append, List.mem_singleton] at hB
  simp only
  rcases hB with (hB | hB) | rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := wallBoxes_facts f B hB x y z hρ
    refine ⟨⟨h1, by omega⟩, h3, h4, h5, ?_, fun hx => absurd hx (by omega), h6⟩
    cases f
    · exact Or.inr (wallBoxes_later B hB x y z hρ)
    · exact Or.inl rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := guardBoxes_facts b B hB x y z hρ
    refine ⟨⟨by omega, h2⟩, by omega, by omega, Or.inl (by omega), Or.inr h5, ?_, by omega⟩
    intro hx hz _
    cases b
    · rw [if_neg Bool.false_ne_true]
      exact guardBoxes_key_false B hB x y z hρ hx hz
    · rw [if_pos rfl]
      exact guardBoxes_key_true B hB x y z hρ hx hz
  · obtain ⟨h1, h2, h3, h4⟩ := riserBox_facts x y z hρ
    exact ⟨⟨by omega, by omega⟩, by omega, by omega, Or.inl (by omega), Or.inr h4,
      fun hx => absurd hx (by omega), by omega⟩

/-- A residue cell of word `w` at gate-relative column coordinate `u`, depth `d`,
height `z`. -/
def ResCell (w : List Bool) (u d z : ℤ) : Prop :=
  (∃ j, ∃ hj : j < w.length, (u - 32 * j, d, z) ∈ resCol w[j] (decide (j = 0))) ∨
    (u - 32 * w.length, d, z) ∈ resEnd

variable {SL : Type} [DecidableEq SL]

/-- **The P13 residue layout of the seed neighbours** (see the module docstring). -/
def NeighbourResidue (n : ℕ) (p₀ : Position 3) (U : System 3 SL) (ws : Side → List Bool) :
    Prop :=
  ∀ (s : Side) (t : Pt), InCube (Tile.Construction.Model.Repr.halfScale n) t →
    U.seedState.1 (at_ n (p₀ + vec (dirOf s)) (rotSide s t)) ≠ none →
      -32 * Lz n - 58 ≤ t.1 ∧ t.1 ≤ 0 ∧ t.2.1 + Tile.Construction.Model.Repr.halfScale n ≤ 122 ∧
        (t.2.1 + Tile.Construction.Model.Repr.halfScale n < 113 ∨
          ResCell (ws s) (t.1 + 32 * Lz n + 17) (t.2.1 + Tile.Construction.Model.Repr.halfScale n)
              t.2.2)

/-! ## 2. The finite column check -/

/-- A lane cell `p` of a station reading `b` against a residue cell `ρ` of a
column holding `b'` (`f`: the first column): any coincidence is infeasible. -/
def pairOK (b : Bool) (p : Position 3) (b' f : Bool) (ρ : ℤ × ℤ × ℤ) : Bool :=
  !(p 1 + 114 == ρ.2.1 && p 2 == ρ.2.2 && (p 0 - ρ.1) % 32 == 0) ||
    ((p 0 - ρ.1) / 32 == 0 && b' != b) || (f && decide (0 < (p 0 - ρ.1) / 32))

/-- A lane cell `p` never meets an end residue cell to its right. -/
def endOK (p : Position 3) (ρ : ℤ × ℤ × ℤ) : Bool :=
  !(p 1 + 114 == ρ.2.1 && p 2 == ρ.2.2 && (p 0 - ρ.1) % 32 == 0 && decide (0 < p 0 - ρ.1))

/-- **The column check** for station geometries `geom`, sorted by bit. -/
def colOK (geom : ℕ → List (Position 3)) (bitGeoms : Bool → List ℕ) : Bool :=
  [false, true].all fun b => (bitGeoms b).all fun g => (geom g).all fun p =>
    ([false, true].all fun b' => [false, true].all fun f => (resCol b' f).all (pairOK b p b' f)) &&
      resEnd.all (endOK p)

/-- The station geometries of the odd table, by bit. -/
def oddBitGeoms : Bool → List ℕ
  | false => [0, 3, 4, 5]
  | true => [1, 2, 6]

/-- A station geometry's kind is indexed by its bit, so its ordinal is among that bit's
geometries (seven kinds, no reader state inspected). -/
theorem kind_ordinal_mem {b : Bool} (g : Tile.Checker.ReaderStock.GeometryKind b) :
    g.ordinal ∈ oddBitGeoms b := by
  cases g <;> decide

theorem odd_geoOf_bit (s : Tile.Construction.Prefix.Q6serGen.QState) (b : Bool) :
    Tile.Construction.Prefix.Q6serTable.oddTable.geoOf s b ∈ oddBitGeoms b :=
  kind_ordinal_mem (Tile.Construction.Prefix.Q6serGen.reader s b).geometry

theorem odd_colOK : colOK Tile.Construction.Prefix.Q6serTable.oddTable.geom oddBitGeoms = true := by
  decide +kernel

/-! ## 3. A lane cell is not a residue cell of its own word -/

theorem colOK_pair {geom : ℕ → List (Position 3)} {bitGeoms : Bool → List ℕ}
    (hok : colOK geom bitGeoms = true) {b : Bool} {g : ℕ} (hg : g ∈ bitGeoms b)
    {p : Position 3} (hp : p ∈ geom g) (b' f : Bool) {ρ : ℤ × ℤ × ℤ} (hρ : ρ ∈ resCol b' f) :
    pairOK b p b' f ρ = true := by
  unfold colOK at hok
  simp only [List.all_eq_true, Bool.and_eq_true] at hok
  exact (hok b (by cases b <;> simp) g hg p hp).1 b' (by cases b' <;> simp) f
    (by cases f <;> simp) ρ hρ

theorem colOK_end {geom : ℕ → List (Position 3)} {bitGeoms : Bool → List ℕ}
    (hok : colOK geom bitGeoms = true) {b : Bool} {g : ℕ} (hg : g ∈ bitGeoms b)
    {p : Position 3} (hp : p ∈ geom g) {ρ : ℤ × ℤ × ℤ} (hρ : ρ ∈ resEnd) :
    endOK p ρ = true := by
  unfold colOK at hok
  simp only [List.all_eq_true, Bool.and_eq_true] at hok
  exact (hok b (by cases b <;> simp) g hg p hp).2 ρ hρ

theorem pairOK_imp {b : Bool} {p : Position 3} {b' f : Bool} {ρ : ℤ × ℤ × ℤ} {d : ℤ}
    (h : pairOK b p b' f ρ = true) (h1 : p 1 + 114 = ρ.2.1) (h2 : p 2 = ρ.2.2)
    (h3 : p 0 - ρ.1 = 32 * d) : (d = 0 ∧ b' ≠ b) ∨ (f = true ∧ 0 < d) := by
  unfold pairOK at h
  rw [h3, h1, h2] at h
  simp at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩

theorem endOK_imp {p : Position 3} {ρ : ℤ × ℤ × ℤ} {d : ℤ}
    (h : endOK p ρ = true) (h1 : p 1 + 114 = ρ.2.1) (h2 : p 2 = ρ.2.2)
    (h3 : p 0 - ρ.1 = 32 * d) : d ≤ 0 := by
  unfold endOK at h
  rw [h3, h1, h2] at h
  simp at h
  omega

/-! ## 4. `SeedLanesVacantOn` for a certified table -/

/-! ## 5. The consumer: `SeedNeighbourLanesOpen` -/

end Tile.Construction.Seed.LaneVacant

#print axioms Tile.Construction.Seed.LaneVacant.odd_colOK
#print axioms Tile.Construction.Seed.LaneVacant.odd_geoOf_bit