/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5LaneR5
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

namespace Tile.Section4.Round3.R5SeedLaneVacant

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5Witness
open Tile.Section4.Round3.R5LaneR5
open Tile.Section4.Round3.ScaleR5 (Pt)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_ dirOf)
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec)
open Tile.Section4.Round3.RetentionR5SeedLayout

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

/-- A residue cell of word `w` at gate-relative column coordinate `u`, depth `d`,
height `z`. -/
def ResCell (w : List Bool) (u d z : ℤ) : Prop :=
  (∃ j, ∃ hj : j < w.length, (u - 32 * j, d, z) ∈ resCol w[j] (decide (j = 0))) ∨
    (u - 32 * w.length, d, z) ∈ resEnd

variable {SL : Type} [DecidableEq SL]

/-- **The P13 residue layout of the seed neighbours** (see the module docstring). -/
def NeighbourResidue (n : ℕ) (p₀ : Position 3) (U : System 3 SL) (ws : Side → List Bool) :
    Prop :=
  ∀ (s : Side) (t : Pt), InCube (ReprR5.halfScale n) t →
    U.seedState.1 (at_ n (p₀ + vec (dirOf s)) (rotSide s t)) ≠ none →
      -32 * Lz n - 58 ≤ t.1 ∧ t.1 ≤ 0 ∧ t.2.1 + ReprR5.halfScale n ≤ 122 ∧
        (t.2.1 + ReprR5.halfScale n < 113 ∨
          ResCell (ws s) (t.1 + 32 * Lz n + 17) (t.2.1 + ReprR5.halfScale n) t.2.2)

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

theorem odd_geoOf_bit (s : Q6serGen.QState) (b : Bool) :
    PassDriverQ6serTable.oddTable.geoOf s b ∈ oddBitGeoms b := by
  cases s <;> cases b <;> decide

theorem odd_colOK : colOK PassDriverQ6serTable.oddTable.geom oddBitGeoms = true := by
  decide +kernel

/-- Mutant: with the bits of the station geometries swapped (a lane reading the
opposite bit) the check fails, at the read-guard cells. -/
theorem odd_colOK_swapped : colOK PassDriverQ6serTable.oddTable.geom (fun b => oddBitGeoms (!b)) = false := by
  decide +kernel

/-! ## 3. A lane cell is not a residue cell of its own word -/

/-- A move of a driver row is a move of the station reading `w[i]`, with
`w.length - 1 - i` symbols after it. -/
theorem mem_rowMoves_idx {QL : Type} {Q : PassDriver.Driver 3 QL} :
    ∀ (s : Q.State) (w : List Bool) (m : Position 3 × TileType 3 (GluePort QL)),
      m ∈ rowMoves Q s w → ∃ (i : ℕ) (hi : i < w.length) (s' : Q.State),
        m ∈ Q.placed s' w[i] (w.length - 1 - i)
  | _, [], m, hm => by simp [rowMoves] at hm
  | s, b :: w, m, hm => by
      rcases List.mem_append.mp hm with h | h
      · exact ⟨0, by simp, s, by simpa using h⟩
      · obtain ⟨i, hi, s', hs'⟩ := mem_rowMoves_idx (Q.step s b) w m h
        refine ⟨i + 1, by simp; omega, s', ?_⟩
        simp only [List.getElem_cons_succ, List.length_cons]
        rwa [show w.length + 1 - 1 - (i + 1) = w.length - 1 - i by omega]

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

/-- **The seed-neighbour lanes are vacant for the residue's words**: an edge
into a seed neighbour whose word is the residue word when it leaves the seed
places no template cell on a seed cell. -/
def SeedLanesVacantOn (n C : ℕ) (Tm : List Bool → List (Position 3 × Tile3 SL))
    (U : System 3 SL) (ws : Side → List Bool) (y₀ : Macro) : Prop :=
  ∀ (e : Edge) (v : List Bool), v.length = C + 2 → (e.1 = y₀ → v = ws e.2) →
    ∀ m ∈ Tm v,
      (∃ B ∈ seedBoxes n, B.K ≠ (0, 0, 0) ∧
        slice.embed (destination e) = slice.embed y₀ + vec B.K) →
      U.seedState.1 (laneCell n e m.1) = none

/-- The inverse quarter turn. -/
def rotInv : Side → Pt → Pt
  | 0, p => p
  | 1, p => (-p.2.1, p.1, p.2.2)
  | 2, p => (-p.1, -p.2.1, p.2.2)
  | 3, p => (p.2.1, -p.1, p.2.2)

theorem rotSide_rotInv (s : Side) (p : Pt) : rotSide s (rotInv s p) = p := by
  obtain ⟨x, y, z⟩ := p
  fin_cases s <;> simp [rotSide, rotInv]

/-! ## 5. The consumer: `SeedNeighbourLanesOpen` -/

end Tile.Section4.Round3.R5SeedLaneVacant

#print axioms Tile.Section4.Round3.R5SeedLaneVacant.odd_colOK
#print axioms Tile.Section4.Round3.R5SeedLaneVacant.odd_geoOf_bit
#print axioms Tile.Section4.Round3.R5SeedLaneVacant.odd_colOK_swapped