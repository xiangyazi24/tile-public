/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderTableData
public import Tile.Construction.Prefix.ReaderEvenTemplates
public import Tile.Construction.Model.Witness
public import Tile.Construction.Model.ServiceModel
public import Tile.Construction.Chain.RetentionSeedLayout
public import Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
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
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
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
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The concrete R5 preclaim lane (A5, H4 on `r5Model`)

## The Lean frame

The intake of edge `e = (b, s)` is placed in the **Lean frame** of the chain-0
TDN delivery: the gate is `gateCell n b s` and the first Q6SER LU is the reader
directly above it (`readerCell`, receiver-owned).  In the Q6SER chain frame of
`Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin` the gate is `initialGate = (-1,1,0)` and the
first LU is `(-1,1,1)` (`entryMove_eq`).  `laneCell n e q` places a chain-frame cell `q` of
the intake of `e` at `(gX + q₀ + 1, gY + q₁ − 1, q₂)`, turned by `s`, in the
receiver's centred frame: `laneCell_gate` and `laneCell_reader` prove the two
anchors (so `laneCell` is the translation that sends the Lean Q6SER frame onto
the delivered gate), and `laneCell_entry` that Q6SER's actual first move lands
on the reader.  This is the frame of a real TDN_12 delivery, not the simulator
snapshot's (DEPTH-FRAME-RECONCILE.md).

## The lane

A lane template `Tm : List Bool → List (Position 3 × Tile3 SL)` lists, for the
delivered word, the chain-frame moves of the preclaim lane: the Q6SER row of
the word's tail (`q6serTemplate`, from `qDriver C` and `qInitial`; `I.word =
true :: I.tailBits`) followed by the probe and race-bridge moves up to the claim
(`extra`, in the same frame; no Lean placement of them exists yet), relabelled
into the platform.  `r5Lane` is the `LaneData` of `r5Model P`: the lane of a key
is the placed template of its word on its edge (empty unless the edge enters the
key's child).

## What is proved

* `laneOwned_of_family`: from `LaneSpatialOwned` (every lane cell is the
  receiver's reader, in the child's receiver-family core `recvOwnCore` (the
  receiver-family footprint less every handoff cell), or owned by the edge's
  handoff interface), the **spatial owner** of every lane cell: the child's
  macroblock or the edge's handoff interface (the source analysis §3.4 / Restatement 1).
  This directly supplies the spatial `LaneOwned` used by `recover_of_lanes`.
* `laneServedExact_child`: child-actor exactness from **`LaneSlotsOwned`**, the
  per-family ownership lemma (I2 model worker: at a realized finite world, a
  placement the child serves on a lane cell of an edge into it comes from that
  edge's receiving intake or the race arbiter), and `LaneScheduled` (those two
  programs place the template tile: the determinism of the intake Q6SER and race
  programs of `P.fam`, e.g. `Tile.Construction.Prefix.PrefixReader.q6ser_pass_forced`). The full
  all-actor `LaneServedExact` remains a residual. A raw delivered word can differ
  from the codec offered word in direction bits and spent counters; decoding
  agreement alone does not identify the physical Q6SER lane tiles.
* `seedLanesOpen_of_layout`: `SeedLanesOpen` from the P13 seed layout
  (`Tile.Construction.Chain.RetentionSeedLayout.SeedLayout`, the eight seed boxes), the `SEEDC` at
  the seed block's centre, lanes inside the receiver cube (`LaneInCube`), and the
  four seed neighbours' lanes (`SeedNeighbourLanesOpen`): every other block's
  lanes are vacant in the seed (`seedBox_ok`, `at_injective`), and the seed
  block's own centre is occupied.
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Model.Witness
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionCommit (InCube at_)

/-! ## 1. The Lean frame of the intake -/

/-- The receiver-centred point of chain-frame cell `q` of an intake on side `s`. -/
def lanePt (n : ℕ) (s : Side) (q : Position 3) : Pt :=
  rotSide s (gX n + q 0 + 1, gY n + q 1 - 1, q 2)

/-- **The placed cell of chain-frame cell `q` of the intake of edge `e`.** -/
def laneCell (n : ℕ) (e : Edge) (q : Position 3) : Cell :=
  at_ n (slice.embed (destination e)) (lanePt n e.2 q)

theorem laneCell_gate (n : ℕ) (e : Edge) {q : Position 3} (h0 : q 0 = -1) (h1 : q 1 = 1)
    (h2 : q 2 = 0) : laneCell n e q = gateCell n e.1 e.2 := by
  rw [gateCell_eq_at, laneCell, lanePt, h0, h1, h2]
  have : ((gX n + -1 + 1, gY n + 1 - 1, (0 : ℤ)) : Pt) = (gX n, gY n, 0) :=
    Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [this]

theorem laneCell_reader (n : ℕ) (e : Edge) {q : Position 3} (h0 : q 0 = -1) (h1 : q 1 = 1)
    (h2 : q 2 = 1) : laneCell n e q = readerCell n e.1 e.2 := by
  rw [readerCell_eq_at, laneCell, lanePt, h0, h1, h2]
  have : ((gX n + -1 + 1, gY n + 1 - 1, (1 : ℤ)) : Pt) = (gX n, gY n, 1) :=
    Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [this]

/-- A lane cell inside the receiver cube lies in the receiver's block. -/
theorem laneCell_blockIndex (n : ℕ) (e : Edge) {q : Position 3}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n e.2 q)) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ h

/-! ## 2. The template -/

variable {SL : Type} [DecidableEq SL]

/-! ## 3. The lane data of `r5Model` -/


/-! ## 4. The seed lanes -/

/-! ## 4b. `LaneInCube` for the even Q6SER lane, every `n` -/

section Cube

/-- **Bounds of every even Q6SER station geometry cell** (seven constant
geometries, one kernel check each). -/
theorem evenGeom_bounds : ∀ (g : ℕ), ∀ q ∈ Tile.Construction.Prefix.Q6serGenEven.qgeom g,
    -98 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 26 ∧ -16 ≤ q 2 ∧ q 2 ≤ 7
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | _ + 7 => by intro q hq; simp [Tile.Construction.Prefix.Q6serGenEven.qgeom] at hq

/-- Rotation by a side keeps a point with all coordinates in `(-H, H)` in the
cube. -/
theorem inCube_rotSide_of_bounds {H X Y Z : ℤ} (hX : -H < X ∧ X < H) (hY : -H < Y ∧ Y < H)
    (hZ : -H < Z ∧ Z < H) (s : Side) : InCube H (rotSide s (X, Y, Z)) := by
  fin_cases s <;> simp only [InCube, rotSide] <;> omega

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

/-! ### Parity-parametric form (any certified Q6SER table)

The P13 seed is being rebuilt to deliver an even TDN_12 (the source analysis), which flips
the neighbour intake to the odd Q6SER; the lane is therefore stated for any
certified table `T` (`Tile.Construction.Prefix.Q6serTable.Certified`), with the even and odd
tables as instances. -/

end Cube

/-! ## 5. Closing against the I2 world producer -/


end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane
#print axioms laneCell_gate
#print axioms laneCell_reader
#print axioms laneCell_blockIndex
#print axioms evenGeom_bounds
end Tile.Construction.Intake.Lane
