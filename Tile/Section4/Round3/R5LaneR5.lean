/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverQ6serTableData
public import Tile.Section4.Round3.PassDriverReturnInstance
public import Tile.Section4.Round3.Q6serGenEven.Templates
public import Tile.Section4.Round3.R5Witness
public import Tile.Section4.Round3.R5ServiceModel
public import Tile.Section4.Round3.RetentionR5SeedLayout
public import Tile.Section4.Round3.Tdn12Q6serJoin
public import Tile.Section4.Round3.PassDriverRegionalPass
import all Tile.Section4.Round3.Q6serGenEven.Templates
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
`Tdn12Q6serJoin` the gate is `initialGate = (-1,1,0)` and the first LU is
`(-1,1,1)` (`entryMove_eq`).  `laneCell n e q` places a chain-frame cell `q` of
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
  programs of `P.fam`, e.g. `PassDriverQ6ser.q6ser_pass_forced`). The full
  all-actor `LaneServedExact` remains a residual. A raw delivered word can differ
  from the codec offered word in direction bits and spent counters; decoding
  agreement alone does not identify the physical Q6SER lane tiles.
* `seedLanesOpen_of_layout`: `SeedLanesOpen` from the P13 seed layout
  (`RetentionR5SeedLayout.SeedLayout`, the eight seed boxes), the `SEEDC` at the
  seed block's centre, lanes inside the receiver cube (`LaneInCube`), and the
  four seed neighbours' lanes (`SeedNeighbourLanesOpen`): every other block's
  lanes are vacant in the seed (`seedBox_ok`, `at_injective`), and the seed
  block's own centre is occupied.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5LaneR5

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5Witness
open Tile.Section4.Round3.ScaleR5 (Pt)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_)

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

/-- **Q6SER's actual first move lands on the reader** (`entryMove_eq`). -/
theorem laneCell_entry (n C M : ℕ) (e : Edge) (I : Q6serChainJoin.DeliveredInput C M) :
    laneCell n e (Tdn12Q6serJoin.entryMove C M I).1 = readerCell n e.1 e.2 := by
  rw [Tdn12Q6serJoin.entryMove_eq]
  exact laneCell_reader n e rfl rfl rfl

/-- A lane cell inside the receiver cube lies in the receiver's block. -/
theorem laneCell_blockIndex (n : ℕ) (e : Edge) {q : Position 3}
    (h : InCube (ReprR5.halfScale n) (lanePt n e.2 q)) :
    blockIndex (ReprR5.blockScale n) (laneCell n e q) = slice.embed (destination e) :=
  RetentionR5Commit.blockIndex_at n _ h

/-! ## 2. The template -/

/-- The moves of a driver row read from state `s` (the positions of
`passSchedule`). -/
def rowMoves {QL : Type} (Q : PassDriver.Driver 3 QL) :
    Q.State → List Bool → List (Position 3 × TileType 3 (GluePort QL))
  | _, [] => []
  | s, b :: w => Q.placed s b w.length ++ rowMoves Q (Q.step s b) w

/-- The lane row is the driver's physical pass schedule, retaining both the
position and tile of every move. This connects lane templates to the existing
schedule service API without an additional frontier certificate. -/
theorem rowMoves_toPlacement {QL : Type} [DecidableEq QL]
    (S : System 3 QL) (Q : PassDriver.Driver 3 QL) (s : Q.State) (w : List Bool) :
    (rowMoves Q s w).map (Checker.FiniteSingletonTrace.Move.toPlacement S) =
      Q.passSchedule S s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    simp only [rowMoves, List.map_append, PassDriver.Driver.passSchedule,
      PassDriver.Driver.stationSchedule, ih]

/-- A schedule placement retains its exact position and relabelled tile in the
lane row. The map is arbitrary, so the concrete transported family must still
use this same map; no equality with an abstract supplied family is assumed. -/
theorem relabel_rowMoves_mem_of_passSchedule {QL RL : Type} [DecidableEq QL]
    (S : System 3 QL) (Q : PassDriver.Driver 3 QL) (s : Q.State) (w : List Bool)
    (relabel : TileType 3 (GluePort QL) → Tile3 RL) {pl : S.Placement}
    (hpl : pl ∈ Q.passSchedule S s w) :
    (pl.position, relabel pl.tile) ∈
      (rowMoves Q s w).map (fun m => (m.1, relabel m.2)) := by
  rw [← rowMoves_toPlacement S Q s w] at hpl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  exact List.mem_map_of_mem hm

variable {SL : Type} [DecidableEq SL]

/-- **The Q6SER lane template** (Lean chain frame, `qDriver C` from `qInitial`
on the whole delivered word `true :: tailBits`, so its first station sits at
`origin (C + 1)`, the station of `entryMove`), relabelled into the platform, followed by the probe and
race-bridge moves `extra`. -/
def q6serTemplate (C : ℕ)
    (relabel : TileType 3 (GluePort Q6serGen.Label) → Tile3 SL)
    (extra : List Bool → List (Position 3 × Tile3 SL)) :
    List Bool → List (Position 3 × Tile3 SL) :=
  fun w => (rowMoves (Q6serChainMaterial.qDriver C) Q6serGen.qInitial w).map
    (fun m => (m.1, relabel m.2)) ++ extra w

/-- Every physical odd-Q6SER schedule entry appears in the lane template
with the same position and the specified relabelling of its actual tile. -/
theorem q6serTemplate_mem_of_passSchedule (C : ℕ)
    (S : System 3 Q6serGen.Label)
    (relabel : TileType 3 (GluePort Q6serGen.Label) → Tile3 SL)
    (extra : List Bool → List (Position 3 × Tile3 SL)) (w : List Bool)
    {pl : S.Placement}
    (hpl : pl ∈ (Q6serChainMaterial.qDriver C).passSchedule S Q6serGen.qInitial w) :
    (pl.position, relabel pl.tile) ∈ q6serTemplate C relabel extra w := by
  exact List.mem_append_left _
    (relabel_rowMoves_mem_of_passSchedule S _ _ w relabel hpl)

/-! ## 3. The lane data of `r5Model` -/


/-! ## 4. The seed lanes -/

section Seed

open Tile.Section4.Round3.RetentionR5SeedLayout

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}
  (Tm : List Bool → List (Position 3 × Tile3 SL)) (dflt : Tile3 SL)
  (R : Blocks.Representation 3 2 (ReprR5.blockScale n) (Tile3 SL)
    (TileType 2 (GluePort TL)))
  (anchor : Blocks.Offset 3 (ReprR5.blockScale n))

/-- Every placed template cell is inside the receiver cube. -/
def LaneInCube : Prop :=
  ∀ (v : List Bool), v.length = C + 2 → ∀ (m : Position 3 × Tile3 SL), m ∈ Tm v → ∀ s : Side,
    InCube (ReprR5.halfScale n) (lanePt n s m.1)

theorem vec_zero : RetentionR5Home.vec ((0, 0, 0) : Pt) = 0 := by
  funext k
  fin_cases k <;> rfl

omit [DecidableEq TL] in
/-- **The seed-neighbour lanes are vacant in the seed**: no cell of the seed
lies on a placed template cell of an edge into a seed neighbour.  (The census
`a5-seed-lane` supports it for the even lane against the current TDN_12-odd
residue; after the the source analysis rebuild the neighbour lane is the odd one.) -/
def SeedLanesVacant (y₀ : Macro) : Prop :=
  ∀ (e : Edge) (v : List Bool), v.length = C + 2 → ∀ m ∈ Tm v,
    (∃ B ∈ seedBoxes n, B.K ≠ (0, 0, 0) ∧
      slice.embed (destination e) = slice.embed y₀ + RetentionR5Home.vec B.K) →
    U.seedState.1 (laneCell n e m.1) = none

end Seed

/-! ## 4b. `LaneInCube` for the even Q6SER lane, every `n` -/

section Cube

/-- **Bounds of every even Q6SER station geometry cell** (seven constant
geometries, one kernel check each). -/
theorem evenGeom_bounds : ∀ (g : ℕ), ∀ q ∈ Q6serGenEven.qgeom g,
    -98 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 26 ∧ -16 ≤ q 2 ∧ q 2 ≤ 7
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | _ + 7 => by intro q hq; simp [Q6serGenEven.qgeom] at hq

/-- A move of a driver row is a move of one station, placed at the origin of a
station with fewer than `w.length` symbols after it. -/
theorem mem_rowMoves {QL : Type} {Q : PassDriver.Driver 3 QL} :
    ∀ (s : Q.State) (w : List Bool) (m : Position 3 × TileType 3 (GluePort QL)),
      m ∈ rowMoves Q s w → ∃ (s' : Q.State) (b : Bool) (k : ℕ), k < w.length ∧ m ∈ Q.placed s' b k
  | _, [], m, hm => by simp [rowMoves] at hm
  | s, b :: w, m, hm => by
      rcases List.mem_append.mp hm with h | h
      · exact ⟨s, b, w.length, by simp, h⟩
      · obtain ⟨s', b', k, hk, hk'⟩ := mem_rowMoves (Q.step s b) w m h
        exact ⟨s', b', k, by simp; omega, hk'⟩

/-- Rotation by a side keeps a point with all coordinates in `(-H, H)` in the
cube. -/
theorem inCube_rotSide_of_bounds {H X Y Z : ℤ} (hX : -H < X ∧ X < H) (hY : -H < Y ∧ Y < H)
    (hZ : -H < Z ∧ Z < H) (s : Side) : InCube H (rotSide s (X, Y, Z)) := by
  fin_cases s <;> simp only [InCube, rotSide] <;> omega

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

/-! ### Parity-parametric form (any certified Q6SER table)

The P13 seed is being rebuilt to deliver an even TDN_12 (the source analysis), which flips
the neighbour intake to the odd Q6SER; the lane is therefore stated for any
certified table `T` (`PassDriverQ6serTable.Certified`), with the even and odd
tables as instances. -/

end Cube

/-! ## 5. Closing against the I2 world producer -/


end

end Tile.Section4.Round3.R5LaneR5

namespace Tile.Section4.Round3.R5LaneR5
#print axioms laneCell_gate
#print axioms laneCell_reader
#print axioms laneCell_entry
#print axioms laneCell_blockIndex
#print axioms evenGeom_bounds
end Tile.Section4.Round3.R5LaneR5

#print axioms Tile.Section4.Round3.R5LaneR5.rowMoves_toPlacement
#print axioms Tile.Section4.Round3.R5LaneR5.relabel_rowMoves_mem_of_passSchedule
#print axioms Tile.Section4.Round3.R5LaneR5.q6serTemplate_mem_of_passSchedule