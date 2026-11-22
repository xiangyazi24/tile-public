/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.RegionOwned
public import Tile.Construction.Intake.LaneExtra
public import Tile.Construction.Probe.RegionBounds
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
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
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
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
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Abs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The shallow part of the region P7 reads (chain height `y ≤ 8`)

At chain height `y ≤ 8` (receiver depth `≤ 122`) the sender's TDN_12 landing
and the intake share the receiver's band.  Against the delivery footprints of
`Tile.Construction.Model.ServiceSeam` (the real TDN_12 landing `landCells`, even parity, which hands
off to the odd Q6SER), for every word of the row length `C + 2`:

* **Q6SER cells** (`q6_mem_intake`: every odd Q6SER schedule cell is an intake
  cell of its word) meet a landing cell only at a read guard
  (`q6_land_guard`, from `land_intake_guard`); the guards are the handoff's
  (the source analysis, `SpatialOwner.handoff`).
* **Chain cells** (the working reset `P`, `Q6RET`, `Q6SEAL`: `chainIdx`) meet no
  landing cell at all (`chain_not_land`, finite check `chainTdnOK` over the
  chain templates and the TDN piece templates with the slot constraints), no
  read guard (`chain_not_guard`) and no gate/reader cell (`chain_not_port`).
* **`drpStop`** is a landing cell of every delivery (`drpStop_mem_land`: the
  TDN_12 head marker `(-1,25,-3)` at slot `|w|`), not a guard
  (`drpStop_not_guard`): the sender's.

So the static owner assignment `laneOwner` (guard → handoff of `e`, landing →
sender `e.1`, otherwise the destination) gives every cell the intake writes a
destination or handoff owner (`q6_owner`, `chain_owner`), and `drpStop` the
sender (`drpStop_owner`).  The guard part is stated against the
`SpatialOwner` interface only (`carve`: the handoff block of `e` owns the
guards), independent of how stage 2 realises it.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.RegionShallow

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Tile3 SpatialOwner Model)
open Tile.Construction.Model.ServiceInstallLayout (destination)
open Tile.Construction.Passes.Tdn.KSep (Kind kinds kCells slotOK mem_kinds)
open Tile.Construction.Passes.Tdn.KPass (cAt consumerBase slot)
open Tile.Construction.Model.ServiceSeam (recvCell recvCell_injective
  guardCells cAt_consumer_coords cp_coords qGeo geo_odd isGuard)
open Tile.Construction.Probe.ScheduleIdx (chainIdx IdxEntry)
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Intake.LaneExtra (keyPos mem_chainRouteIdx mtail_parts qtail_parts
  wtail_parts)

/-! ## 1. Chain cells against the TDN landing -/

/-- The chain piece kinds. -/
def allK : List CKind := [.P, .F, .M, .HE, .Q, .TC, .W, .HS, .X]

theorem mem_allK (K : CKind) : K ∈ allK := by cases K <;> simp [allK]

/-- A chain template cell and a TDN template cell at the same consumer-frame
height and depth, with `x` congruent mod `32`. -/
def tdnMatch (t : ℤ × ℤ × ℤ × ℕ) (c : Tile.Construction.Passes.Tdn.TDNPieceGenerated.Cell) : Bool :=
  decide (t.2.1 = c.2.1 - 17 ∧ t.2.2.1 = c.2.2 + 7 ∧ (t.1 - c.1) % 32 = 0)

/-- `tdnMatch` on a chain cell (the stock row of the entry is not read). -/
def tdnMatchCell (u : Tile.Construction.Chain.Chain.Cell)
    (c : Tile.Construction.Passes.Tdn.TDNPieceGenerated.Cell) : Bool :=
  decide (u.2.1 = c.2.1 - 17 ∧ u.2.2 = c.2.2 + 7 ∧ (u.1 - c.1) % 32 = 0)

theorem tdnMatch_cell (t : ℤ × ℤ × ℤ × ℕ)
    (c : Tile.Construction.Passes.Tdn.TDNPieceGenerated.Cell) :
    tdnMatch t c = tdnMatchCell (Tile.Construction.Chain.Chain.Entry.cell t) c := rfl

/-! ## 2. Q6SER cells against the TDN landing -/

/-! ### Same-parity odd landing: a local table mismatch

The opposite-parity hypothesis in `land_intake_guard` matters. The odd TDN
station has a cell meeting odd Q6SER geometry 0 outside either read guard.
This witnesses the failure of the proposed parity-independent template check;
it does not assert that both entries occur in one reachable delivered-word run.
-/

/-! ## 3. `drpStop` -/

/-! ## 4. The static owner assignment (SpatialOwner interface) -/

/-! ## 5. Lane-box bounds for the initial vacancies and the RET cells -/

section Boxes

open Tile.Construction.Probe.Word (val probeWord rowWord)
open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial (initialVacNeed)
open Tile.Construction.Chain.RegionOwned (InLaneBox)

/-- The odd Q6SER geometries lie in `x ∈ [-98, 31]`, `y ∈ [-1, 25]`, `z ∈ [-18, 7]`. -/
def qGeoBoxOK : Bool :=
  (List.range 7).all fun g => (qGeo true g).all fun q =>
    decide (-98 ≤ q.1 ∧ q.1 ≤ 31 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 25 ∧ -18 ≤ q.2.2 ∧ q.2.2 ≤ 7)

theorem qGeoBoxOK_true : qGeoBoxOK = true := by decide +kernel

end Boxes

end Tile.Construction.Native.RegionShallow

#print axioms Tile.Construction.Native.RegionShallow.qGeoBoxOK_true
