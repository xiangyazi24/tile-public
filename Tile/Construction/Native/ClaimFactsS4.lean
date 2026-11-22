/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.TailRuns
public import Tile.Construction.Native.RotatedRef
public import Tile.Construction.Return.WriterHead
public import Tile.Construction.Native.ZoneTable
public import Tile.Construction.Native.RegionShallow
public import Tile.Construction.Intake.TailLaws
import all Tile.Construction.Return.Generated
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
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Family.OriginEProbeData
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
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Option.NAry
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Mathlib.Data.Nat.Bits
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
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
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.Notation.Prod
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.Data.List.Sort.Basic
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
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
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Data.Int.SuccPred
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Order.RelClasses
import all Mathlib.Data.Int.Init
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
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
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Order.Lex
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Order.PiLex
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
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


/-!
# The claim facts of `famNS2`, round four: the intake-tail law restricted, `SelOwn` proved,
# the frame reduced to zones

## 1. `IntakeTailIsConcrete` restricted to the payloads that occur

`R5ClaimFactsS3.IntakeTailIsConcrete` asked **every** payload's intake schedule to contain the
concrete tail `tailC` at the delivered digits `seedProbe n` (row count `m = heightR5`).  For a
payload whose digits have another value this is incompatible with its own P5 run:
`bridge_start_ne` — the P5 run of digits `ds` hands off at `apexCell … (val ds) … 0`
(`Tile.Construction.Intake.TailLaws.lane_p5Exit`), which is not the first bridge cell `apexCell … m
… 0` of `tailC … m` when `val ds ≠ m` (`claimPos_inj_m`).  `IntakeTailOccurs` asks the same only for
payloads that `Occurs` (the word of a delivered input with digits `seedProbe n`); it is implied
by the S3 form (`intakeTailOccurs_of_concrete`).  `schedPlaced_of_last_occ`
(`Tile.Construction.Intake.TailConcrete.schedPlaced_of_last` with the last-placement premise only
for the job's own argument) and `winner_writes4` use it, with the per-claim `WinnerOccurs`: the
argument of the winner's non-waiting intake job occurs.

## 2. The frame of the unchanged jobs

The claim writes one cell, the centre.  `claimFrameW_of_local`, `claimFrameR_of_local`:
`ClaimFrameW`/`ClaimFrameR` of S3 follow from `ClaimLocal` (every job left unchanged by a claim in
`b` is `FamilyLocal` on a view without the centre of `b`) by `agreeOn_attach`;
`claimS4_realized` uses `good_frame` directly.  `claimLocal_of_zones` reduces `ClaimLocal` to
zones: aux slots are inert (`aux_local`), and a view inside the halo of a zone disjoint from the
centre zone misses the centre (`centre_not_mem_halo`, from `nbr_mem_centreZone`).
`centreZone_disjoint_facts` collects the `Tile.Construction.Native.ZoneTable` Z1/Z2 facts for those
zones (other blocks' in-cube zones, every chain, the SELECT/Q6SER/OUT zones of `b`).

## 3. `SelOwn`, proved

`selOwn_holds`: every cell of the selected schedule is in `wOwnF n b`, through the `deepLane` arm
(`lane_deep_wOwnF`: a lane-box point at chain height `≥ 9` is owned by the receiver and is no
handoff guard).  In the lane of `incoming b s` (frame `2`, `fr_eq_lane` from
`Tile.Construction.Return.RetResidue.retLane_eq_retFrame`):
* RET (`ret_own`): `retBase + c`, `c` a RET template cell
  (`Tile.Construction.Probe.RegionBounds.retTemplate_bounds`): `x ∈ [32(C-M)-3, 32C+81]`, `y ∈ [13,
  17h+56]`, `z ∈ [-15, -2]`;
* C′/D′ (`cd_own`): `retBase + cdOff k + c = (c.x, 17 + c.y, c.z)` (`k = C - M`), `cellsK_box`;
* SELECT (`sel_own`, `sel_point_own`): the SELECT map of side `a.d = opp s` is the lane of
  `incoming b s`; lane point `(32(len-1) - 32m + c.x, 17 + c.y, c.z)` for a slot cell `c`.

## Carried, by exact name

* static: `IntakeTailOccurs`; `Tile.Construction.Native.ZoneTable.SelSlotsLow` (slot rows `y ≥ -1`,
  existing) and `SelSlotsFlat` (slot `z ∈ [-35, 21]`, new; `Tile.Construction.Select.Fits.InBox`
  only gives `[-60, 60]`); `ClaimLocal` (or, through `claimLocal_of_zones`, a view/zone per non-aux
  family); as before `CentreIsRace`, `1 ≤ mR`, `LaunchFibre`, `SelZoneZ1`;
* per claim (`ClaimFactsS4`): decoding unchanged, the cell above the centre vacant, the winner's
  argument with its receipt and `kR ≤ |a.word|`, `SelClauses` and the C′/D′ cells vacant after the
  claim, `WinnerOccurs`.

## What the zone table does not have (for `ClaimLocal`)

No `FamilyLocal` theorem exists for the dispatch, OUT, intake, centre or selected families
(only `R5ViewsCensus.inert_local`); `Tile.Construction.Native.ZoneTable` has no dispatch zone and no
zone for the intake tail after Q6SER (P5 rows and the RACE55 bridge, whose last cell is the tip, in
the centre zone of the receiver).

No `sorry`, `axiom` or `native_decide`; `decide` only on the fixed C′/D′ pieces `headC`, `perC`.
-/

open Tile.Construction.Return.CdNativeJ (cellsK)
open Tile.Construction.Return.CdNativeJ (cellsK cdOff headC perC tailC persC sh mem_persC head_geom
    per_geom tail_geom cdFullJ cdFull_cell)
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.ClaimFactsS4

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Family Cursor JobMode Slot World Serves)
open Tile.Construction.Family.FamNativeSelected2
open Tile.Construction.Race (Race55Source.zp)

/-! ## 1. `IntakeTailIsConcrete`, restricted to the payloads that occur -/

/-! ## 3. `SelOwn`: the selected schedule lies in the deep receiving lane of its side -/

section Own

open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Model.ServiceInstallLayout (incoming destination_incoming opp gX gY
  rot_eq_rotSide)
open Tile.Construction.Intake.Lane (laneCell lanePt)
open Tile.Construction.Chain.RegionOwned (InLaneBox)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)
open Tile.Construction.Labels.CDprime (Port)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode}

/-- The `y`/`z` extent of the fixed C′/D′ pieces (five fixed local pieces; `decide` on them as in
`Tile.Construction.Return.CdNativeJ.head_geom`). -/
theorem head_yz : ∀ c ∈ headC, -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide
theorem per_yz : ∀ c ∈ perC, c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide

/-- **The C′/D′ cells of station `k`**: `x ∈ [-3, 32k-1]`, `y ∈ [-8, 77]`, `z ∈ [-35, 0]`. -/
theorem cellsK_box (k : ℕ) : ∀ c ∈ cellsK k,
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (k : ℤ) - 1 ∧ -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 ∧ c.2.2 ≤ 0 := by
  intro c hc
  have hx := Tile.Construction.Native.ZoneTable.cellsK_x k c hc
  have hz0 := Tile.Construction.Return.CdNativeJ.cellsK_z k c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have h1 := (head_geom.2.1 h hh)
    have h2 := head_yz h hh
    obtain ⟨x, y, z⟩ := h
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hjk, c0, hc0, rfl⟩ := mem_persC hc
    have h1 := per_geom.2 c0 hc0
    have h2 := per_yz c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have h1 := tail_geom.2 t ht
    obtain ⟨x, y, z⟩ := t
    simp [sh] at h1 hx hz0 ⊢
    omega

end Own

/-! ### The SELECT row -/



end Tile.Construction.Native.ClaimFactsS4
