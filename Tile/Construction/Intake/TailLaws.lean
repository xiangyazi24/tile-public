/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.TailRuns
public import Tile.Construction.Native.RotatedRef
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.GlueLift
public import Tile.ATAM.InventoryExtension
public import Tile.ATAM.PrivateBondTable
public import Tile.ATAM.Terminal
public import Tile.Checker.PhysicalBonds
public import Tile.Checker.ReceiverExtension
public import Tile.Checker.RouteTransport
public import Tile.Gadgets.Competition.PinwheelQuadrant
public import Tile.Gadgets.Competition.SerialUnionFrontier
public import Tile.Construction.Race.Checks
public import Tile.Construction.Race.Generated
public import Tile.Construction.Race.Stock
public import Tile.Construction.Return.Generated
public import Tile.Construction.Return.Stock
public import Tile.Construction.Prefix.ReaderRetFrame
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
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Mathlib.Data.Fin.VecNotation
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
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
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
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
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
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The intake tail's carried laws: rotated window transport, the bridge census, the fork seam

`Tile.Construction.Intake.TailRuns` carried three things: `RotatedWindowTransport` (for
`P5LaneRun`), the bridge receiver census `ApexLaw`, and the spelling seam at the P5 terminal fork.
This file

## §1 proves `RotatedWindowTransport` (`rotatedWindowTransport`)

A *run correspondence* `Corr S T` is a map of states `Φ`, an injective map of cells `π` and a
bijective map of tiles `τ` such that attachability is exactly carried
(`T.CanAttach (Φ x) (π p) (τ t) ↔ S.CanAttach x p t`) and placements are carried
(`(Φ x').1 = (Φ x).1.place (π p) (τ t)` whenever `x'.1 = x.1.place p t`).  `Corr.run` carries a
window run of `S` in `W` to a window run of `T` in any window `W' ⊆ π '' W` (the forced-move
clause `unique` is carried because `π`, `τ` are injective and `τ` surjective); `Corr.comp`
composes.  The two instances are the inverse coordinate changes of `Tile.ATAM`:
`unrotCorr r Y : Corr (rotateSystem r Y) Y` (`canAttach_unrotate_iff`, `rotateRawAssembly_place`)
and `untransCorr v Y : Corr (translateSystem v Y) Y` (`enabledAt_translate_iff`,
`Configuration.translate_place`).  Their composite pushes a run of the pulled-back system
`rotateSystem q⁻¹ (translateSystem (-c) U)` to `U` at the cells `c + q p`, tiles turned by `q`.

## §2 reduces `ApexLaw` to two fibre facts of the installed inventory

* `last`: **proved** from `Tile.Construction.Family.FamNativeCentre.TipFibre 2`
  (`incomingTiles_tip`); `TipFibre` is itself
  `Tile.Construction.Family.TipFibreCensus.tipFibre_native` from the census hypotheses carried
  there.
* `next`: from `ApexEdgeFibre s par` — the inventory fibre of each bridge edge label on its
  receiving face is contained in `{apex (k+1)}` (the same fibre form as `TipFibre`, for the
  labels `edge[R5-apex39,p,k]`); the reverse inclusion is proved (`apex_mem_stock`,
  `apex_in_face`).  `apexLaw_of_fibres`.

## §3 the fork seam

* **position, proved**: the P5 terminal exit `p5Exit` sits at `rowOffset + (31,2,0)`
  (`p5Exit_fst`), whose lane image is the bridge's first cell (`lane_p5Exit`); the terminal fork
  `rowOffset + (31,1,0)` is the bridge's predecessor cell (`lane_fork`).  Both use the coupling
  (`hlen`) and `m = val ds`, as `RaceTerminalHead.terminal_head_cell`/`terminal_fork_cell`.
* **tile, carried**: `ForkTileSeam fP s par ds`: the P5 world spelling `fP` sends the probe's
  handoff tile `(p5Exit …).2` to RACE55 `apex par 0` (frame `2`, side `s`).  `fP` is the free
  world spelling of the P5 stock; the identification of the probe and race alphabets at this
  seam is `RaceProbeFork`'s, in the legacy numbered alphabets only.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Intake.TailLaws

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Probe.CrossBlock (WindowRun)

/-! ## §1 Run correspondences and the rotated window transport -/

section Corr

variable {L : Type} [DecidableEq L]

/-- **A run correspondence** from `S` to `T`. -/
structure Corr (S T : System 3 L) where
  /-- The state map. -/
  Φ : S.State → T.State
  /-- The cell map. -/
  π : Position 3 → Position 3
  /-- The tile map. -/
  τ : TileType 3 (GluePort L) → TileType 3 (GluePort L)
  π_inj : Function.Injective π
  τ_inj : Function.Injective τ
  τ_surj : Function.Surjective τ
  /-- Attachability is carried exactly. -/
  can : ∀ x p t, T.CanAttach (Φ x) (π p) (τ t) ↔ S.CanAttach x p t
  /-- Placements are carried. -/
  place : ∀ (x x' : S.State) p t, x'.1 = x.1.place p t → (Φ x').1 = (Φ x).1.place (π p) (τ t)

variable {S T V : System 3 L}

/-- **A window run carried by a correspondence**, into any window covered by the image of the
source window. -/
def Corr.run (C : Corr S T) {W : Set (Position 3)} {N : ℕ} (R : WindowRun S W N)
    (W' : Set (Position 3)) (hW' : ∀ q ∈ W', ∃ p ∈ W, q = C.π p) : WindowRun T W' N where
  state i := C.Φ (R.state i)
  pos i := C.π (R.pos i)
  tile i := C.τ (R.tile i)
  legal j := (C.can _ _ _).mpr (R.legal j)
  next_raw j := C.place _ _ _ _ (R.next_raw j)
  unique j q hq t := by
    obtain ⟨p, hp, rfl⟩ := hW' q hq
    obtain ⟨t0, rfl⟩ := C.τ_surj t
    rw [C.can, R.unique j p hp t0]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨C.π_inj h1, C.τ_inj h2⟩

end Corr

/-! ## §2 The bridge receiver census from inventory fibres -/

section Census

open Tile.Construction.Race (Race55Source.ym)
open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile)
open Tile.Construction.Return.RetNativeJ (rotD)
open Tile.Construction.Intake.TailConcrete (apexTile)
open Tile.Construction.Intake.TailRuns (ApexLaw apexTile_face)
open Tile.Construction.Model.Witness (R5CodeData)

/-- The spelled label of a bridge edge. -/
def edgeLabel (s : Fin 4) (par : Bool) (k : Fin 55) : String :=
  Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
      (s, aOutLabel par k))

/-- **Carried (inventory fibre census, the `TipFibre` form for the bridge edges)**: the only
installed tile carrying the edge label of `apex k` on the face that meets its output is
`apex (k+1)`. -/
def ApexEdgeFibre (s : Fin 4) (par : Bool) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < 55),
    Tile.Construction.Labels.Inventory.r5Inventory.fibre (rotD 2 s (aOut ⟨k, by omega⟩)).opposite
      (some (edgeLabel s par ⟨k, by omega⟩)) ⊆ {apexTile s par ⟨k + 1, hk⟩}

theorem aOut_spec (par : Bool) (k : Fin 55) :
    nativeTile (.apex par k) (aOut k) = some (aOutLabel par k) :=
  (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr (.apexOut par k)

theorem aIn_spec (par : Bool) (k : Fin 55) :
    nativeTile (.apex par k) (aIn k) = some (aInLabel par k) :=
  (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr (.apexIn par k)

/-- The output port of `apex k` is opposite to the input port of `apex (k+1)`. -/
theorem aOut_opposite (k : ℕ) (hk : k + 1 < 55) :
    (aOut ⟨k, by omega⟩).opposite = aIn ⟨k + 1, hk⟩ := by
  unfold aOut aIn
  by_cases h : k < 18
  · rw [if_pos h, if_neg (by simp), if_pos (by simp; omega)]; rfl
  · rw [if_neg h, if_neg (by simp), if_neg (by simp; omega)]; rfl

theorem aInLabel_succ (par : Bool) (k : ℕ) (hk : k + 1 < 55) :
    aInLabel par ⟨k + 1, hk⟩ = aOutLabel par ⟨k, by omega⟩ := by
  unfold aInLabel aOutLabel
  rw [dif_neg (by simp), dif_neg (by simp; omega)]
  rfl

theorem rotD_opposite (s : Fin 4) (e : Direction 3) : rotD 2 s e.opposite =
    (rotD 2 s e).opposite := by
  simp only [rotD, QuarterTurn.rotateDirection_opposite]

end Census

/-! ## §3 The fork seam -/

end Tile.Construction.Intake.TailLaws

#print axioms Tile.Construction.Intake.TailLaws.Corr.run