/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5IntakeTailRuns
public import Tile.Section4.Round3.R5RotatedRef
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
public import Tile.Section4.Round3.PassDriverRaceChecks
public import Tile.Section4.Round3.PassDriverRaceGenerated
public import Tile.Section4.Round3.PassDriverRaceStock
public import Tile.Section4.Round3.PassDriverReturnGenerated
public import Tile.Section4.Round3.PassDriverReturnInstance
public import Tile.Section4.Round3.PassDriverReturnStock
public import Tile.Section4.Round3.Q6serRetFrame
import all Tile.Section4.Round3.PassDriverReturnGenerated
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

`R5IntakeTailRuns` carried three things: `RotatedWindowTransport` (for `P5LaneRun`), the bridge
receiver census `ApexLaw`, and the spelling seam at the P5 terminal fork.  This file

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

* `last`: **proved** from `R5FamNativeCentre.TipFibre 2` (`incomingTiles_tip`); `TipFibre` is
  itself `R5TipFibreCensus.tipFibre_native` from the census hypotheses carried there.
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

namespace Tile.Section4.Round3.R5IntakeTailLaws

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock (WindowRun)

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

/-- Composition of correspondences. -/
def Corr.comp (C1 : Corr S T) (C2 : Corr T V) : Corr S V where
  Φ := C2.Φ ∘ C1.Φ
  π := C2.π ∘ C1.π
  τ := C2.τ ∘ C1.τ
  π_inj := C2.π_inj.comp C1.π_inj
  τ_inj := C2.τ_inj.comp C1.τ_inj
  τ_surj := C2.τ_surj.comp C1.τ_surj
  can _ _ _ := (C2.can _ _ _).trans (C1.can _ _ _)
  place _ _ _ _ h := C2.place _ _ _ _ (C1.place _ _ _ _ h)

open QuarterTurnDynamics in
/-- **Unrotating**: `rotateSystem r Y → Y`. -/
def unrotCorr (r : QuarterTurn) (Y : System 3 L) : Corr (rotateSystem r Y) Y where
  Φ := unrotateState r Y
  π := r.inverse.rotatePosition
  τ := rotateTile r.inverse
  π_inj := QuarterTurn.rotatePosition_injective _
  τ_inj a b h := by
    have := congrArg (rotateTile r) h
    rwa [rotateTile_inverse_right, rotateTile_inverse_right] at this
  τ_surj t := ⟨rotateTile r t, rotateTile_inverse r t⟩
  can x p t := canAttach_unrotate_iff r Y x p t
  place x x' p t h := by
    show rotateRawAssembly r.inverse x'.1 = (rotateRawAssembly r.inverse x.1).place _ _
    rw [h, rotateRawAssembly_place]

open TranslationDynamics in
/-- **Untranslating**: `translateSystem v Y → Y`. -/
def untransCorr (v : Position 3) (Y : System 3 L) : Corr (translateSystem v Y) Y where
  Φ := untranslateState v Y
  π := Position.translate (-v)
  τ := id
  π_inj a b h := by simpa [Position.translate] using h
  τ_inj := Function.injective_id
  τ_surj := Function.surjective_id
  can x p t := by
    show (t ∈ Y.tileSet ∧ EnabledAt Y.temperature Y.glue.interactionLaw
        (x.1.translate (-v)) (Position.translate (-v) p) t) ↔
      (t ∈ Y.tileSet ∧ EnabledAt Y.temperature Y.glue.interactionLaw x.1 p t)
    rw [enabledAt_translate_iff]
  place x x' p t h := by
    show x'.1.translate (-v) = (x.1.translate (-v)).place _ _
    rw [h, Configuration.translate_place]
    rfl

open QuarterTurnDynamics TranslationDynamics in
/-- **The rotated window transport** (`R5IntakeTailRuns.RotatedWindowTransport`): a window run
of the pulled-back system `rotateSystem q⁻¹ (translateSystem (-c) U)` from the pulled-back image
of `x` is a window run of `U` from `x` at the cells `c + q p`, tiles turned by `q`. -/
theorem rotatedWindowTransport : Tile.Section4.Round3.R5IntakeTailRuns.RotatedWindowTransport := by
  intro L _ U q c W N x R h0
  let C := (unrotCorr q.inverse (translateSystem (-c) U)).comp (untransCorr (-c) U)
  have hπ : ∀ p, C.π p = Position.translate c (q.rotatePosition p) := by
    intro p
    show Position.translate (-(-c)) (q.inverse.inverse.rotatePosition p) = _
    rw [neg_neg, QuarterTurn.inverse_inverse]
  have hτ : ∀ t, C.τ t = rotateTile q t := by
    intro t
    show rotateTile q.inverse.inverse t = _
    rw [QuarterTurn.inverse_inverse]
  refine ⟨C.run R _ ?_, ?_, fun i => ⟨hπ _, hτ _⟩⟩
  · rintro p ⟨p', hp', rfl⟩
    exact ⟨p', hp', (hπ p').symm⟩
  · show untranslateState (-c) U (unrotateState q.inverse _ (R.state 0)) = x
    rw [h0, unrotateState_rotateState, untranslateState_translateState]

end Corr

/-! ## §2 The bridge receiver census from inventory fibres -/

section Census

open Tile.Section4.U4 (Race55Source.ym)
open Tile.Section4.U4.Race55Source (aIn aOut aInLabel aOutLabel nativeTile)
open Tile.Section4.Round3.R5RetNativeJ (rotD)
open Tile.Section4.Round3.R5IntakeTailConcrete (apexTile)
open Tile.Section4.Round3.R5IntakeTailRuns (ApexLaw apex_blank apexTile_face)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.U4

/-- The spelled label of a bridge edge. -/
def edgeLabel (s : Fin 4) (par : Bool) (k : Fin 55) : String :=
  FrozenFrames.label 2 (Tile.Section4.U4.Race55Source.spell (s, aOutLabel par k))

/-- **Carried (inventory fibre census, the `TipFibre` form for the bridge edges)**: the only
installed tile carrying the edge label of `apex k` on the face that meets its output is
`apex (k+1)`. -/
def ApexEdgeFibre (s : Fin 4) (par : Bool) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < 55),
    R5Inventory.r5Inventory.fibre (rotD 2 s (aOut ⟨k, by omega⟩)).opposite
      (some (edgeLabel s par ⟨k, by omega⟩)) ⊆ {apexTile s par ⟨k + 1, hk⟩}

private theorem apex_not_Delete6 (s : Fin 4) (par : Bool) (k : Fin 55) :
    ¬P5ForkReplacementDesign.Delete6 (apexTile s par k) := by
  fin_cases s <;> cases par <;> fin_cases k <;> decide +kernel

/-- Frame-0, `false` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s0_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 0 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 0 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-0, `false` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s0_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 0 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 0 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-0, `true` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s0_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 0 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 0 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-0, `true` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s0_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 0 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 0 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-1, `false` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s1_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 1 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 1 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-1, `false` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s1_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 1 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 1 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-1, `true` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s1_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 1 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 1 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-1, `true` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s1_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 1 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 1 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-2, `false` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s2_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 2 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 2 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-2, `false` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s2_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 2 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 2 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-2, `true` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s2_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 2 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 2 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-2, `true` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s2_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 2 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 2 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-3, `false` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s3_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 3 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 3 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-3, `false` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s3_f (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 3 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 3 false ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-3, `true` bridge edges avoid the old fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_old_s3_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5ForkReplacementDesign.oldFork j p (rotD 2 3 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 3 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

/-- Frame-3, `true` bridge edges avoid the repaired fork faces of every other frame
(finite check over the 54 edges; split per frame and parity so each check has its own budget). -/
private theorem apex_edge_seam_s3_t (k : ℕ) (hk : k + 1 < 55) :
    ∀ (j : Fin 4) (p : Bool), j ≠ 2 →
      P5SeamRepair.seamFork j p (rotD 2 3 (aOut ⟨k, by omega⟩)).opposite ≠
        some (edgeLabel 3 true ⟨k, by omega⟩) := by
  intro j p hj
  have hk54 : k < 54 := by omega
  interval_cases k <;> fin_cases j <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel +revert

private theorem apex_edge_fibre_repair_eq (s : Fin 4) (par : Bool)
    (k : ℕ) (hk : k + 1 < 55) :
    P5SeamRepair.r5InventorySeam.fibre (rotD 2 s (aOut ⟨k, by omega⟩)).opposite
        (some (edgeLabel s par ⟨k, by omega⟩)) =
      R5Inventory.r5Inventory.fibre (rotD 2 s (aOut ⟨k, by omega⟩)).opposite
        (some (edgeLabel s par ⟨k, by omega⟩)) := by
  apply P5SeamRepair.r5InventorySeam_fibre_eq
  · fin_cases s <;> cases par
    all_goals first | exact apex_edge_old_s0_f k hk | exact apex_edge_old_s0_t k hk | exact apex_edge_old_s1_f k hk | exact apex_edge_old_s1_t k hk | exact apex_edge_old_s2_f k hk | exact apex_edge_old_s2_t k hk | exact apex_edge_old_s3_f k hk | exact apex_edge_old_s3_t k hk
  · fin_cases s <;> cases par
    all_goals first | exact apex_edge_seam_s0_f k hk | exact apex_edge_seam_s0_t k hk | exact apex_edge_seam_s1_f k hk | exact apex_edge_seam_s1_t k hk | exact apex_edge_seam_s2_f k hk | exact apex_edge_seam_s2_t k hk | exact apex_edge_seam_s3_f k hk | exact apex_edge_seam_s3_t k hk

theorem aOut_spec (par : Bool) (k : Fin 55) :
    nativeTile (.apex par k) (aOut k) = some (aOutLabel par k) :=
  (Tile.Section4.U4.Race55Source.nativeTile_some_iff _ _ _).mpr (.apexOut par k)

theorem aIn_spec (par : Bool) (k : Fin 55) :
    nativeTile (.apex par k) (aIn k) = some (aInLabel par k) :=
  (Tile.Section4.U4.Race55Source.nativeTile_some_iff _ _ _).mpr (.apexIn par k)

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

/-- The face of a framed bridge role on a turned port. -/
theorem apexTile_port (s : Fin 4) (par : Bool) (k : Fin 55) (e : Direction 3) (l : _)
    (h : nativeTile (.apex par k) e = some l) :
    apexTile s par k (rotD 2 s e) =
      some (FrozenFrames.label 2 (Tile.Section4.U4.Race55Source.spell (s, l))) := by
  rw [apexTile_face, h]; rfl

theorem rotD_opposite (s : Fin 4) (e : Direction 3) : rotD 2 s e.opposite = (rotD 2 s e).opposite := by
  simp only [rotD, QuarterTurn.rotateDirection_opposite]

end Census

/-! ## §3 The fork seam -/

section Seam

open Tile.Section4.Round3.R5RetNativeJ (claimPos)
open Tile.Section4.Round3.R5RetResidue (retLane)
open Tile.Section4.Round3.R5IntakeTailConcrete (apexOff apexCell apexTile)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming)
open Tile.Section4.Round3.Q6serRetFrame (retBase)
open Tile.Section4.Round3.ProbeRowFrame (rowDriver rowOffset rowOffset_of_coupling)
open Tile.Section4.Round3.ProbeWord (probeWord rowWord val)
open Tile.Section4.Round3.P5LawU (PTile)

/-- The terminal row's exit cell `rowOffset + (31, 2, 0)` is RET's claim cell moved by the
bridge offset `apexOff 0 = (-18, -37, 0)`, in the chain frame. -/
theorem chain_head (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Position.translate (rowOffset C M ds (val ds)) (Tile.Checker.TreeStock.pos 31 2 0) =
      Position.translate (retBase C M)
        (Position.translate (apexOff 0) (claimPos (M + 1) (val ds))) := by
  rw [rowOffset_of_coupling C M ds hlen]
  funext i
  fin_cases i <;> simp [Position.translate, retBase, claimPos, apexOff,
    Tile.Section4.Round3.PassDriverReturnGenerated.cellPos,
    Tile.Section4.Round3.PassDriverReturn.addCell, Tile.Section4.Round3.PassDriverReturn.aAnchor,
    Tile.Section4.Round3.PassDriverReturn.claimCell,
    Tile.Section4.Round3.PassDriverReturnGenerated.claimEntry,
    Tile.Section4.Round3.PassDriverReturnGenerated.Entry.cell,
    Tile.Section4.Round3.PassDriverReturnGenerated.pos, Tile.Checker.TreeStock.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

end Seam

end Tile.Section4.Round3.R5IntakeTailLaws

#print axioms Tile.Section4.Round3.R5IntakeTailLaws.Corr.run
#print axioms Tile.Section4.Round3.R5IntakeTailLaws.rotatedWindowTransport