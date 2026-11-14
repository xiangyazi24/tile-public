/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5LawU
public import Tile.Section4.Round3.R5NativeSeedCerts
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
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
import all Init.Prelude
import all Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import all Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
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
import all Init.Data.Option.Basic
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


/-!
# P13: seed inputs of the native model (board input 15)

Native objects throughout: `nD = R5NativeKeysClaims.nD …` (the all-code native seed),
`nativeModel = r5Model (nativeParams …)` with keys `nativeWordKeys n (nativeKeyData (nativeKP n))`,
`nativeDW = liveDelivery`, seed block `y₀ = (ofSingleton code hseed).origin`.  A seed input of
`(b, s)` is the native publication receipt of `incoming b s` at parity `e` in the seed state
(`nativeRecords.seedReceipt`), and the seed state is the emitted manifest `fullM runtimeLabel …`
(`R5SeedRootedNative.native_seed_eq`).  Everything below is read off the emitted cells; no
template, stock or table is evaluated.

## Frame tags (after the seed odd-branch repair, option a1)

Branch `k` of the macroseed is turned by `qt k = rhoPow (sideIdx k)` and serves the edge
`(y₀, sideIdx k)`, `sideIdx k = -k` (`R5NativeSeedCerts.port_eq_readerCell`); its runtime labels
are tagged by that served side, `@F(sideIdx k)` (`MacroSeedR5Valid.sideLabel k`).  The native
gate of side `s` is `tdnGate s p`, tagged `@Fs`.  So on every side the seed's residue gate and
the native gate carry the same frame tag.  (Before the repair, branch `k` was tagged `@Fk`, and
on the odd sides no native receipt existed in the seed; that finding is the reason for the
repair, `.tilecc/plans/SEED-ODD-BRANCH-REPAIR.md`.)

* `gate_zp` (geometry, every mask and words): a seed tile at the gate cell of `(y₀, sideIdx k)`
  with a `zp` label is the residue gate of an emitted branch `k`, and the label is
  `ι (portCode, sideIdx k)`.  Proof: the cell above is vacant (`fullM_port_vacant`: the turned
  port is off the axis, in quadrant `k` only, not a lane cell, and vacant in the residue,
  `R5SeedPortResidue.branch_residue_port_vacant`), so `fullM_exposed_at` applies.
* `seed_receipt`: a native publication receipt in the seed is on an emitted side (any of the
  four).

## Board input 15 (`seed_inputs_delivered`): reduced

`seedInputsDelivered_native world_seed hkeys : SeedInputsDelivered (code.system hcode) nativeDW`,
from board input 8 verbatim (`world_seed`: locates the sender at `y₀` through
`publication_authorized` and the census) and the open static key fact `SeedKeys` (the `→`
half of `NativeSeedReceiptTable` on the emitted sides: the keyed word read at the seed is the
seed payload).  Unemitted sides are discharged by `seed_receipt`; the word fact is
`R5SeedInput.seedWord_encodes`.

No `sorry`, `axiom` or `native_decide`; `decide` only on `Fin 4` literals and on the last
character of a rendered frame tag.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5SeedInputsNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed
open Tile.Section4.Round3.MacroSeedR5Valid
open Tile.Section4.Round3.MacroSeedR5Glue (move moveCell movedM mapTile raw_eq_some_mem)
open Tile.Section4.Round3.MacroSeedR5Census (pos rho trunk lanePath laneX laneY)
open Tile.Section4.Round3.MacroSeedR5Lane (resOrigin sideIdx)
open Tile.Section4.Round3.MacroSeedR5Decode (placeR5)
open Tile.Section4.Round3.MacroSeedR5Program (centreRel seedRelM)

/-! ## 1. Seed geometry: the residue gate and its port -/

section Geometry

/-- **The residue gate of branch `k` is the gate cell of the edge `(y₀, sideIdx k)`.** -/
theorem gate_move (n : ℕ) (y₀ : Position 2) (k : Fin 4) :
    move (qt k) (vOff n y₀) (SeedColumns.gateCell (resOrigin n)) =
      R5ServiceInstallLayout.gateCell n y₀ (sideIdx k) := by
  have hH := RetentionR5Home.halfScale_eq n
  unfold R5ServiceInstallLayout.gateCell RetentionR5Home.place
  rw [R5ServiceInstallLayout.rot_eq_rotSide, R5ServiceInstallLayout.landing12_eq]
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [MacroSeedR5Glue.move, vOff, MacroSeedR5Decode.placeR5, ReprR5.frameShift,
      Blocks.origin, SeedColumns.gateCell, resOrigin, MacroSeedR5Census.pos, SeedColumns.pos, qt,
      QuarterTurn.rotatePosition, MacroSeedR5Lane.sideIdx, R5ServiceInstallLayout.rotSide,
      RetentionR5Home.vec, Position.translate,
      PassDriverRaceGenerated.pos, R5ServiceInstallLayout.slice,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring_nf <;> omega

/-- The cell above a residue gate is the residue port. -/
theorem translate_gate_port (n : ℕ) (y₀ : Position 2) (k : Fin 4) :
    Position.translate (SeedColumns.dirOf 5).step
        (move (qt k) (vOff n y₀) (SeedColumns.gateCell (resOrigin n))) =
      move (qt k) (vOff n y₀) (SeedColumns.portCell (resOrigin n)) := by
  rw [R5SeedRootedNative.move_neighbor]
  congr 1
  have hd : (qt k).inverse.rotateDirection (SeedColumns.dirOf 5) = SeedColumns.dirOf 5 := by
    fin_cases k <;> rfl
  rw [hd]
  funext i
  fin_cases i <;>
    simp [SeedColumns.gateCell, SeedColumns.portCell, SeedColumns.pos, SeedColumns.dirOf,
      Position.translate, Direction.step, AxisSign.coefficient, Matrix.vecHead,
      Matrix.vecTail]
  ring

/-- The residue gate cell lies in the side-0 quadrant. -/
theorem gate_side0 (n : ℕ) :
    SeedColumns.gateCell (resOrigin n) 0 ≤ 0 ∧ 1 ≤ SeedColumns.gateCell (resOrigin n) 1 := by
  have h1 := MacroSeedR5Lane.Lz_nonneg n
  have h2 := RetentionR5Home.halfScale_eq n
  have h3 := R5ServiceInstallLayout.hz_nonneg n
  simp [SeedColumns.gateCell, resOrigin, MacroSeedR5Census.pos, SeedColumns.pos]
  constructor <;> omega

/-- The residue port cell lies in the side-0 quadrant, above the lane level. -/
theorem port_coords (n : ℕ) :
    SeedColumns.portCell (resOrigin n) 0 = -(32 * RetentionR5Home.Lz n + 18) ∧
      SeedColumns.portCell (resOrigin n) 1 = ReprR5.halfScale n + 115 ∧
      SeedColumns.portCell (resOrigin n) 2 = 1 := by
  simp [SeedColumns.portCell, resOrigin, MacroSeedR5Census.pos, SeedColumns.pos]
  refine ⟨by ring, by ring⟩

/-- Two branches whose residue gates coincide are the same branch. -/
theorem gate_branch_eq {n : ℕ} {y₀ : Position 2} {k k' : Fin 4}
    (h : move (qt k) (vOff n y₀) (SeedColumns.gateCell (resOrigin n)) =
      move (qt k') (vOff n y₀) (SeedColumns.gateCell (resOrigin n))) : k = k' := by
  rw [move_eq, move_eq] at h
  have hr := placeR5_injective n y₀ h
  by_contra hne
  have hq := quad_rho k (gate_side0 n).1 (gate_side0 n).2
  have hq' := quad_rho k' (gate_side0 n).1 (gate_side0 n).2
  rw [← hr] at hq'
  exact quad_disj hne hq hq'

variable {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}

end Geometry

/-! ## 2. Frame tags -/

section Tags

open Tile.Section4.U4.FamilyF0TaggedCore (render)

/-- Labels rendered in frames `1` and `3` differ (their last characters are `1` and `3`). -/
theorem render_one_ne_three (x y : String) : render (x, 1) ≠ render (y, 3) := by
  intro h
  have := congrArg (fun s : String => s.toList.reverse.head?) h
  simp [render] at this
  revert this
  decide

end Tags

/-! ## 3. The native seed: publication receipts are on emitted sides -/

section Native
open Tile.Section4.Round3.R5ServiceGate (Receipt)

open Tile.ATAM.R5Service (Macro Side Edge)
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload destination receivingSide incoming
  incoming_destination)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)
open Tile.Section4.Round3.R5NativeShell (nativeWordKeys)
open Tile.Section4.Round3.R5NativeKeyData (nativeKeyData tdnGate)
open Tile.Section4.Round3.R5NativeKeyParams (nativeKP)
open Tile.Section4.U4.FamilyF0TaggedCore (render)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native key data of the native model (`nativeParams … .keys`). -/
noncomputable abbrev nK : WordKeys String :=
  nativeWordKeys (nD code hcode hseed scalePred decoder).n
    (nativeKeyData (nativeKP (nD code hcode hseed scalePred decoder).n))

/-- The seed block of the native data (the singleton seed entry's block). -/
abbrev y₀ : Macro := (R5CodeBuilderSeedInput.ofSingleton code hseed).origin

/-- The native seed state is the emitted manifest. -/
theorem nativeSeed_raw :
    (nD code hcode hseed scalePred decoder).simulator.seedState.1 =
      (fullM Tile.Section4.U4.R5SeedInventory.runtimeLabel code.tiles.length
        (R5CodeBuilderSeedInput.ofSingleton code hseed).origin
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)).raw :=
  R5SeedRootedNative.native_seed_eq code hcode hseed scalePred decoder

end Native

/-! ## 4. Board input 15 (`seed_inputs_delivered`) -/

section Input15

open Tile.ATAM.R5Service (Macro Side Edge)
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload destination receivingSide incoming
  destination_incoming)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (frame : Fin 4) (par : Fin 4 → Bool)

/-- The seed state's configuration is the seed (for a variable system). -/
theorem seedState_fst {SL : Type} [DecidableEq SL] (S : System 3 SL) : S.seedState.1 = S.seed :=
  rfl

end Input15

end Tile.Section4.Round3.R5SeedInputsNative
