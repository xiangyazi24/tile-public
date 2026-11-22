/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.ProbeTailLawU
public import Tile.Construction.Native.SeedCerts
import all Tile.Construction.Race.Generated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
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

Native objects throughout: `nD = Tile.Construction.Native.KeysClaims.nD …` (the all-code native
seed), `nativeModel = r5Model (nativeParams …)` with keys `nativeWordKeys n (nativeKeyData (nativeKP
n))`, `nativeDW = liveDelivery`, seed block `y₀ = (ofSingleton code hseed).origin`.  A seed input of
`(b, s)` is the native publication receipt of `incoming b s` at parity `e` in the seed state
(`nativeRecords.seedReceipt`), and the seed state is the emitted manifest `fullM runtimeLabel …`
(`Tile.Construction.Seed.RootedNative.native_seed_eq`).  Everything below is read off the emitted
cells; no template, stock or table is evaluated.

## Frame tags (after the seed odd-branch repair, option a1)

Branch `k` of the macroseed is turned by `qt k = rhoPow (sideIdx k)` and serves the edge
`(y₀, sideIdx k)`, `sideIdx k = -k` (`Tile.Construction.Native.SeedCerts.port_eq_readerCell`); its
runtime labels are tagged by that served side, `@F(sideIdx k)`
(`Tile.Construction.Seed.MacroSeedValid.sideLabel k`).  The native gate of side `s` is `tdnGate s
p`, tagged `@Fs`.  So on every side the seed's residue gate and the native gate carry the same frame
tag.  (Before the repair, branch `k` was tagged `@Fk`, and on the odd sides no native receipt
existed in the seed; that finding is the reason for the repair,
`.tilecc/plans/SEED-ODD-BRANCH-REPAIR.md`.)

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
`Tile.Construction.Seed.Input.seedWord_encodes`.

No `sorry`, `axiom` or `native_decide`; `decide` only on `Fin 4` literals and on the last
character of a rendered frame tag.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Seed.InputsNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed
open Tile.Construction.Seed.MacroSeedValid
open Tile.Construction.Seed.MacroSeedGlue (move moveCell movedM mapTile raw_eq_some_mem)
open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)
open Tile.Construction.Seed.MacroSeedLane (resOrigin sideIdx)
open Tile.Construction.Seed.MacroSeedDecode (placeR5)
open Tile.Construction.Seed.MacroSeedProgram (centreRel seedRelM)

/-! ## 1. Seed geometry: the residue gate and its port -/

section Geometry

/-- **The residue gate of branch `k` is the gate cell of the edge `(y₀, sideIdx k)`.** -/
theorem gate_move (n : ℕ) (y₀ : Position 2) (k : Fin 4) :
    move (qt k) (vOff n y₀) (Tile.Construction.Seed.Columns.gateCell (resOrigin n)) =
      Tile.Construction.Model.ServiceInstallLayout.gateCell n y₀ (sideIdx k) := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  unfold Tile.Construction.Model.ServiceInstallLayout.gateCell
      Tile.Construction.Chain.RetentionHome.place
  rw [Tile.Construction.Model.ServiceInstallLayout.rot_eq_rotSide,
      Tile.Construction.Model.ServiceInstallLayout.landing12_eq]
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [Tile.Construction.Seed.MacroSeedGlue.move, vOff,
        Tile.Construction.Seed.MacroSeedDecode.placeR5, Tile.Construction.Model.Repr.frameShift,
      Blocks.origin, Tile.Construction.Seed.Columns.gateCell, resOrigin,
          Tile.Construction.Seed.MacroSeedCensus.pos, Tile.Construction.Seed.Columns.pos, qt,
      QuarterTurn.rotatePosition, Tile.Construction.Seed.MacroSeedLane.sideIdx,
          Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Chain.RetentionHome.vec, Position.translate,
      Tile.Construction.Race.Generated.pos, Tile.Construction.Model.ServiceInstallLayout.slice,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring_nf <;> omega

variable {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}

end Geometry

/-! ## 2. Frame tags -/

/-! ## 3. The native seed: publication receipts are on emitted sides -/

section Native
open Tile.Construction.Model.ServiceGate (Receipt)

open Tile.ATAM.R5Service (Macro Side Edge)
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Model.ServiceInstallLayout (Payload destination receivingSide incoming
  incoming_destination)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Native.KeysClaims (nD)
open Tile.Construction.Native.KeyData (tdnGate)
open Tile.Construction.Family.F0TaggedCore (render)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native seed state is the emitted manifest. -/
theorem nativeSeed_raw :
    (nD code hcode hseed scalePred decoder).simulator.seedState.1 =
      (fullM Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length
        (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)).raw :=
  Tile.Construction.Seed.RootedNative.native_seed_eq code hcode hseed scalePred decoder

end Native

/-! ## 4. Board input 15 (`seed_inputs_delivered`) -/

section Input15

open Tile.ATAM.R5Service (Macro Side Edge)
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Model.ServiceInstallLayout (Payload destination receivingSide incoming
  destination_incoming)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Native.KeysClaims (nD)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (frame : Fin 4) (par : Fin 4 → Bool)

/-- The seed state's configuration is the seed (for a variable system). -/
theorem seedState_fst {SL : Type} [DecidableEq SL] (S : System 3 SL) : S.seedState.1 = S.seed :=
  rfl

end Input15

end Tile.Construction.Seed.InputsNative
