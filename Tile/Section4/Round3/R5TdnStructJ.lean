/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TravelJ
public import Tile.Section4.Round3.R5NativeKeyParams
public import Tile.Section4.U4.TdnStructuralRoute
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
import all Tile.Section4.U4.Q6EvenLabelData
import all Init.Prelude
import all Init.Core
import all Init.Data.List.OfFn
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
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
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
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.Notation.Prod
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
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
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
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Order.SuccPred.Basic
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
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The R5 TDN stations in a joint system, over structural tiles

The outgoing chain ends `TRAVEL → TDN.(j+1) → … → TDN.12`.  The existing TDN
J-run (`U4.TravelTdnJ`, `TravelTdnJChain`) is stated over the numeric
`PassDriverTDNPieceGenerated` labels, a numeric `decodeEntry` and a supplied
tile map `f`, while the native keys (`R5NativeKeyParams.keySource`,
`markerSource`, `frameTile`) are structural `String` tiles.  Identifying the
generated rows with the structural tiles by comparing tables is excluded.
This file instead builds the TDN station pass directly over the structural
spelling, in the pattern of `R5TravelJ` (TRAVEL) and `R5Lift1J` (LIFT_1).

## Source data

The tiles are the structural family's (`U4.TdnStructuralStation`,
`U4.TdnStructuralGuideFork`): the source-native station `nativeStation j p b`
(reader, store, return, LO tail, the two north17 bridges, the LO3 guide
patch), its outer `dz = -7` shear `outerBaseMove` with the two seven-tile
bridge chains `bridgeTile j p b c k`, the 63-tile guide (`guideRelabel` over
`TdmStructuralGuideFamily.baseTile`) and the fork `forkTile j p`.  The TDN
source gives the bridge tiles as a role family only; their positions and
their place in the station order are those of the identical outer-shear
geometry of TDM (`TdmStructuralStationOrder.orderedStation`: each chain
immediately before the shifted upper endpoint).  `srcStation j p b` is this
positioned TDN station.  No generated stock (`PassDriverTDNPieceGenerated*`,
`PassDriverTdnK*` tables) is read by any proof.

## Proof architecture (no stock enumeration, no generated-table decide)

1. **Mirror** (§1–2): the station with context-free labels
   `R5Lift1J.LL` (`stationN p b`); `srcStation_eq`: the source station of pass
   `j`, parity `p`, bit `b` is `stationN p b` spelled by `spellN j p b`.
2. **Local check** (§3, §9): `entsN p b` annotates the station; `shapeOKN`
   is the `R5Lift1J.stationCk` grammar plus distinct private labels and cells,
   ends and slab, kernel-checked once for each of the four shapes `(p, b)`.
3. **Reference system and receivers** (§4–5): global labels `GLab` scoped as
   the TDN source spellings (pass/parity-scoped reader, LO, guide and fork
   labels; transition-private store, return, bridge and shear labels).
4. **J-form** (§6–7): `TdnLaw F U` (`tdnLaw_ref` non-vacuity), `routeOK_J`,
   the pass driver `tdnDriverS F j p v` (`Unit` control: a TDN pass copies its
   bit and keeps its state) and **`tdn_pass_forcedJ`** (any word, any offset).
5. **Source identification** (§10): `template_source` (with the source
   spelling `spellG` the templates are `srcStation j p b`), `first_source`,
   `final_reset_spell` (the last fork's `yp` label is the TDN route's tail
   input `resetStart j p`).
6. **Literal keys** (§11): the key move `(keySourceCell β, keySource p β)` of
   `R5NativeKeyParams` is, literally, a move of the spelled station of
   `TDN.12` (`key_ent`, `keyL_spell`), and `key_mem_passSchedule` places the
   key of every column `c` at the station of suffix `m - c`, reading the bit
   `(b :: w)[c]` (`R5ServiceSeam.station_bit`).
7. **Seam from TRAVEL** (§12): `trv_tdn_launch_struct` (the TRAVEL `tdn0/1/3`
   launches are the spelled reader-LU inputs of TDN passes 1, 4, 10 at the
   opposite parity), `trv_tdn_seam_struct` (cells, from
   `R5TravelJ.trv_tdn_seam_cell`).
8. **Regional piece and receipt** (§13–15): `tdn_pass_regionalJ` (window run),
   `tdnStationsSegJ` (an `R5FamNativeOut.SegJ`), the side-0 native frame
   `tdn12Base` (`key_cell_side0`, `gate_cell_side0`, `marker_cell_side0`),
   `keys_in_chain`, and `nativeKeyReceipt_gate0`: `NativeKeyReceiptTransport`
   at the `TDN.12` gate cursor of side-0 edges, keys derived, the marker
   placement carried (`hmark`), the chain shape carried (`hshape`).

## Not covered (stopped)

* **The TDN keyed route.**  `TdnStructuralRoute` gives the sheared route as a
  role family (`shearedRoleTile`, order `shearedRoleOrder`) with no positions;
  the route (tail, first/middle lower paths with two `-7` crossings each,
  west chains, forks, head with one crossing, ending at the gate) has no
  J-form here.  `R5OutBtermLiftJ` certifies the unsheared keyed return and
  `R5Lift1RouteJ` the `+7`-sheared LIFT_1 one; the `-7` TDN route needs its own
  step grammar and segment induction.  The head marker (head role 33) and the
  gate are cells of that route, so `nativeKeyReceipt_gate0` carries `hmark`
  and needs at least one placement after the station row (`hshape`'s `B ≠ []`).
* **Sides `1, 2, 3`.**  `TdnLaw` is a same-direction law; the native
  placement on side `s` turns positions by `s` quarter turns together with
  the faces (`frameTile s`).  A rotated J-form (the `mapRot`/`mapTilesR`
  transport of `R5ChoiceTransport` for the forced driver) is needed;
  `gateCursor0` restricts to side-0 edges.
* **The chain.**  That the native outgoing chain's `TDN.12` piece is
  `tdnStationsSegJ` at `tdn12Base` followed by the route (`hshape`) is part of
  building the chain (`R5FamNativeOut.OutChainPieces.tdn`), not proved here.

No `sorry`, `axiom` or `native_decide`; `decide` only on the four fixed local
station shapes (`ck0_*`, `ck1_*`, `rest_*`, `keyEnt_*`) and on the 24 literal
TDN launch labels (`tdnLaunch_eq_lo`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5TdnStructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Section4.U4.TdmStructuralNorth (sourceStartY sourceStoreY storeX northRunCount
  returnPoints toward northShift point)
open Tile.Section4.U4.TdnStructuralStation (northBefore northAfter returnBefore returnAfter
  returnX outerShift)
open Tile.Section4.Round3.R5Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL
  startTileL guideTileL forkTileL guidePieceL)

/-- The LIFT parity of a TDN parity (`true` is odd). -/
def par (p : Bool) : Tile.Section4.Round3.R5Lift1J.Parity := if p then .odd else .even

/-! ## 1. The TDN station with local labels

Each definition mirrors the corresponding `TdnStructuralStation` /
`TdmStructuralNorth` source definition, positions unchanged, with the
`String` spellings replaced by `LL`.  The current-state LO label of the
reader is `lo false 3`, the LO tail's are `lo true n` (the `R5Lift1J`
convention; a TDN pass keeps its state, so both are spelled by the same
pass). -/

section Mirror

def tile3L (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3) (g₂ : LL)
    (d₃ : Direction 3) (g₃ : LL) : PhysicalTile 3 LL := fun d =>
  if d = d₁ then some g₁ else if d = d₂ then some g₂ else if d = d₃ then some g₃ else none

/-- Mirror of `TdnStructuralStation.reader`. -/
def readerN (b : Bool) : List MoveL :=
  [(pos (-1) 1 1, tile2L zm (.lo false 3) xp (.ln 0)),
   (pos 0 1 1, tile2L xm (.ln 0) xp (.ln 1)),
   (pos 1 1 1, tile2L xm (.ln 1) zm .bi),
   (pos 1 1 0, tile2L zp .bi xp .cp),
   (pos 2 1 0, tile3L xm .cp ym (.branch false) yp (.branch true))] ++
  if b then
    [(pos 2 2 0, tile2L ym (.branch true) xm (.q true)),
     (pos 1 2 0, tile2L xp (.q true) yp (.d true)),
     (pos 1 3 0, tile2L ym (.d true) xm (.sa b))]
  else
    [(pos 2 0 0, tile2L yp (.branch false) xm (.q false)),
     (pos 1 0 0, tile2L xp (.q false) ym (.d false)),
     (pos 1 (-1) 0, tile2L yp (.d false) xm (.sa b))]

/-- Mirror of `TdnStructuralStation.store`. -/
def storeN (p b : Bool) : List MoveL :=
  let ys := sourceStartY b
  let y := sourceStoreY b
  let x := storeX p
  let start : List MoveL := if p then
    [(pos 0 ys 0, tile2L xp (.sa b) xm (.store .saSa2)),
     (pos (-1) ys 0, tile2L xp (.store .saSa2) zp (.store .saSb))]
    else [(pos 0 ys 0, tile2L xp (.sa b) zp (.store .saSb))]
  let middle : List MoveL :=
    [(pos x ys 1, tile2L zm (.store .saSb) zp (.store .sbSc)),
     (pos x ys 2, tile2L zm (.store .sbSc) yp (.northPath 0))] ++
    (List.range (northRunCount b)).map (fun (k : Nat) =>
      (pos x (ys + 1 + (k : Int)) 2, tile2L ym (.northPath k) yp (.northPath (k + 1))))
  let k := northRunCount b
  let finish : List MoveL := if p then
    [(pos (-1) y 2, tile2L ym (.northPath k) zm (.oddRepair 0)),
     (pos (-1) y 1, tile2L zp (.oddRepair 0) xp (.oddRepair 1)),
     (pos 0 y 1, tile2L xm (.oddRepair 1) xp (.oddRepair 2)),
     (pos 1 y 1, tile2L xm (.oddRepair 2) xp (.oddRepair 3)),
     (pos 2 y 1, tile2L xm (.oddRepair 3) zm (.oddRepair 4)),
     (pos 2 y 0, tile2L zp (.oddRepair 4) xp (.returnPath 0))]
    else
    [(pos 0 y 2, tile2L ym (.northPath k) xp (.evenJog 0)),
     (pos 1 y 2, tile2L xm (.evenJog 0) xp (.evenJog 1)),
     (pos 2 y 2, tile2L xm (.evenJog 1) zm (.evenDrop 0)),
     (pos 2 y 1, tile2L zp (.evenDrop 0) zm (.evenDrop 1)),
     (pos 2 y 0, tile2L zp (.evenDrop 1) xp (.returnPath 0))]
  start ++ middle ++ finish

/-- Mirror of `TdmStructuralNorth.returnTile`. -/
def returnTileN (p b : Bool) (i : Fin (returnPoints p b).length) : PhysicalTile 3 LL :=
  let points := returnPoints p b
  let here := points[i.val]'i.isLt
  let prev := if i.val = 0 then (2, sourceStoreY b, 0)
    else (returnPoints p b)[i.val - 1]'(by omega)
  let next := if h : i.val + 1 < points.length then
      points[i.val + 1]'h
    else if p then (7,1,0) else (5,1,0)
  let output : LL := if i.val + 1 < points.length then .returnPath (i.val + 1) else .lo true 0
  tile2L (toward here prev) (.returnPath i.val) (toward here next) output

/-- Mirror of `TdmStructuralNorth.returning`. -/
def returningN (p b : Bool) : List MoveL :=
  (List.finRange (returnPoints p b).length).map fun i =>
    (point ((returnPoints p b)[i.val]'i.isLt), returnTileN p b i)

/-- Mirror of `TdnStructuralStation.loTail`. -/
def loTailN (p : Bool) : List MoveL :=
  if p then
    [(pos 7 1 0, tile2L xm (.lo true 0) zp (.lo true 3))]
  else
    [(pos 5 1 0, tile2L xm (.lo true 0) xp (.lo true 1)),
     (pos 6 1 0, tile2L xm (.lo true 1) xp (.lo true 2)),
     (pos 7 1 0, tile2L xm (.lo true 2) zp (.lo true 3))]

def rawNativeN (p b : Bool) : List MoveL :=
  readerN b ++ storeN p b ++ returningN p b ++ loTailN p

/-- Mirror of `TdnStructuralStation.patchLo3`. -/
def patchLo3N (q : Position 3) (t : PhysicalTile 3 LL) : PhysicalTile 3 LL :=
  if q = pos 7 1 0 then setFaceL (setFaceL t zp none) xp (some (.guide .entrance)) else t

def bridge0N (p b : Bool) : MoveL :=
  (pos (storeX p) (sourceStoreY b) 2, tile2L ym (.bridge 0 false) yp (.bridge 0 true))

def bridge1N (p b : Bool) : MoveL :=
  (pos (if p then 5 else 3) (sourceStoreY b) 3, tile2L yp (.bridge 1 false) ym (.bridge 1 true))

/-- Mirror of `TdnStructuralStation.nativeStation` (north17 bridges, LO3 patch). -/
def nativeStationN (p b : Bool) : List MoveL :=
  let y := sourceStoreY b
  let x₀ := storeX p
  let x₁ : Int := if p then 5 else 3
  (rawNativeN p b).flatMap fun (q, t) =>
    let patched :=
      if q = pos x₀ (y - 1) 2 then setFaceL t yp (some (.bridge 0 false))
      else if q = pos x₀ y 2 then setFaceL t ym (some (.bridge 0 true))
      else if q = pos x₁ y 3 then setFaceL t ym (some (.bridge 1 false))
      else if q = pos x₁ (y - 1) 3 then setFaceL t yp (some (.bridge 1 true))
      else t
    let translated : MoveL := (northShift y q, patchLo3N q patched)
    if q = pos x₀ y 2 then [bridge0N p b, translated]
    else if q = pos x₁ y 3 then [translated, bridge1N p b]
    else [translated]

/-- The north crossing's old label. -/
def northCrossedN (b : Bool) : LL := .northPath (if b then 9 else 13)

/-- The return crossing's old label. -/
def returnCrossedN (p b : Bool) : LL :=
  .returnPath (9 + (if p then 4 else 0) + (if b then 2 else 0))

/-- Mirror of `TdnStructuralStation.outerBaseMove`. -/
def outerBaseMoveN (p b : Bool) (m : MoveL) : MoveL :=
  let q := m.1
  let t := m.2
  let changed :=
    if q = northBefore p then setFaceL t yp (some (.shear (northCrossedN b) 0))
    else if q = northAfter p then
      setFaceL (setFaceL t ym none) zp (some (.shear (northCrossedN b) 7))
    else if q = returnBefore p then setFaceL t ym (some (.shear (returnCrossedN p b) 0))
    else if q = returnAfter p then
      setFaceL (setFaceL t yp none) zm (some (.shear (returnCrossedN p b) 7))
    else t
  (outerShift q, changed)

/-- Mirror of `TdnStructuralStation.shearBridgeTile`. -/
def shearBridgeTileN (crossed : LL) (k : ℕ) (incoming outgoing : Direction 3) :
    PhysicalTile 3 LL :=
  tile2L incoming (.shear crossed k) outgoing (.shear crossed (k + 1))

/-- Mirror of `TdnStructuralStation.bridgeTile`. -/
def bridgeTileN (p b : Bool) : TdnStructuralStation.Crossing → Fin 7 → PhysicalTile 3 LL
  | .north, k =>
      if k.val = 0 then shearBridgeTileN (northCrossedN b) 0 ym zm
      else shearBridgeTileN (northCrossedN b) k.val zp zm
  | .returning, k =>
      if k.val = 0 then shearBridgeTileN (returnCrossedN p b) 0 yp zp
      else shearBridgeTileN (returnCrossedN p b) k.val zm zp

/-- The descending north bridge chain, at `(storeX p, 13, 2 - k)`. -/
def northBridgeMovesN (p b : Bool) : List MoveL :=
  List.ofFn fun k : Fin 7 => (pos (storeX p) 13 (2 - (k.val : Int)), bridgeTileN p b .north k)

/-- The ascending return bridge chain, at `(returnX p, 12, -4 + k)`. -/
def returnBridgeMovesN (p b : Bool) : List MoveL :=
  List.ofFn fun k : Fin 7 =>
    (pos (returnX p) 12 (-4 + (k.val : Int)), bridgeTileN p b .returning k)

/-- The outer-sheared native station, each bridge chain immediately before the
shifted upper endpoint (the `TdmStructuralStationOrder.orderedStation` order). -/
def orderedStationN (p b : Bool) : List MoveL :=
  (nativeStationN p b).flatMap fun m =>
    let moved := outerBaseMoveN p b m
    if m.1 = northAfter p then northBridgeMovesN p b ++ [moved]
    else if m.1 = returnAfter p then returnBridgeMovesN p b ++ [moved]
    else [moved]

/-- **The TDN station with local labels**, shape `(p, b)`: the sheared native
station, the 63-tile guide, the fork at `(31, 1, 0)`. -/
def stationN (p b : Bool) : List MoveL :=
  orderedStationN p b ++ guidePieceL ++ [(pos 31 1 0, forkTileL)]

end Mirror

/-! ## 2. The positioned source station and its spelling -/

section Source

open Tile.Section4.U4.TdnStructuralStation (localLab transitionLab bridgeLab)

/-- The TDN source spelling of the non-shear local labels of pass `j`,
parity `p`, bit `b`. -/
def spellBase (j : Pass) (p b : Bool) : LL → String
  | .lo _ n => TdnStructuralCore.lo j p n
  | .ln e => localLab j p "ln" [toString e.val]
  | .bi => localLab j p "bi" []
  | .cp => localLab j p "cp" []
  | .branch v => localLab j p "branch" [TdnStructuralCore.bitName v]
  | .q v => localLab j p "q" [TdnStructuralCore.bitName v]
  | .d v => localLab j p "d" [TdnStructuralCore.bitName v]
  | .sa v => TdnStructuralStation.sa j p v
  | .store e => transitionLab j p b "store" [LiftLft1R5Spelling.storeEdgeSpell e]
  | .northPath k => transitionLab j p b "np" [toString k]
  | .evenJog e => transitionLab j p b "even-jog" [toString e.val]
  | .evenDrop e => transitionLab j p b "even-drop" [toString e.val]
  | .oddRepair k => transitionLab j p b "odd-repair" [toString k]
  | .returnPath k => transitionLab j p b "return" [toString k]
  | .bridge k o => bridgeLab j p b k o
  | .guide .entrance => TdnStructuralCore.guideIn j p
  | .guide (.edge i) => TdnStructuralCore.guideEdge j p i
  | .guide .fork => TdnStructuralCore.guideFork j p
  | .reset => TdnStructuralCore.resetStart j p
  | .shear _ _ => ""
  | .missing => ""

/-- **The TDN source spelling of a local label**, with the TDN shear labels
(`shearSpelling`, `fam_tag = "tdn"`). -/
def spellN (j : Pass) (p b : Bool) : LL → String
  | .shear l k => TdnStructuralCore.shearSpelling (spellN j p b l) k
  | .missing => "<missing-crossing>"
  | l => spellBase j p b l

/-- The positioned north bridge chain of the TDN source (TDM order and cells). -/
def srcNorthBridgeMoves (j : Pass) (p b : Bool) : List TdmStructuralNorth.Move :=
  List.ofFn fun k : Fin 7 =>
    (pos (storeX p) 13 (2 - (k.val : Int)), TdnStructuralStation.bridgeTile j p b .north k)

/-- The positioned return bridge chain of the TDN source. -/
def srcReturnBridgeMoves (j : Pass) (p b : Bool) : List TdmStructuralNorth.Move :=
  List.ofFn fun k : Fin 7 =>
    (pos (returnX p) 12 (-4 + (k.val : Int)), TdnStructuralStation.bridgeTile j p b .returning k)

/-- **The positioned outer-sheared TDN source station**: `outerBaseMove` of the
source-native station, each bridge chain before the shifted upper endpoint. -/
def srcOrderedStation (j : Pass) (p b : Bool) : List TdmStructuralNorth.Move :=
  (TdnStructuralStation.nativeStation j p b).flatMap fun m =>
    let moved := TdnStructuralStation.outerBaseMove j p b m
    if m.1 = northAfter p then srcNorthBridgeMoves j p b ++ [moved]
    else if m.1 = returnAfter p then srcReturnBridgeMoves j p b ++ [moved]
    else [moved]

/-- The positioned source guide of pass `j`, parity `p`. -/
def srcGuide (j : Pass) (p : Bool) : List TdmStructuralNorth.Move :=
  (List.finRange 63).map fun i =>
    (point (FanStructuralGuide.thisPoint i),
      GlueLift.liftTile (TdnStructuralGuideFork.guideRelabel (j, p))
        (TdmStructuralGuideFamily.baseTile i))

/-- **The positioned TDN source station** of pass `j`, parity `p`, bit `b`. -/
def srcStation (j : Pass) (p b : Bool) : List TdmStructuralNorth.Move :=
  srcOrderedStation j p b ++ srcGuide j p ++ [(pos 31 1 0, TdnStructuralGuideFork.forkTile j p)]

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = TdmStructuralNorth.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, TdmStructuralNorth.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      TdmStructuralNorth.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, TdmStructuralNorth.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = FamilyF0TdmStructural.withFace (relabel g t) d (o.map g) := by
  funext e
  simp only [relabel, setFaceL, FamilyF0TdmStructural.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    TdnStructuralStation.reader j p b = (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [TdnStructuralStation.reader, readerN, relabelMove, relabel_tile2N, relabel_tile3N,
      spellN, spellBase, TdnStructuralStation.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    TdnStructuralStation.store j p b = (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [TdnStructuralStation.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, TdnStructuralStation.sa, LiftLft1R5Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    TdnStructuralStation.returning j p b = (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [TdnStructuralStation.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [TdnStructuralStation.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    TdnStructuralStation.loTail j p = (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [TdnStructuralStation.loTail, loTailN, relabelMove, relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    TdnStructuralStation.rawNative j p b = (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [TdnStructuralStation.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    TdnStructuralStation.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold TdnStructuralStation.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    FamilyF0TdmStructural.withFace (relabel (spellN j p b) t) d
        (some (TdnStructuralStation.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    TdnStructuralStation.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [TdnStructuralStation.nativeStation, rawNative_eq, nativeStationN, List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel, TdnStructuralStation.bridge0,
      TdnStructuralStation.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN, spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    TdnStructuralStation.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [TdnStructuralStation.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool) (c : TdnStructuralStation.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = TdnStructuralStation.bridgeTile j p b c k := by
  cases c <;>
    simp only [bridgeTileN, TdnStructuralStation.bridgeTile, TdnStructuralStation.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, TdnStructuralStation.shearBridgeTile, relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, TdmStructuralGuideFamily.baseTile, relabel, guideTileL]
  split_ifs
  · simp only [Option.map_some, TdmStructuralGuideFamily.inputPort,
      LiftLft1R5Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, TdmStructuralGuideFamily.outputPort,
      LiftLft1R5Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    TdnStructuralGuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [TdnStructuralGuideFork.forkTile, TdmStructuralNorth.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

end Source

/-! ## 3. The local structure of a TDN station

`entsN p b` annotates every move of the sheared local station with its cell
and receiving face, behind the parent fork cell `(-1,1,0)`.  `shapeOKN` is the
per-shape check of `R5Lift1J` (the grammar `stationCk`, the same guards),
decided once for each of the four shapes `(p, b)` (§9). -/

open Tile.Section4.Round3.R5OutBtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)
open Tile.Section4.Round3.R5Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt
  guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir
  exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab
  allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur
  inFace_some guardSet good_of_ck)

open Tile.Section4.Round3.R5OutBtermLiftJ (GoodStep GoodRoute)

/-- The annotated sheared TDN station of shape `(p, b)`. -/
def entsN (p b : Bool) : List Ent := annotate parentC (stationN p b)

/-- First and last entries: the LU at `(-1,1,1)` and the fork at `(31,1,0)`. -/
def endsOKN (p b : Bool) : Bool :=
  (match (entsN p b).head? with
    | some en => en.c == (-1, 1, 1) && tileEqB en.t (readerTileL false .lu)
    | none => false) &&
  (match (entsN p b).getLast? with
    | some en => en.c == (31, 1, 0)
    | none => false)

/-- Slab bounds for the separation of consecutive stations (as `R5Lift1J`). -/
def slabOKN (p b : Bool) : Bool :=
  (entsN p b).all fun en =>
    decide (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) &&
    (en.c.1 != -1 || (decide (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) && en.c != parentC)) &&
    (en.c.1 != 31 || (en.c == (31, 1, 0) || decide (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9)))

/-- Distinct cells, off the guards and the parent cell. -/
def cellsOKN (p b : Bool) : Bool :=
  decide ((entsN p b).map Ent.c).Nodup &&
    ((entsN p b).all fun en =>
      en.c != readGuardC b && en.c != (31, 1, 1) && en.c != (31, 2, 0) && en.c != parentC)

/-- **The per-shape check**: the station check for both finalities, distinct
private labels, distinct cells off the guards, the end entries, the slab. -/
def shapeOKN (p b : Bool) : Bool :=
  stationCk (par p) b false parentC (entsN p b) && stationCk (par p) b true parentC (entsN p b) &&
    decide (privLabs (entsN p b)).Nodup && cellsOKN p b && endsOKN p b && slabOKN p b

theorem ck0_ff : stationCk (par false) false false parentC (entsN false false) = true := by
  decide +kernel
theorem ck1_ff : stationCk (par false) false true parentC (entsN false false) = true := by
  decide +kernel
theorem rest_ff : (decide (privLabs (entsN false false)).Nodup && cellsOKN false false &&
    endsOKN false false && slabOKN false false) = true := by decide +kernel
theorem ck0_ft : stationCk (par false) true false parentC (entsN false true) = true := by
  decide +kernel
theorem ck1_ft : stationCk (par false) true true parentC (entsN false true) = true := by
  decide +kernel
theorem rest_ft : (decide (privLabs (entsN false true)).Nodup && cellsOKN false true &&
    endsOKN false true && slabOKN false true) = true := by decide +kernel
theorem ck0_tf : stationCk (par true) false false parentC (entsN true false) = true := by
  decide +kernel
theorem ck1_tf : stationCk (par true) false true parentC (entsN true false) = true := by
  decide +kernel
theorem rest_tf : (decide (privLabs (entsN true false)).Nodup && cellsOKN true false &&
    endsOKN true false && slabOKN true false) = true := by decide +kernel
theorem ck0_tt : stationCk (par true) true false parentC (entsN true true) = true := by
  decide +kernel
theorem ck1_tt : stationCk (par true) true true parentC (entsN true true) = true := by
  decide +kernel
theorem rest_tt : (decide (privLabs (entsN true true)).Nodup && cellsOKN true true &&
    endsOKN true true && slabOKN true true) = true := by decide +kernel

/-! ## 4. The global reference system

Global semantic labels: a pass/parity-scoped label `rdr j p l` (reader, LO,
guide and fork labels; `lo` normalised to `lo false`), or a transition-private
label `prv j p b l` (store, return, north17 bridge and shear labels).  This is
exactly the scoping of the TDN source spellings: `localLab j p`, `lo j p`,
`guideIn/Edge/Fork j p`, `resetStart j p` read only `(j, p)`;
`transitionLab j p b`, `bridgeLab j p b`, `shearSpelling` read `(j, p, b)`.
A TDN pass keeps its state, so the current and next LO labels coincide. -/

/-- Global semantic labels of the TDN stations. -/
inductive GLab
  | rdr (j : Pass) (p : Bool) (l : LL)
  | prv (j : Pass) (p b : Bool) (l : LL)
  deriving DecidableEq

/-- Tag a local label in the context `(j, p, b)`. -/
def tag (j : Pass) (p b : Bool) : LL → GLab
  | .lo _ n => .rdr j p (.lo false n)
  | .ln e => .rdr j p (.ln e)
  | .bi => .rdr j p .bi
  | .cp => .rdr j p .cp
  | .branch b' => .rdr j p (.branch b')
  | .q b' => .rdr j p (.q b')
  | .d b' => .rdr j p (.d b')
  | .sa b' => .rdr j p (.sa b')
  | .guide g => .rdr j p (.guide g)
  | .reset => .rdr j p .reset
  | l => .prv j p b l

theorem tag_priv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = true) :
    tag j p b l = .prv j p b l := by
  cases l <;> simp_all [isPriv, tag]

theorem tag_nonpriv (j : Pass) (p b b' : Bool) (l : LL) (h : isPriv l = false) :
    tag j p b l = tag j p b' l := by
  cases l <;> simp_all [isPriv, tag]

theorem isPriv_of_cur {l : LL} (h : isCur l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, isPriv]
  | _ => simp_all [isCur, isPriv]

theorem isPriv_of_nxt {l : LL} (h : isNxt l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, isPriv]
  | _ => simp_all [isNxt, isPriv]

/-- A tile carrying only non-private labels is tagged independently of the bit. -/
theorem relabel_tag_of {f : LL → Bool} (hf : ∀ l, f l = true → isPriv l = false)
    {t : PhysicalTile 3 LL} (h : allLab f t = true) (j : Pass) (p b b' : Bool) :
    relabel (tag j p b) t = relabel (tag j p b') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag_nonpriv j p b b' l (hf l hl))

theorem relabel_tag_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_cur) h j p b b'

theorem relabel_tag_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_nxt) h j p b b'

/-- The tag used for the receiver of a scoped label. -/
def tagFor (j : Pass) (p : Bool) : LL → LL → GLab
  | .branch b0 => tag j p b0
  | .q b0 => tag j p b0
  | .d b0 => tag j p b0
  | .sa b0 => tag j p b0
  | _ => tag j p false

/-- The stand-in for the keyed route's first tile (the reset tail), with only
its receiving face. -/
def t0Tile (j : Pass) (p : Bool) : PhysicalTile 3 GLab :=
  fun e => if e = ym then some (.rdr j p .reset) else none

/-- The entry of a station receiving a label. -/
def searchEnt (p b : Bool) (l : LL) : Option Ent :=
  (entsN p b).find? fun en => inLab en == l

/-- The receiving face of a private label, by search. -/
def searchDir (p b : Bool) (l : LL) : Direction 3 :=
  ((searchEnt p b l).map Ent.ind).getD xp

/-- **The receiver of a global label**: for a private label the entry of the
transition's station receiving it, for a scoped label its formula tile, for
the reset label the route stand-in. -/
def recvTile : GLab → Option (PhysicalTile 3 GLab)
  | .rdr j p .reset => some (t0Tile j p)
  | .rdr j p l => (recvF (par p) l).map (relabel (tagFor j p l))
  | .prv j p b l => (searchEnt p b l).map fun en => relabel (tag j p b) en.t

/-- The receiving face of a global label. -/
def dirG : GLab → Direction 3
  | .rdr _ _ l => dirF l
  | .prv _ p b l => searchDir p b l

/-- The tiles of the station of context `c = (j, p, b)`. -/
def ctxTiles (c : Pass × Bool × Bool) : List (PhysicalTile 3 GLab) :=
  (entsN c.2.1 c.2.2).map fun en => relabel (tag c.1 c.2.1 c.2.2) en.t

/-- **The reference stock**: every station tile of every context, and the
route stand-in of every pass and parity. -/
def stockG : Finset (PhysicalTile 3 GLab) :=
  (Finset.univ : Finset (Pass × Bool × Bool)).biUnion (fun c => (ctxTiles c).toFinset) ∪
    (Finset.univ : Finset (Pass × Bool)).image fun jp => t0Tile jp.1 jp.2

theorem mem_stockG_ctx (j : Pass) (p b : Bool) (en : Ent) (h : en ∈ entsN p b) :
    relabel (tag j p b) en.t ∈ stockG := by
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(j, p, b), Finset.mem_univ _, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem mem_stockG_t0 (j : Pass) (p : Bool) : t0Tile j p ∈ stockG :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, p), Finset.mem_univ _, rfl⟩)

/-- Unit-strength glue on the global labels. -/
def refPhG : GluePhysics GLab := ⟨fun _ => 1⟩

/-- **The global reference system** (one-tile seed; only its receivers are used). -/
def globSys : System 3 GLab :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem refPhG stockG (t0Tile 0 false) (mem_stockG_t0 _ _)

theorem globSys_tileSet : globSys.tileSet = stockG := rfl

theorem globSys_temp : globSys.temperature = 1 := rfl

theorem bondG_pos_iff (a : GluePort GLab) (g : GLab) :
    0 < globSys.glue.interactionLaw.strength a (some g) ↔ a = some g := by
  cases a with
  | none => simp [globSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = g
    · subst h
      simp [globSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPhG]
    · simp [globSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- A blank face admits nothing. -/
theorem recvG_blank (t : PhysicalTile 3 GLab) (d : Direction 3) (ht : t d = none) :
    incomingTiles globSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < globSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

/-! ## 5. Receivers of the reference system, by cases on the labels -/

/-- **The facts of one shape**, read from the per-shape checks. -/
structure ShapeFacts (p b : Bool) : Prop where
  ck : ∀ final, stationCk (par p) b final parentC (entsN p b) = true
  nodup : (privLabs (entsN p b)).Nodup
  cells : ((entsN p b).map Ent.c).Nodup
  off : ∀ en ∈ entsN p b,
    en.c ≠ readGuardC b ∧ en.c ≠ (31, 1, 1) ∧ en.c ≠ (31, 2, 0) ∧ en.c ≠ parentC
  head : ∃ en, (entsN p b).head? = some en ∧ en.c = (-1, 1, 1) ∧ en.t = readerTileL false .lu
  last : ∃ en, (entsN p b).getLast? = some en ∧ en.c = (31, 1, 0)
  slab : ∀ en ∈ entsN p b, (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) ∧
    (en.c.1 = -1 → (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) ∧ en.c ≠ parentC) ∧
    (en.c.1 = 31 → en.c = (31, 1, 0) ∨ (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9))

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

/-- **The receiving face of every station entry.**  In the context `(j, p, b)`
the global label an entry receives has that entry (tagged) as its unique
receiver, on the entry's receiving face.  By cases on the label: private labels
by the search (distinct private labels); scoped labels by their formula tile,
whose tags agree because reader tiles carry only current-state labels and the
LO tail, guide and fork tiles only next-state labels. -/
theorem recv_in (j : Pass) (p b : Bool) (hF : ShapeFacts p b) (en : Ent) (hen : en ∈ entsN p b) :
    recvTile (tag j p b (inLab en)) = some (relabel (tag j p b) en.t) ∧
      dirG (tag j p b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag_priv _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, if_true, Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag_cur (readerTile_cur false .lu) _ _ _ _
      · simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag_nxt (loTile_nxt (par p) n en.t hr) j p false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag_cur hc j p false b]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag_nxt hn j p false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

/-- All four shapes checked. -/
def AllShapes : Prop := ∀ p b : Bool, ShapeFacts p b

theorem dirG_tag_nonpriv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = false) :
    dirG (tag j p b l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag, dirG, dirF]
  | _ => simp_all [isPriv, tag, dirG]

/-- **Every face of the reference stock** is the receiving face of its label
(the tile being that label's receiver) or points against it. -/
theorem face_spec (hA : AllShapes) (u : PhysicalTile 3 GLab) (hu : u ∈ stockG) (e : Direction 3)
    (γ : GLab) (h : u e = some γ) :
    (recvTile γ = some u ∧ e = dirG γ) ∨ e = (dirG γ).opposite := by
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨⟨j, p, b⟩, -, hc⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨hin, hface⟩ := (hA p b).ent en hen
    simp only [relabel] at h
    cases ht : en.t e with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some l =>
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rcases hface e with hb | hind | ⟨l', hl', hcase⟩
      · rw [ht] at hb; exact absurd hb (by simp)
      · subst hind
        have hl : l = inLab en := by rw [inFace_some hin] at ht; exact (Option.some.inj ht).symm
        subst hl
        obtain ⟨h1, h2⟩ := recv_in j p b (hA p b) en hen
        exact Or.inl ⟨h1, h2.symm⟩
      · rw [ht] at hl'
        have hll := Option.some.inj hl'
        subst hll
        rcases hcase with ⟨-, n, hn, he, hln⟩ | ⟨hp, he⟩
        · right
          rw [hln, (recv_in j p b (hA p b) n hn).2]
          exact he
        · right
          rw [dirG_tag_nonpriv _ _ _ _ hp]
          exact he
  · obtain ⟨⟨j, p⟩, -, rfl⟩ := Finset.mem_image.mp hu
    simp only [t0Tile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, by rw [he]; rfl⟩

/-- **The receivers of a producing face are exactly the label's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (hA : AllShapes) (u : PhysicalTile 3 GLab) (d : Direction 3) (γ : GLab)
    (v : PhysicalTile 3 GLab) (hu : u d = some γ) (hd : d = (dirG γ).opposite)
    (hv : recvTile γ = some v) (hvs : v ∈ stockG) (hvf : v (dirG γ) = some γ) :
    incomingTiles globSys u d = {v} := by
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, hu, bondG_pos_iff, globSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_spec hA w hw _ γ hf with ⟨hr, -⟩ | h
    · rw [hv] at hr; exact (Option.some.inj hr).symm
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨hvs, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact hvf

/-- The receivers of the next entry of a station. -/
theorem recv_next (hA : AllShapes) (j : Pass) (p b : Bool) (en en' : Ent)
    (hen' : en' ∈ entsN p b) (hout : en.t en'.ind.opposite = some (inLab en')) :
    incomingTiles globSys (relabel (tag j p b) en.t) en'.ind.opposite =
      {relabel (tag j p b) en'.t} := by
  obtain ⟨h1, h2⟩ := recv_in j p b (hA p b) en' hen'
  refine recv_out hA _ _ (tag j p b (inLab en')) _ ?_ (by rw [h2]) h1
    (mem_stockG_ctx j p b en' hen') ?_
  · simp [relabel, hout]
  · rw [h2]
    simp [relabel, inFace_some ((hA p b).ent en' hen').1]

/-! ## 6. The station route in the reference system -/

/-- The exit tile of the station `(j, p, b)`: the next station's LU
(non-final), or the keyed route's stand-in (final). -/
def exitTile (j : Pass) (p b final : Bool) : PhysicalTile 3 GLab :=
  if final then t0Tile j p else relabel (tag j p false) (readerTileL false .lu)

/-- **The station route of context `(j, p, b)`** in the reference system. -/
def routeG (j : Pass) (p b final : Bool) : List (PhysicalMove 3 GLab) :=
  (entsN p b).map (fun en => (P en.c, relabel (tag j p b) en.t)) ++
    [(P (exitCell final), exitTile j p b final)]

/-- The occupied cells a station reads: its guards and its parent fork cell. -/
def occSet (b final : Bool) : Finset (Position 3) := guardSet b final ∪ {P parentC}

theorem lu_mem_stock (hA : AllShapes) (j : Pass) (p : Bool) :
    relabel (tag j p false) (readerTileL false .lu) ∈ stockG := by
  obtain ⟨en, hh, -, ht⟩ := (hA p false).head
  rw [← ht]
  exact mem_stockG_ctx j p false en (List.mem_of_mem_head? hh)

/-- The exit face of the fork admits exactly the exit tile. -/
theorem recv_exit (hA : AllShapes) (j : Pass) (p b final : Bool)
    (en : Ent) (hlab : en.t (exitDir final) = some (exitLab final)) :
    incomingTiles globSys (relabel (tag j p b) en.t) (exitDir final) = {exitTile j p b final} := by
  cases final with
  | false =>
    refine recv_out hA _ zp (.rdr j p (.lo false 3)) _ ?_ rfl ?_ (lu_mem_stock hA j p) ?_
    · simp only [exitDir, exitLab, Bool.false_eq_true, if_false] at hlab
      simp [relabel, hlab, tag]
    · simp [recvTile, recvF, tagFor, exitTile]
    · simp [dirG, dirF, exitTile, relabel, readerTileL, tag]
  | true =>
    refine recv_out hA _ yp (.rdr j p .reset) _ ?_ rfl rfl (mem_stockG_t0 j p) ?_
    · simp only [exitDir, exitLab, if_true] at hlab
      simp [relabel, hlab, tag]
    · simp [dirG, dirF, exitTile, t0Tile]

/-- **The station route is a good route of the reference system.** -/
theorem good_glob (hA : AllShapes) (j : Pass) (p b final : Bool) :
    GoodRoute globSys (guardSet b final) (P parentC) (routeG j p b final) :=
  good_of_ck globSys (par p) b final (fun en => relabel (tag j p b) en.t) (exitTile j p b final)
    (entsN p b)
    (fun en _ en' hen' _ hlab => recv_next hA j p b en en' hen' hlab)
    (fun en _ e _ hb => recvG_blank _ _ (by simp [relabel, hb]))
    (fun en _ _ hlab => recv_exit hA j p b final en hlab)
    parentC _ (fun _ hx => hx) ((hA p b).ck final)

section Joint

variable {L' : Type} [DecidableEq L']

/-- **The receiver law of the TDN stations in a joint system `U`**: temperature
one, and every non-receiving face of every renamed station tile (every
context `(j, p, b)`) has, in `U`, exactly the renamed reference receivers. -/
structure TdnLaw (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the non-receiving faces of the station tiles. -/
  recv : ∀ (j : Pass) (p b : Bool), ∀ en ∈ entsN p b, ∀ e, e ≠ en.ind →
    incomingTiles U (F (relabel (tag j p b) en.t)) e =
      (incomingTiles globSys (relabel (tag j p b) en.t) e).image F

/-- **Non-vacuity**: the reference system obeys its own law. -/
theorem tdnLaw_ref : TdnLaw id globSys := ⟨rfl, fun _ _ _ _ _ _ _ => by simp⟩

/-- The renamed station route of context `(j, p, b)` in `U`. -/
def routeJ (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (j : Pass) (p b final : Bool) :
    List (PhysicalMove 3 L') :=
  (entsN p b).map (fun en => (P en.c, F (relabel (tag j p b) en.t))) ++
    [(P (exitCell final), F (exitTile j p b final))]

theorem good_J (hA : AllShapes) {F : PhysicalTile 3 GLab → PhysicalTile 3 L'} {U : System 3 L'}
    (hL : TdnLaw F U) (j : Pass) (p b final : Bool) :
    GoodRoute U (guardSet b final) (P parentC) (routeJ F j p b final) :=
  good_of_ck U (par p) b final (fun en => F (relabel (tag j p b) en.t)) (F (exitTile j p b final))
    (entsN p b)
    (fun en hen en' hen' hne hlab => by
      rw [hL.recv j p b en hen _ hne, recv_next hA j p b en en' hen' hlab,
        Finset.image_singleton])
    (fun en hen e he hb => by
      rw [hL.recv j p b en hen e he, recvG_blank _ _ (by simp [relabel, hb]),
        Finset.image_empty])
    (fun en hen hne hlab => by
      rw [hL.recv j p b en hen _ hne, recv_exit hA j p b final en hlab,
        Finset.image_singleton])
    parentC _ (fun _ hx => hx) ((hA p b).ck final)

end Joint

/-! ## 8. The TDN pass driver in a joint system

The stations of a TDN pass are the driver `tdnDriverS F j p v`: one control
state (a TDN pass copies its bit and keeps its state), station `b` the
renamed station of shape `(p, b)`, pitch `-32` along `x`, offset `v`; carried
blockers the stored bit's cell and the exit guard, parent the previous fork.
Every station may be the last (every TDN pass has its keyed route). -/

section Driver

open Tile.Section4.Round3.PassDriver (Driver)
open Tile.Section4.Round3.R5TravelJ (P_add translate_P_shift)

variable {L' : Type} [DecidableEq L']

/-- **The structural TDN pass driver** of pass `j`, parity `p`, offset `v`,
tiles renamed by `F`. -/
def tdnDriverS (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (j : Pass) (p : Bool)
    (v : Position 3) : Driver 3 L' where
  State := Unit
  step _ _ := ()
  shift := P (-32, 0, 0)
  template _ b := ((entsN p b).map fun en =>
    (P en.c, F (relabel (tag j p b) en.t))).map (translateMove v)
  first _ b := translateMove v (P (-1, 1, 1), F (relabel (tag j p b) (readerTileL false .lu)))
  exit _ b final := translateMove v (P (exitCell final), F (exitTile j p b final))
  carried _ b final := (guardSet b final).image (Position.translate v)
  parent _ _ _ := {Position.translate v (P parentC)}
  live _ _ := true

theorem station_nodup (hA : AllShapes) (p b final : Bool) :
    ((entsN p b).map Ent.c ++ [exitCell final]).Nodup := by
  have hF := hA p b
  refine List.nodup_append.mpr ⟨hF.cells, List.nodup_singleton _, ?_⟩
  intro a ha c hc
  rw [List.mem_singleton] at hc
  subst hc
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp ha
  obtain ⟨-, h1, h2, -⟩ := hF.off en hen
  cases final <;> simp [exitCell] <;> assumption

/-- The slab of the stations along `x`, for the separation obligations. -/
def tdnExtent (hA : AllShapes) (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (j : Pass) (p : Bool)
    (v : Position 3) : (tdnDriverS F j p v).Extent where
  axis := 0
  lo := v 0 + -1
  hi := v 0 + 31
  Lo := fun q => ∃ c : Tile.Section4.Round3.R5TravelJ.Pt, q = Position.translate v (P c) ∧
    (10 ≤ c.2.1 ∨ c.2.2 ≤ 2) ∧ c ≠ parentC
  Hi := fun q => ∃ c : Tile.Section4.Round3.R5TravelJ.Pt, q = Position.translate v (P c) ∧
    (c = (31, 1, 0) ∨ (6 ≤ c.2.2 ∧ c.2.1 ≤ 9))
  lo_lt_hi := by omega
  shift_axis := by simp [tdnDriverS, P]
  extent := by
    intro s b q hq
    simp only [tdnDriverS, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have := ((hA p b).slab en hen).1
    simp only [translateMove, Position.translate_apply, P]
    simp
    omega
  lo_face := by
    intro s b q hq hlo
    simp only [tdnDriverS, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have hx : en.c.1 = -1 := by
      simp only [translateMove, Position.translate_apply, P] at hlo
      simp at hlo
      omega
    exact ⟨en.c, rfl, ((hA p b).slab en hen).2.1 hx⟩
  hi_face := by
    intro s b q hq hhi
    simp only [tdnDriverS, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have hx : en.c.1 = 31 := by
      simp only [translateMove, Position.translate_apply, P] at hhi
      simp at hhi
      omega
    exact ⟨en.c, rfl, ((hA p b).slab en hen).2.2 hx⟩
  faces_apart := by
    rintro q ⟨c, rfl, hc⟩ ⟨c', hc', h1, h2⟩
    have hs : (tdnDriverS F j p v).shift = P (-32, 0, 0) := rfl
    rw [hs, translate_P_shift] at hc'
    have he := P_injective ((Position.translate_injective v) hc')
    subst he
    rcases hc with hc | ⟨hz, hy⟩
    · subst hc; exact h2 rfl
    · rcases h1 with h1 | h1 <;> simp at h1 <;> omega
  exit_extent := by
    intro s b _
    simp [tdnDriverS, translateMove, P, exitCell]
  exit_lo := by
    intro s b _ h
    simp [tdnDriverS, translateMove, P, exitCell] at h

end Driver

/-! ## 9. The four shapes, assembled

Each check (`ck0_*`, `ck1_*`, `rest_*`, §3) reads the faces of one fixed
sheared local station and integer cell arithmetic; no stock, no generated
table. -/

theorem shapeFacts_of {p b : Bool}
    (h0 : stationCk (par p) b false parentC (entsN p b) = true)
    (h1 : stationCk (par p) b true parentC (entsN p b) = true)
    (hr : (decide (privLabs (entsN p b)).Nodup && cellsOKN p b && endsOKN p b &&
      slabOKN p b) = true) : ShapeFacts p b := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hnd, hcells⟩, hends⟩, hslab⟩ := hr
  simp only [cellsOKN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at hcells
  simp only [endsOKN, Bool.and_eq_true] at hends
  refine ⟨fun final => by cases final; exact h0; exact h1, hnd, hcells.1,
    fun en hen => ?_, ?_, ?_, fun en hen => ?_⟩
  · obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hcells.2 en hen
    exact ⟨g1, g2, g3, g4⟩
  · obtain ⟨g1, -⟩ := hends
    cases hh : (entsN p b).head? with
    | none => rw [hh] at g1; exact absurd g1 (by simp)
    | some en =>
      rw [hh] at g1
      simp only [Bool.and_eq_true, beq_iff_eq] at g1
      exact ⟨en, rfl, g1.1, tileEqB_sound g1.2 ▸ rfl⟩
  · obtain ⟨-, g2⟩ := hends
    cases hh : (entsN p b).getLast? with
    | none => rw [hh] at g2; exact absurd g2 (by simp)
    | some en =>
      rw [hh] at g2
      simp only [beq_iff_eq] at g2
      exact ⟨en, rfl, g2⟩
  · have := (List.all_eq_true.mp hslab) en hen
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at this
    obtain ⟨⟨g1, g2⟩, g3⟩ := this
    refine ⟨g1, fun hx => ?_, fun hx => ?_⟩
    · rcases g2 with g2 | g2
      · exact absurd hx g2
      · exact g2
    · rcases g3 with g3 | g3
      · exact absurd hx g3
      · exact g3

/-- **All four TDN station shapes pass the check.** -/
theorem allShapesN : AllShapes := by
  intro p b
  cases p <;> cases b
  · exact shapeFacts_of ck0_ff ck1_ff rest_ff
  · exact shapeFacts_of ck0_ft ck1_ft rest_ft
  · exact shapeFacts_of ck0_tf ck1_tf rest_tf
  · exact shapeFacts_of ck0_tt ck1_tt rest_tt

open Tile.Section4.Round3.R5Lift1J (P_P3 annotate_map relabel_relabel)

/-- **The TDN source spelling of the global labels.** -/
def spellG : GLab → String
  | .rdr j p l => spellN j p false l
  | .prv j p b l => spellN j p b l

theorem spellG_tag (j : Pass) (p b : Bool) (l : LL) : spellG (tag j p b l) = spellN j p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem spellG_comp_tag (j : Pass) (p b : Bool) : spellG ∘ tag j p b = spellN j p b :=
  funext (spellG_tag j p b)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

/-- **The driver's stations are the structural source stations**: with the
source spelling, the template of station `b` is `srcStation j p b` translated
by `v`. -/
theorem template_source (j : Pass) (p : Bool) (v : Position 3) (b : Bool) :
    (tdnDriverS (relabel spellG) j p v).template () b =
      (srcStation j p b).map (translateMove v) := by
  rw [srcStation_eq, ← entsN_map]
  simp only [tdnDriverS, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

/-- The first move of a station is the source reader LU, whose `zm` face reads
the pass's launch label `lo j p 3`. -/
theorem first_source (j : Pass) (p : Bool) (v : Position 3) (b : Bool) :
    (tdnDriverS (relabel spellG) j p v).first () b =
      translateMove v (pos (-1) 1 1,
        TdmStructuralNorth.tile2 zm (TdnStructuralCore.lo j p 3) xp
          (TdnStructuralStation.localLab j p "ln" [toString 0])) := by
  simp only [tdnDriverS, relabel_relabel, spellG_comp_tag]
  congr 2
  funext e
  simp only [relabel, readerTileL, TdmStructuralNorth.tile2]
  split_ifs <;> rfl

/-- **The final exit is the keyed route's reset input**: the label the last
fork produces on `yp` is the TDN route's reset-start label, the `ym` input of
the route's first tail tile. -/
theorem final_reset_spell (j : Pass) (p : Bool) :
    spellG (.rdr j p .reset) = TdnStructuralCore.resetStart j p ∧
      TdnStructuralRoute.tailTile j p ⟨0, by decide⟩ ym =
        some (spellG (.rdr j p .reset)) :=
  ⟨rfl, TdnStructuralRoute.tailTile_first_ym j p⟩

/-! ## 11. The native keys, literally, in the structural J-form

The `R5NativeKeyParams` key is the last store tile of the final pass:
`keySource p β` at the station-local cell `keySourceCell β = (2, 17|19, -7)`.
Here it is identified as a move of the local station (`key_ent`, a check on
the four fixed shapes), spelled to `keySource` (`keyL_spell`, symbolic), and
placed by the structural pass at every column of every word
(`key_mem_passSchedule`). -/

open Tile.Section4.Round3.R5NativeKeyParams (lastPass keySource keySourceCell)

/-- The local key tile: `zp` reads `odd-repair[4]` / `even-drop[1]`, `xp` writes
`return[0]`. -/
def keyL (p : Bool) : PhysicalTile 3 LL :=
  tile2L zp (if p then .oddRepair 4 else .evenDrop 1) xp (.returnPath 0)

/-- **The local key tile spelled at the final pass is the native key source.** -/
theorem keyL_spell (p β : Bool) : relabel (spellN lastPass p β) (keyL p) = keySource p β := by
  rw [keyL, relabel_tile2N]
  cases p <;> rfl

/-- The key entry check of one shape. -/
def keyEntB (p β : Bool) : Bool :=
  (entsN p β).any fun en => en.c == (2, if β then 17 else 19, -7) && tileEqB en.t (keyL p)

theorem keyEnt_ff : keyEntB false false = true := by decide +kernel
theorem keyEnt_ft : keyEntB false true = true := by decide +kernel
theorem keyEnt_tf : keyEntB true false = true := by decide +kernel
theorem keyEnt_tt : keyEntB true true = true := by decide +kernel

/-- **The key is an entry of the checked station**, at its literal cell. -/
theorem key_ent (p β : Bool) :
    ∃ en ∈ entsN p β, en.c = (2, if β then 17 else 19, -7) ∧ en.t = keyL p := by
  have h : keyEntB p β = true := by
    cases p <;> cases β
    · exact keyEnt_ff
    · exact keyEnt_ft
    · exact keyEnt_tf
    · exact keyEnt_tt
  obtain ⟨en, hen, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨en, hen, hc.1, tileEqB_sound hc.2⟩

theorem P_keyCell (β : Bool) :
    P (2, if β then 17 else 19, -7) = keySourceCell β := by
  funext i
  fin_cases i <;> cases β <;> rfl

/-- **The literal key move is a move of the driver's station template.** -/
theorem key_mem_template {L' : Type} [DecidableEq L'] (F : PhysicalTile 3 GLab → PhysicalTile 3 L')
    (j : Pass) (p : Bool) (v : Position 3) (β : Bool) :
    translateMove v (keySourceCell β, F (relabel (tag j p β) (keyL p))) ∈
      (tdnDriverS F j p v).template () β := by
  obtain ⟨en, hen, hc, ht⟩ := key_ent p β
  simp only [tdnDriverS, List.map_map, List.mem_map, Function.comp_apply]
  exact ⟨en, hen, by rw [hc, ht, P_keyCell]⟩

/-- At the final pass, with the source spelling followed by any tile map `G`,
the key tile is `G (keySource p β)`: the literal native key source. -/
theorem key_tile_source {L' : Type} (G : PhysicalTile 3 String → PhysicalTile 3 L') (p β : Bool) :
    (G ∘ relabel spellG) (relabel (tag lastPass p β) (keyL p)) = G (keySource p β) := by
  simp only [Function.comp_apply, relabel_relabel, spellG_comp_tag, keyL_spell]

/-- The station origins of the driver: `-32 k` along `x`. -/
theorem origin_eq {L' : Type} [DecidableEq L'] (F : PhysicalTile 3 GLab → PhysicalTile 3 L')
    (j : Pass) (p : Bool) (v : Position 3) (k : ℕ) :
    (tdnDriverS F j p v).origin k = P (-32 * (k : ℤ), 0, 0) := by
  induction k with
  | zero =>
    funext i
    fin_cases i <;> rfl
  | succ k ih =>
    rw [Tile.Section4.Round3.PassDriver.Driver.origin_succ, ih]
    funext i
    fin_cases i <;> simp [tdnDriverS, P, Position.translate] <;> ring

/-! ## 12. The seam from TRAVEL

`R5TravelJ.route_launch_tdn`: the TRAVEL keyed routes `tdn0/1/3` launch the
TDN passes 1, 4, 10 at the opposite parity with the label `tdnLaunch q pass`;
`R5TravelJ.trv_tdn_seam_cell`: the route's exit cell is `TDN.s`'s first LU
`(-1,1,1)` at `TravelSeam.seamBase v`.  Here: that label is the structural
TDN reader LU's launch input `lo j p 3` (spelled `spellG`), and the cell is the
first station's LU of the structural driver placed at `seamBase v`. -/

/-- The TDN parity of a TRAVEL parity. -/
def parB (q : Tile.Section4.Round3.R5TravelJ.Parity) : Bool := decide (q = .odd)

/-- **The TRAVEL launch label is the TDN launch label**, every pass. -/
theorem tdnLaunch_eq_lo (q : Tile.Section4.Round3.R5TravelJ.Parity) (j : Pass) :
    TravelTrvR5Route.tdnLaunch q (j.val + 1) = TdnStructuralCore.lo j (parB q) 3 := by
  cases q <;> fin_cases j <;> decide

/-- **TRAVEL → TDN, labels**: the three TDN keys of a TRAVEL route launch the
structural TDN passes 1, 4, 10 (index `0, 3, 9`) at the opposite parity, with
exactly the spelled `zm` input of the first station's reader LU. -/
theorem trv_tdn_launch_struct (q : Tile.Section4.Round3.R5TravelJ.Parity) :
    TravelTrvR5Route.nextLaunch q .tdn0 = spellG (.rdr 0 (parB q.flip) (.lo false 3)) ∧
    TravelTrvR5Route.nextLaunch q .tdn1 = spellG (.rdr 3 (parB q.flip) (.lo false 3)) ∧
    TravelTrvR5Route.nextLaunch q .tdn3 = spellG (.rdr 9 (parB q.flip) (.lo false 3)) := by
  obtain ⟨h0, h1, h3⟩ := Tile.Section4.Round3.R5TravelJ.route_launch_tdn q
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact tdnLaunch_eq_lo q.flip 0
  · rw [h1]; exact tdnLaunch_eq_lo q.flip 3
  · rw [h3]; exact tdnLaunch_eq_lo q.flip 9

/-- The reader LU of every structural station receives the launch on `zm`. -/
theorem lu_zm (j : Pass) (p b : Bool) :
    relabel (tag j p b) (readerTileL false .lu) zm = some (.rdr j p (.lo false 3)) := by
  simp [relabel, readerTileL, tag]

/-! ## 13. The station pass regionally, as a chain piece

In a multi-writer world a global singleton frontier is not available; the
chain pieces of `R5FamNativeOut` are window runs (`RRunJ U V`).  The generic
`PassDriver.Driver.pass_forced_regional` applies to the structural driver
verbatim (its obligations are `tdnDriver_obligations`). -/

section Regional

open Tile.Section4.U4.TravelTdnJ (RRunJ)

variable {L' : Type} [DecidableEq L']

end Regional

/-! ## 14. The native keys in an outgoing chain (side 0)

`R5NativeKeyParams.keyCell n c β = G + (32c + 3, ∓1, 0)` with `G` the unrotated
`TDN.12` gate landing.  With the structural `TDN.12` station row placed at
`tdn12Base n b m` (the unique offset making the station-local key cell
`(2, 17|19, -7)` of column `c` land there; it is the numeric frame of
`R5KeyReceiptCells.CellTransport` too: station suffix slot `m - c`, column
`c`), the key of column `c` is placed, literally, at
`place n (slice.embed b) 0 (keyCell n c β)` with tile `keyTile 0 p c β`
(`frameTile 0 (keySource p β)`).  On sides `1, 2, 3` the native placement is
rotated (`place n _ s` turns by `s` quarter turns, and `frameTile s` turns the
faces); the J-form here is same-direction (`TdnLaw`), so a rotated J-form is
needed there (`R5KeyReceiptCells.CellTransport.native_side_one_not_tile_only`
shows the translation-only shortcut is false). -/

section Keys

open Tile.Section4.Round3.RetentionR5Home (place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)
open Tile.Section4.Round3.R5NativeKeyParams (keyCell keyTile frameTile)
open Tile.ATAM.R5Service (Macro Edge)

/-- **The base offset of the structural `TDN.12` station row** of a word of
`m + 1` symbols on block `b`, side `0`. -/
def tdn12Base (n : ℕ) (b : Macro) (m : ℕ) : Position 3 :=
  let g := (Tile.Section4.Round3.RetentionR5Home.leg n .c0tdn).landing 12
  place n (slice.embed b) 0 (g.1 + 32 * (m : ℤ) + 1, g.2.1 - 18, g.2.2 + 7)

/-- **The structural key cell of column `c` is the installed native key cell**
(side `0`). -/
theorem key_cell_side0 (n : ℕ) (b : Macro) (m c : ℕ) (hc : c ≤ m) (β : Bool) :
    Position.translate (P (-32 * ((m - c : ℕ) : ℤ), 0, 0))
        (Position.translate (tdn12Base n b m) (keySourceCell β)) =
      place n (slice.embed b) 0 (keyCell n c β) := by
  funext k
  simp only [Position.translate_apply, tdn12Base, place]
  fin_cases k <;> cases β <;>
    simp [keyCell, keySourceCell, P, Tile.Section4.Round3.RetentionR5Home.vec, ScaleR5.rot, pos,
      Nat.cast_sub hc] <;> ring

/-- **The same frame puts the gate at the installed gate cell**: the
station-local gate `(-1, 18, -7)` of the first station (suffix `m`), the cell of
the numeric `headTable` gate row (`PassDriverTdnKTables.headTable_last`), is
`gateCell n b 0`.  So `tdn12Base` is the frame of the installed key data, not
a free choice fitted to the keys alone. -/
theorem gate_cell_side0 (n : ℕ) (b : Macro) (m : ℕ) :
    Position.translate (P (-32 * (m : ℤ), 0, 0))
        (Position.translate (tdn12Base n b m) (pos (-1) 18 (-7))) =
      Tile.Section4.Round3.R5ServiceInstallLayout.gateCell n b 0 := by
  funext k
  simp only [Position.translate_apply, tdn12Base, place,
    Tile.Section4.Round3.R5ServiceInstallLayout.gateCell]
  fin_cases k <;>
    simp [P, Tile.Section4.Round3.RetentionR5Home.vec, ScaleR5.rot, pos,
      Tile.Section4.Round3.R5ServiceInstallLayout.landing12_eq] <;> ring

/-- An element of the middle block of `A ++ S ++ B`, `B` nonempty, is a
placement other than the last. -/
theorem mem_middle_nonlast {α : Type} (A S B : List α) (hB : B ≠ []) (x : α) (hx : x ∈ S) :
    ∃ j : ℕ, j + 1 < (A ++ S ++ B).length ∧ (A ++ S ++ B)[j]? = some x := by
  obtain ⟨i, hi, hSi⟩ := List.getElem_of_mem hx
  have hBl : 0 < B.length := List.length_pos_iff.mpr hB
  refine ⟨A.length + i, by simp; omega, ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hSi]

/-- **The structural driver of `TDN.12` in the native frame (side `0`)**: tiles
spelled by the TDN source and put in frame `0` by the catalog action. -/
abbrev tdn12Driver (n : ℕ) (b : Macro) (p : Bool) (m : ℕ) :
    Tile.Section4.Round3.PassDriver.Driver 3 String :=
  tdnDriverS (fun t => frameTile 0 (relabel spellG t)) lastPass p (tdn12Base n b m)

end Keys

/-! ## 15. Native key receipt transport at the `TDN.12` gate cursor

`R5FamNativeOut.word_before_gate`: if every cell of a receipt is a placement
of the chain other than the last, the receipt holds at the gate cursor (every
phase from the last-but-one on).  For the native marked word the key cells are
discharged by §14 (side `0`, the structural `TDN.12` row in the chain before a
later placement); the head marker is a cell of the keyed route, whose
structural J-form is not built here, so its placement is the explicit premise
`hmark`. -/


#print axioms srcStation_eq
#print axioms allShapesN
#print axioms tdnLaw_ref
#print axioms template_source
#print axioms first_source
#print axioms final_reset_spell
#print axioms keyL_spell
#print axioms key_ent
#print axioms key_mem_template
#print axioms key_tile_source
#print axioms tdnLaunch_eq_lo
#print axioms trv_tdn_launch_struct
#print axioms key_cell_side0
#print axioms gate_cell_side0
end Tile.Section4.Round3.R5TdnStructJ
